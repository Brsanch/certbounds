// Standalone raw F_p-symplectic stabilizer distance verifier.
//
// Input protocol (batch mode on stdin):
//   BLOCK_SYMP <id> <p> <m> <n> <k> <d_target> <timeout_sec>
//   <r rows, each with 2*m*n integers in [0, p), r = m*(n - k)>
//
// Optional protocol with explicit candidate monomial automorphisms (verified fail-closed in F_p):
//   BLOCK_SYMP_AUTO <id> <p> <m> <n> <k> <d_target> <timeout_sec> <n_gens>
//   <r rows, each with 2*m*n integers in [0, p)>
//   <n_gens generator blocks, each either:>
//     PERM <pi_0 ... pi_{n-1}>
//     MONO <pi_0 ... pi_{n-1}> <n matrices L_s of size (2m)x(2m) in row-major order over F_p>
//
// Row format is explicit block form H = [H_X | H_Z] over F_p, where qudit i
// (0 <= i < n) occupies columns [i*m, (i+1)*m) of H_X and columns [i*m, (i+1)*m)
// of H_Z. In MONO generators, each local matrix L_s acts on paired qudit coordinates
// (x_0, z_0, ..., x_{m-1}, z_{m-1}) on the right (v'_{pi[s]} = v_s * L_s) and must
// satisfy L_s * Omega_{2m} * L_s^T == Omega_{2m} (mod p) and P(rowspace(G)) <= rowspace(G).
//
// Exact checks performed from raw H only:
//   1. p prime (2 <= p <= 251), q = p^m, 1 <= n <= 256, 2*m*n <= 1024,
//      0 <= k <= n, 1 <= d_target <= n + 1, entries strictly in [0, p).
//   2. Full F_p row rank: rank(H) == r = m*(n - k).
//   3. Symplectic isotropy: H_X * H_Z^T - H_Z * H_X^T == 0 (mod p).
//   4. Exact minimum distance >= d_target and exact purity flag (is_pure = 1
//      iff no nonzero stabilizer element has qudit Hamming weight < d_target),
//      using automatic exact CSS decoupling when every row is pure-X or pure-Z,
//      verified monomial-automorphism orbit reduction, and the fastest exact engine:
//        - Mode A (gray):    projective enumeration (bit-packed for p=2)
//        - Mode B (bz):      multi-IS site-block Brouwer-Zimmermann (bit-packed p=2,
//                            single-pass early-exit uint8_t kernel for p>2)
//        - Mode C (subsets): incremental Schur-complement rank-duality DFS with
//                            verified lex-min automorphism orbit pruning
//
// Output line per record:
//   <id> PASS mode=<trivial|gray|bz|subsets> is_pure=<0|1> ops=<u64> sec=<f>
//   <id> TIMEOUT mode=<...> ops=<u64> sec=<f>
//   <id> FAIL stage=<...> mode=<...> sec=<f> msg=<...>

#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <iostream>
#include <numeric>
#include <set>
#include <string>
#include <type_traits>
#include <vector>

namespace {

constexpr int MAX_N = 256;
constexpr int MAX_P = 251;
constexpr int MAX_FP_COLS = 1024;
constexpr int MAX_FP_WORDS = (MAX_FP_COLS + 63) / 64;
constexpr int MAX_AUTO_GENS = 64;
constexpr size_t MAX_AUTO_GROUP = 1024;
constexpr uint64_t INF_OPS = 1000000000000000000ULL;
constexpr uint64_t GRAY_FAST_LIMIT = 40000000ULL;

static bool is_prime_int(int n) {
    if (n < 2) return false;
    if (n % 2 == 0) return n == 2;
    for (int d = 3; d * d <= n; d += 2) {
        if (n % d == 0) return false;
    }
    return true;
}

static uint64_t safe_mul_u64(uint64_t a, uint64_t b) {
    if (a == 0 || b == 0) return 0;
    if (a > INF_OPS / b) return INF_OPS;
    return a * b;
}

static uint64_t safe_add_u64(uint64_t a, uint64_t b) {
    if (a > INF_OPS - b) return INF_OPS;
    return a + b;
}

static uint64_t safe_comb(int n, int k) {
    if (k < 0 || k > n) return 0;
    if (k == 0 || k == n) return 1;
    if (k > n - k) k = n - k;
    __uint128_t res = 1;
    for (int i = 1; i <= k; ++i) {
        res = (res * static_cast<uint64_t>(n - k + i)) / static_cast<uint64_t>(i);
        if (res >= INF_OPS) return INF_OPS;
    }
    return static_cast<uint64_t>(res);
}

static uint64_t safe_pow_u64(int base, int exp) {
    uint64_t r = 1;
    uint64_t b = static_cast<uint64_t>(base);
    int e = exp;
    while (e > 0) {
        if (e & 1) r = safe_mul_u64(r, b);
        e >>= 1;
        if (e > 0) b = safe_mul_u64(b, b);
    }
    return r;
}

static uint64_t safe_proj_count(int p, int dim) {
    if (dim <= 0) return 0;
    if (p == 2) {
        if (dim >= 60) return INF_OPS;
        return (1ULL << dim) - 1ULL;
    }
    uint64_t total = 0;
    uint64_t pwr = 1;
    for (int i = 0; i < dim; ++i) {
        total = safe_add_u64(total, pwr);
        if (total >= INF_OPS) return INF_OPS;
        pwr = safe_mul_u64(pwr, static_cast<uint64_t>(p));
    }
    return total;
}

struct Fp {
    int p = 2;
    std::vector<uint16_t> inv, neg;
    std::vector<std::vector<uint16_t>> add, sub, mul;
    std::vector<uint8_t> add8, mul8;  // flat [a * 256 + b] for fast L1-friendly p > 2 kernels

    bool init(int prime) {
        if (prime < 2 || prime > MAX_P || !is_prime_int(prime)) return false;
        p = prime;
        inv.assign(static_cast<size_t>(p), 0);
        neg.assign(static_cast<size_t>(p), 0);
        add.assign(static_cast<size_t>(p), std::vector<uint16_t>(static_cast<size_t>(p), 0));
        sub.assign(static_cast<size_t>(p), std::vector<uint16_t>(static_cast<size_t>(p), 0));
        mul.assign(static_cast<size_t>(p), std::vector<uint16_t>(static_cast<size_t>(p), 0));
        add8.assign(static_cast<size_t>(p) * 256, 0);
        mul8.assign(static_cast<size_t>(p) * 256, 0);
        for (int a = 0; a < p; ++a) {
            neg[a] = static_cast<uint16_t>((p - a) % p);
            for (int b = 0; b < p; ++b) {
                uint16_t sa = static_cast<uint16_t>((a + b) % p);
                uint16_t sm = static_cast<uint16_t>((a * b) % p);
                add[a][b] = sa;
                sub[a][b] = static_cast<uint16_t>((a - b + p) % p);
                mul[a][b] = sm;
                add8[static_cast<size_t>(a) * 256 + b] = static_cast<uint8_t>(sa);
                mul8[static_cast<size_t>(a) * 256 + b] = static_cast<uint8_t>(sm);
                if (a > 0 && sm == 1) inv[a] = static_cast<uint16_t>(b);
            }
        }
        return true;
    }
};

using Mat = std::vector<std::vector<uint16_t>>;

struct ExplicitAutoGen {
    bool is_mono = false;
    std::vector<int> pi;
    // If is_mono, local_mats[s] holds row-major (2m)x(2m) entries in [0, p).
    std::vector<std::vector<uint16_t>> local_mats;
};

static int rref_ordered(
    const Fp& F,
    Mat& M,
    int rows,
    int cols,
    const std::vector<int>& col_order,
    std::vector<int>& piv_cols
) {
    piv_cols.clear();
    int r = 0;
    for (int idx = 0; idx < cols && r < rows; ++idx) {
        int c = col_order[idx];
        int piv = -1;
        for (int i = r; i < rows; ++i) {
            if (M[i][c] != 0) {
                piv = i;
                break;
            }
        }
        if (piv < 0) continue;
        if (piv != r) std::swap(M[r], M[piv]);
        uint16_t ip = F.inv[M[r][c]];
        if (ip != 1) {
            const auto& mp = F.mul[ip];
            for (int j = 0; j < cols; ++j) M[r][j] = mp[M[r][j]];
        }
        for (int i = 0; i < rows; ++i) {
            if (i != r && M[i][c] != 0) {
                uint16_t fac = M[i][c];
                const auto& mf = F.mul[fac];
                for (int j = 0; j < cols; ++j) {
                    uint16_t mrj = M[r][j];
                    if (mrj) M[i][j] = F.sub[M[i][j]][mf[mrj]];
                }
            }
        }
        piv_cols.push_back(c);
        ++r;
    }
    return r;
}

static Mat compute_nullspace(const Fp& F, const Mat& M, int rows, int cols) {
    Mat R = M;
    std::vector<int> order(static_cast<size_t>(cols));
    for (int c = 0; c < cols; ++c) order[c] = c;
    std::vector<int> pivs;
    int rk = rref_ordered(F, R, rows, cols, order, pivs);
    std::vector<bool> is_piv(static_cast<size_t>(cols), false);
    for (int pc : pivs) is_piv[pc] = true;
    Mat ns;
    for (int fc = 0; fc < cols; ++fc) {
        if (is_piv[fc]) continue;
        std::vector<uint16_t> v(static_cast<size_t>(cols), 0);
        v[fc] = 1;
        for (int r_i = 0; r_i < rk; ++r_i) v[pivs[r_i]] = F.neg[R[r_i][fc]];
        ns.push_back(std::move(v));
    }
    return ns;
}

static bool in_rowspace_rref(
    const Fp& F,
    const Mat& R,
    const std::vector<int>& pivs,
    int cols,
    const uint16_t* v
) {
    uint16_t tmp[MAX_FP_COLS];
    std::memcpy(tmp, v, sizeof(uint16_t) * static_cast<size_t>(cols));
    for (size_t i = 0; i < pivs.size(); ++i) {
        int pc = pivs[i];
        uint16_t fac = tmp[pc];
        if (!fac) continue;
        const auto& mf = F.mul[fac];
        const auto& ri = R[i];
        for (int c = 0; c < cols; ++c) {
            if (ri[c]) tmp[c] = F.sub[tmp[c]][mf[ri[c]]];
        }
    }
    for (int c = 0; c < cols; ++c) {
        if (tmp[c] != 0) return false;
    }
    return true;
}

struct BitVec {
    std::array<uint64_t, MAX_FP_WORDS> w{};
    void clear() { w.fill(0); }
    void set(int col) { w[col >> 6] |= (1ULL << (col & 63)); }
    bool get(int col) const { return ((w[col >> 6] >> (col & 63)) & 1ULL) != 0ULL; }
    bool is_zero(int nw) const {
        for (int i = 0; i < nw; ++i) {
            if (w[i]) return false;
        }
        return true;
    }
};

static inline void xor_into(BitVec& dst, const BitVec& a, const BitVec& b, int nw) {
    for (int i = 0; i < nw; ++i) dst.w[i] = a.w[i] ^ b.w[i];
}

// Site s occupies bits [s * site_w, (s + 1) * site_w).
static inline int qudit_wt_p2_early(const BitVec& v, int n, int site_w, int nw, int d_target) {
    if (site_w == 1) {
        int wt = 0;
        for (int i = 0; i < nw; ++i) {
            wt += __builtin_popcountll(v.w[i]);
            if (wt >= d_target) return wt;
        }
        return wt;
    }
    if (site_w == 2) {
        int wt = 0;
        for (int i = 0; i < nw; ++i) {
            uint64_t x = v.w[i];
            x = (x | (x >> 1)) & 0x5555555555555555ULL;
            wt += __builtin_popcountll(x);
            if (wt >= d_target) return wt;
        }
        return wt;
    }
    if (site_w == 4) {
        int wt = 0;
        for (int i = 0; i < nw; ++i) {
            uint64_t x = v.w[i];
            x = (x | (x >> 2));
            x = (x | (x >> 1)) & 0x1111111111111111ULL;
            wt += __builtin_popcountll(x);
            if (wt >= d_target) return wt;
        }
        return wt;
    }
    int wt = 0;
    if (site_w < 64) {
        uint64_t site_mask = (1ULL << site_w) - 1ULL;
        for (int s = 0; s < n; ++s) {
            int bit0 = s * site_w;
            int wi = bit0 >> 6;
            int off = bit0 & 63;
            uint64_t chunk = (v.w[wi] >> off);
            if (off + site_w > 64 && wi + 1 < nw) {
                chunk |= (v.w[wi + 1] << (64 - off));
            }
            if (chunk & site_mask) {
                ++wt;
                if (wt >= d_target) return wt;
            }
        }
        return wt;
    }
    for (int s = 0; s < n; ++s) {
        int bit0 = s * site_w;
        bool nonzero = false;
        for (int o = 0; o < site_w; ++o) {
            if (v.get(bit0 + o)) {
                nonzero = true;
                break;
            }
        }
        if (nonzero) {
            ++wt;
            if (wt >= d_target) return wt;
        }
    }
    return wt;
}

static bool in_rowspace_p2(
    const BitVec& vec,
    const std::vector<BitVec>& S_rows,
    const std::vector<int>& S_pivs,
    int nw
) {
    BitVec tmp = vec;
    for (size_t i = 0; i < S_pivs.size(); ++i) {
        if (tmp.get(S_pivs[i])) {
            for (int w = 0; w < nw; ++w) tmp.w[w] ^= S_rows[i].w[w];
        }
    }
    return tmp.is_zero(nw);
}

// Verify that pi is a bijection on [0, n).
static bool is_valid_perm(const std::vector<int>& pi, int n) {
    if (static_cast<int>(pi.size()) != n) return false;
    std::vector<uint8_t> seen(static_cast<size_t>(n), 0);
    for (int s = 0; s < n; ++s) {
        int t = pi[s];
        if (t < 0 || t >= n || seen[static_cast<size_t>(t)]) return false;
        seen[static_cast<size_t>(t)] = 1;
    }
    return true;
}

// Verify exact symplectic preservation L * Omega_{2m} * L^T == Omega_{2m} (mod p)
// in paired-site layout (x_0, z_0, ..., x_{m-1}, z_{m-1}).
static bool is_local_symplectic(const Fp& F, int m, const std::vector<uint16_t>& L) {
    int two_m = 2 * m;
    if (static_cast<int>(L.size()) != two_m * two_m) return false;
    const int p = F.p;
    for (int a = 0; a < two_m; ++a) {
        for (int b = 0; b < two_m; ++b) {
            long long acc = 0;
            for (int o = 0; o < m; ++o) {
                int c0 = 2 * o;
                int c1 = 2 * o + 1;
                acc += static_cast<long long>(L[a * two_m + c0]) * L[b * two_m + c1]
                     - static_cast<long long>(L[a * two_m + c1]) * L[b * two_m + c0];
            }
            int got = static_cast<int>(((acc % p) + p) % p);
            int expected = 0;
            if ((a ^ 1) == b) expected = ((a & 1) == 0) ? 1 : ((p - 1) % p);
            if (got != expected) return false;
        }
    }
    return true;
}

// Verify that a pure site-permutation pi preserves rowspace(R) for a matrix G with site_w cols/site.
static bool verify_perm_preserves_rowspace(
    const Fp& F,
    const Mat& G,
    const Mat& R_rref,
    const std::vector<int>& R_pivs,
    int n,
    int site_w,
    const std::vector<int>& pi
) {
    int ncols = n * site_w;
    uint16_t img[MAX_FP_COLS];
    for (const auto& row : G) {
        for (int s = 0; s < n; ++s) {
            int dst = pi[s] * site_w;
            int src = s * site_w;
            for (int o = 0; o < site_w; ++o) img[dst + o] = row[src + o];
        }
        if (!in_rowspace_rref(F, R_rref, R_pivs, ncols, img)) return false;
    }
    return true;
}

// Verify an explicit PERM or MONO generator on interleaved symplectic G (site_w = 2*m).
static bool verify_explicit_auto(
    const Fp& F,
    const Mat& G,
    const Mat& S_rref,
    const std::vector<int>& S_pivs,
    int m,
    int n,
    const ExplicitAutoGen& gen,
    std::string& err_msg
) {
    if (!is_valid_perm(gen.pi, n)) {
        err_msg = "invalid_perm";
        return false;
    }
    int two_m = 2 * m;
    int ncols = n * two_m;
    if (!gen.is_mono) {
        if (!verify_perm_preserves_rowspace(F, G, S_rref, S_pivs, n, two_m, gen.pi)) {
            err_msg = "perm_not_automorphism";
            return false;
        }
        return true;
    }
    if (static_cast<int>(gen.local_mats.size()) != n) {
        err_msg = "bad_local_mat_count";
        return false;
    }
    for (int s = 0; s < n; ++s) {
        if (!is_local_symplectic(F, m, gen.local_mats[static_cast<size_t>(s)])) {
            err_msg = "non_symplectic_local_" + std::to_string(s);
            return false;
        }
    }
    uint16_t img[MAX_FP_COLS];
    const int p = F.p;
    for (const auto& row : G) {
        for (int s = 0; s < n; ++s) {
            int dst = gen.pi[s] * two_m;
            int src = s * two_m;
            const auto& L = gen.local_mats[static_cast<size_t>(s)];
            for (int b = 0; b < two_m; ++b) {
                long long acc = 0;
                for (int a = 0; a < two_m; ++a) {
                    acc += static_cast<long long>(row[src + a]) * L[a * two_m + b];
                }
                img[dst + b] = static_cast<uint16_t>(acc % p);
            }
        }
        if (!in_rowspace_rref(F, S_rref, S_pivs, ncols, img)) {
            err_msg = "mono_not_automorphism";
            return false;
        }
    }
    return true;
}

// Verify a simple negacyclic shift (s -> (s+1)%n with site n-1 negated mod p) for odd p.
static bool verify_negacyclic_shift(
    const Fp& F,
    const Mat& G,
    const Mat& R_rref,
    const std::vector<int>& R_pivs,
    int n,
    int site_w
) {
    if (F.p == 2 || n < 2) return false;
    int ncols = n * site_w;
    uint16_t img[MAX_FP_COLS];
    for (const auto& row : G) {
        for (int s = 0; s < n - 1; ++s) {
            int dst = (s + 1) * site_w;
            int src = s * site_w;
            for (int o = 0; o < site_w; ++o) img[dst + o] = row[src + o];
        }
        int src = (n - 1) * site_w;
        for (int o = 0; o < site_w; ++o) img[o] = F.neg[row[src + o]];
        if (!in_rowspace_rref(F, R_rref, R_pivs, ncols, img)) return false;
    }
    return true;
}

// Auto-discover verified site-permutation generators (exact F_p check on every candidate).
// When allow_negacyclic is true, a negacyclic shift (s -> (s+1)%n with site n-1 negated) is
// also tested; callers checking two coupled matrices (e.g. asymmetric CSS) pass allow_negacyclic=false
// and check verify_negacyclic_shift on BOTH matrices separately so a negacyclic shift on one
// half can never be paired with a pure cyclic shift on the other.
static std::vector<std::vector<int>> discover_verified_perms(
    const Fp& F,
    const Mat& G,
    const Mat& R_rref,
    const std::vector<int>& R_pivs,
    int n,
    int site_w,
    bool allow_negacyclic = true
) {
    std::vector<std::vector<int>> verified;
    auto try_perm = [&](const std::vector<int>& pi) -> bool {
        if (verify_perm_preserves_rowspace(F, G, R_rref, R_pivs, n, site_w, pi)) {
            verified.push_back(pi);
            return true;
        }
        return false;
    };

    // 1. Cyclic shift (+1) or negacyclic shift (+1 with -I on wrap-around, which induces
    //    the exact same site-permutation s -> (s+1)%n while preserving symplectic form and weight).
    std::vector<int> cyc1(static_cast<size_t>(n));
    for (int s = 0; s < n; ++s) cyc1[s] = (s + 1) % n;
    bool has_cyc1 = try_perm(cyc1);
    if (!has_cyc1 && allow_negacyclic && verify_negacyclic_shift(F, G, R_rref, R_pivs, n, site_w)) {
        verified.push_back(cyc1);
        has_cyc1 = true;
    }

    // 2. If not full cyclic, test divisor cyclic shifts and block-circulant shifts (e.g. double-circulant).
    if (!has_cyc1) {
        for (int step = 2; step < n; ++step) {
            if (n % step != 0) continue;
            std::vector<int> pi(static_cast<size_t>(n));
            for (int s = 0; s < n; ++s) pi[s] = (s + step) % n;
            if (try_perm(pi)) break;
        }
        for (int blk = 2; blk <= n / 2; ++blk) {
            if (n % blk != 0) continue;
            int L = n / blk;
            if (L < 3) continue;
            std::vector<int> pi(static_cast<size_t>(n));
            for (int s = 0; s < n; ++s) pi[s] = (s / L) * L + ((s % L + 1) % L);
            if (try_perm(pi)) break;
        }
        // Bordered cyclic (fixing site 0 or site n-1) and bordered double-circulant.
        if (n >= 5) {
            std::vector<int> b0(static_cast<size_t>(n));
            b0[0] = 0;
            for (int s = 1; s < n; ++s) b0[s] = 1 + (s % (n - 1));
            if (!try_perm(b0)) {
                std::vector<int> bn(static_cast<size_t>(n));
                for (int s = 0; s < n - 1; ++s) bn[s] = (s + 1) % (n - 1);
                bn[n - 1] = n - 1;
                try_perm(bn);
            }
        }
    }

    // 3. Reversal s -> n - 1 - s (doubles dihedral / cyclic / double-circulant symmetry).
    std::vector<int> rev(static_cast<size_t>(n));
    for (int s = 0; s < n; ++s) rev[s] = n - 1 - s;
    try_perm(rev);

    // 4. For even n, half-swap s -> (s + n/2) % n.
    if ((n & 1) == 0 && !has_cyc1) {
        std::vector<int> hsw(static_cast<size_t>(n));
        for (int s = 0; s < n; ++s) hsw[s] = (s + n / 2) % n;
        try_perm(hsw);
    }

    return verified;
}

// Build a bounded set S subseteq Aut(C) containing identity + compositions of verified generators.
// Soundness of lex-min prefix pruning holds for ANY subset S subseteq Aut(C) containing identity,
// because the global lex-min representative T* in Aut(C).T can never be strictly beaten by any g in S.
struct AutoOrbitSet {
    int n = 0;
    std::vector<std::vector<int>> perms;  // always non-empty (includes identity if non-trivial)
    std::vector<int> min_img;             // min_{g in perms} g[s]

    void init(int n_sites, const std::vector<std::vector<int>>& gens) {
        n = n_sites;
        perms.clear();
        min_img.resize(static_cast<size_t>(n));
        for (int s = 0; s < n; ++s) min_img[s] = s;
        if (gens.empty()) return;

        std::vector<int> id(static_cast<size_t>(n));
        std::iota(id.begin(), id.end(), 0);

        // Include inverses of generators too so shallow compositions reach both directions.
        std::vector<std::vector<int>> all_gens;
        for (const auto& g : gens) {
            if (g == id) continue;
            all_gens.push_back(g);
            std::vector<int> inv_g(static_cast<size_t>(n));
            for (int s = 0; s < n; ++s) inv_g[g[s]] = s;
            if (inv_g != g) all_gens.push_back(std::move(inv_g));
        }
        if (all_gens.empty()) return;

        std::set<std::vector<int>> seen;
        seen.insert(id);
        perms.push_back(id);
        for (size_t head = 0; head < perms.size() && perms.size() < MAX_AUTO_GROUP; ++head) {
            const std::vector<int> cur = perms[head];
            for (const auto& g : all_gens) {
                if (perms.size() >= MAX_AUTO_GROUP) break;
                std::vector<int> nxt(static_cast<size_t>(n));
                for (int s = 0; s < n; ++s) nxt[s] = g[cur[s]];
                if (seen.insert(nxt).second) {
                    for (int s = 0; s < n; ++s) {
                        if (nxt[s] < min_img[s]) min_img[s] = nxt[s];
                    }
                    perms.push_back(std::move(nxt));
                }
            }
        }
        // Drop identity from perms[0] since we never need to compare a prefix against itself.
        if (!perms.empty() && perms[0] == id) {
            perms.erase(perms.begin());
        }
    }

    size_t group_size() const { return perms.size() + 1; }
    bool active() const { return !perms.empty(); }

    // Return false iff some verified g in perms maps sorted prefix[0..len-1] to a
    // strictly lexicographically smaller sorted tuple (exact superset-monotonicity prune).
    bool is_prefix_canonical(const int* prefix, int len) const {
        if (perms.empty() || len <= 1) return true;
        if (len == 2) {
            int p0 = prefix[0];
            int p1 = prefix[1];
            for (const auto& g : perms) {
                int a = g[p0];
                int b = g[p1];
                if (a > b) std::swap(a, b);
                if (a < p0 || (a == p0 && b < p1)) return false;
            }
            return true;
        }
        if (len > MAX_N) return true;
        int buf[MAX_N];
        for (const auto& g : perms) {
            for (int i = 0; i < len; ++i) buf[i] = g[prefix[i]];
            for (int i = 1; i < len; ++i) {
                int key = buf[i];
                int j = i - 1;
                while (j >= 0 && buf[j] > key) {
                    buf[j + 1] = buf[j];
                    --j;
                }
                buf[j + 1] = key;
            }
            for (int i = 0; i < len; ++i) {
                if (buf[i] < prefix[i]) return false;
                if (buf[i] > prefix[i]) break;
            }
        }
        return true;
    }
};

struct SiteCheckResult {
    bool timed_out = false;
    bool failed = false;
    bool fail_self_dual = false;
    int fail_wt = -1;
    bool is_pure = true;
    uint64_t ops = 0;
    std::string mode = "subsets";
};

// Unified exact site-block distance & purity checker for a linear code C = rowspace(G_N)
// modulo stabilizer subspace S = rowspace(S_rref) (where dim(C_T) = site_w*|T| - rank(G_parity_T)
// and dim(S_T) = site_w*|T| - rank(K_check_T)).
// Used directly for both full symplectic codes (site_w = 2*m) and CSS halves (site_w = m).
static SiteCheckResult check_site_code(
    const Fp& Fp_obj,
    int n,
    int site_w,
    int d_target,
    bool is_self_dual,
    const Mat& G_parity,
    const Mat& K_check,
    const Mat& G_N,
    const Mat& S_rref,
    const std::vector<int>& S_pivs,
    const AutoOrbitSet& autos,
    std::chrono::steady_clock::time_point deadline
) {
    SiteCheckResult res;
    const int p = Fp_obj.p;
    const int ncols = n * site_w;
    const int r_fp = static_cast<int>(G_parity.size());
    const int r_perp = static_cast<int>(G_N.size());
    const bool check_S = !is_self_dual;
    const int nw = (ncols + 63) / 64;

    uint64_t est_proj = safe_proj_count(p, r_perp);
    int w_sub = d_target - 1;
    uint64_t est_comb = safe_comb(n, w_sub);

    struct SiteBZMat {
        Mat G;
        std::vector<uint8_t> G8;
        std::vector<BitVec> B;
        int r_j = 0;
        std::vector<int> counts_desc;
    };

    auto build_site_bz_ordered = [&](const std::vector<int>& site_order, bool col_major) -> std::vector<SiteBZMat> {
        std::vector<SiteBZMat> mats;
        std::vector<bool> used_site(static_cast<size_t>(n), false);
        int used_cnt = 0;
        while (used_cnt < n) {
            std::vector<int> col_order;
            col_order.reserve(static_cast<size_t>(ncols));
            if (col_major) {
                for (int o = 0; o < site_w; ++o) {
                    for (int s : site_order) {
                        if (!used_site[s]) col_order.push_back(s * site_w + o);
                    }
                }
            } else {
                for (int s : site_order) {
                    if (!used_site[s]) {
                        for (int o = 0; o < site_w; ++o) col_order.push_back(s * site_w + o);
                    }
                }
            }
            for (int s : site_order) {
                if (used_site[s]) {
                    for (int o = 0; o < site_w; ++o) col_order.push_back(s * site_w + o);
                }
            }
            Mat Mj = G_N;
            std::vector<int> pivs;
            rref_ordered(Fp_obj, Mj, r_perp, ncols, col_order, pivs);
            int r_j = 0;
            std::vector<int> site_cnt(static_cast<size_t>(n), 0);
            for (int pc : pivs) {
                int s = pc / site_w;
                if (!used_site[s]) {
                    ++r_j;
                    ++site_cnt[s];
                } else {
                    break;
                }
            }
            if (r_j == 0) break;
            std::vector<int> cdesc;
            for (int s = 0; s < n; ++s) {
                if (site_cnt[s] > 0) {
                    used_site[s] = true;
                    ++used_cnt;
                    cdesc.push_back(site_cnt[s]);
                }
            }
            std::sort(cdesc.rbegin(), cdesc.rend());
            SiteBZMat bm;
            bm.G = std::move(Mj);
            bm.r_j = r_j;
            bm.counts_desc = std::move(cdesc);
            mats.push_back(std::move(bm));
        }
        return mats;
    };

    auto min_sites_for_req = [](const std::vector<int>& cdesc, int req) -> int {
        if (req <= 0) return 0;
        int acc = 0;
        int t = 0;
        for (int c : cdesc) {
            acc += c;
            ++t;
            if (acc >= req) return t;
        }
        return t + 1000;
    };

    auto plan_site_bz = [&](const std::vector<SiteBZMat>& mats, int& out_w, int& out_j, uint64_t& out_ops) -> bool {
        out_ops = 0;
        if (mats.empty()) return false;
        int L = static_cast<int>(mats.size());
        for (int w = 1; w <= r_perp; ++w) {
            uint64_t ckw = safe_comb(r_perp, w);
            uint64_t p1w = safe_pow_u64(p - 1, w - 1);
            uint64_t step_ops = safe_mul_u64(ckw, p1w);
            for (int j = 0; j < L; ++j) {
                out_ops = safe_add_u64(out_ops, step_ops);
                if (out_ops >= INF_OPS) return false;
                int lb = 0;
                for (int m_i = 0; m_i < L; ++m_i) {
                    int w_m = (m_i <= j) ? w : (w - 1);
                    int req = w_m + 1 - (r_perp - mats[m_i].r_j);
                    if (req > 0) lb += min_sites_for_req(mats[m_i].counts_desc, req);
                }
                if (lb >= d_target) {
                    out_w = w;
                    out_j = j;
                    return true;
                }
            }
        }
        return false;
    };

    std::vector<int> nat_order(static_cast<size_t>(n));
    std::iota(nat_order.begin(), nat_order.end(), 0);

    std::vector<SiteBZMat> best_bz;
    int w_stop = 0, j_stop = 0;
    uint64_t est_bz = INF_OPS;
    bool bz_feasible = false;

    auto consider_bz = [&](const std::vector<int>& sorder, bool col_major) {
        std::vector<SiteBZMat> cand = build_site_bz_ordered(sorder, col_major);
        int cw = 0, cj = 0;
        uint64_t cops = INF_OPS;
        if (plan_site_bz(cand, cw, cj, cops) && (!bz_feasible || cops < est_bz)) {
            best_bz = std::move(cand);
            w_stop = cw;
            j_stop = cj;
            est_bz = cops;
            bz_feasible = true;
        }
    };

    consider_bz(nat_order, false);
    consider_bz(nat_order, true);

    // For harder codes, explore reversed and coprime-strided site orderings to tighten multi-IS BZ.
    if (est_proj > 100000ULL && est_comb > 50000ULL && (!bz_feasible || est_bz > 50000ULL)) {
        std::vector<int> rev_order(nat_order.rbegin(), nat_order.rend());
        consider_bz(rev_order, false);
        consider_bz(rev_order, true);
        int tried = 0;
        for (int step : {2, 3, 5, 7, 11, 13, 17, 19}) {
            if (step >= n || std::gcd(step, n) != 1) continue;
            std::vector<int> strided(static_cast<size_t>(n));
            for (int i = 0; i < n; ++i) strided[i] = (i * step) % n;
            consider_bz(strided, false);
            if (site_w > 1) consider_bz(strided, true);
            if (++tried >= 4) break;
        }
    }

    if (bz_feasible) {
        std::vector<SiteBZMat> active;
        for (size_t m_i = 0; m_i < best_bz.size(); ++m_i) {
            int w_m = (static_cast<int>(m_i) <= j_stop) ? w_stop : (w_stop - 1);
            if (w_m + 1 - (r_perp - best_bz[m_i].r_j) > 0) {
                active.push_back(std::move(best_bz[m_i]));
            }
        }
        best_bz = std::move(active);
        bz_feasible = plan_site_bz(best_bz, w_stop, j_stop, est_bz);
        if (bz_feasible) {
            for (auto& bm : best_bz) {
                if (p == 2) {
                    bm.B.resize(static_cast<size_t>(r_perp));
                    for (int i = 0; i < r_perp; ++i) {
                        bm.B[i].clear();
                        for (int c = 0; c < ncols; ++c) {
                            if (bm.G[i][c]) bm.B[i].set(c);
                        }
                    }
                } else {
                    bm.G8.assign(static_cast<size_t>(r_perp) * static_cast<size_t>(ncols), 0);
                    for (int i = 0; i < r_perp; ++i) {
                        for (int c = 0; c < ncols; ++c) {
                            bm.G8[static_cast<size_t>(i) * ncols + c] = static_cast<uint8_t>(bm.G[i][c]);
                        }
                    }
                }
            }
        }
    }

    double rate_proj = (p == 2) ? 3.2e8 : 6.0e7;
    double rate_bz = (p == 2) ? 3.2e8 : 8.0e7;
    double rate_comb = (p == 2)
        ? (site_w <= 2 ? 1.6e7 : (site_w <= 4 ? 7.0e6 : 4.0e6))
        : (site_w <= 2 ? 3.0e6 : 1.5e6);

    double orbit_div = 1.0;
    if (autos.active() && w_sub >= 2) {
        orbit_div = static_cast<double>(std::min<size_t>(autos.group_size(), static_cast<size_t>(n)));
    }
    double t_proj = (est_proj >= INF_OPS) ? 1e30 : static_cast<double>(est_proj) / rate_proj;
    double t_bz = (!bz_feasible || est_bz >= INF_OPS) ? 1e30 : static_cast<double>(est_bz) / rate_bz;
    double t_comb = (est_comb >= INF_OPS) ? 1e30 : (static_cast<double>(est_comb) / orbit_div) / rate_comb;

    std::string chosen = "subsets";
    if (est_proj <= GRAY_FAST_LIMIT && t_proj <= t_bz && t_proj <= t_comb) {
        chosen = "gray";
    } else if (bz_feasible && t_bz <= t_comb) {
        chosen = "bz";
    }
    res.mode = chosen;

    std::vector<BitVec> S_bvec;
    if (p == 2 && check_S) {
        S_bvec.resize(static_cast<size_t>(S_rref.size()));
        for (size_t i = 0; i < S_rref.size(); ++i) {
            S_bvec[i].clear();
            for (int c = 0; c < ncols; ++c) {
                if (S_rref[i][c]) S_bvec[i].set(c);
            }
        }
    }

    if (chosen == "gray") {
        if (p == 2) {
            std::vector<BitVec> gn_b(static_cast<size_t>(r_perp));
            for (int i = 0; i < r_perp; ++i) {
                gn_b[i].clear();
                for (int c = 0; c < ncols; ++c) {
                    if (G_N[i][c]) gn_b[i].set(c);
                }
            }
            BitVec cur{};
            uint64_t total = (1ULL << r_perp);
            for (uint64_t step = 1; step < total; ++step) {
                if ((step & 0xFFFFFULL) == 0 && std::chrono::steady_clock::now() >= deadline) {
                    res.timed_out = true;
                    break;
                }
                int bit = __builtin_ctzll(step);
                for (int w = 0; w < nw; ++w) cur.w[w] ^= gn_b[bit].w[w];
                ++res.ops;
                int wt = qudit_wt_p2_early(cur, n, site_w, nw, d_target);
                if (wt < d_target) {
                    if (!check_S || !in_rowspace_p2(cur, S_bvec, S_pivs, nw)) {
                        res.failed = true;
                        res.fail_wt = wt;
                        res.fail_self_dual = is_self_dual;
                        break;
                    }
                    res.is_pure = false;
                }
            }
        } else {
            uint16_t buf[MAX_FP_COLS]{};
            auto qudit_wt_fp = [&](const uint16_t* v) -> int {
                int wt = 0;
                for (int s = 0; s < n; ++s) {
                    const uint16_t* blk = v + s * site_w;
                    for (int o = 0; o < site_w; ++o) {
                        if (blk[o]) {
                            ++wt;
                            if (wt >= d_target) return wt;
                            break;
                        }
                    }
                }
                return wt;
            };
            auto dfs_enum = [&](auto& self, int idx) -> void {
                if (res.failed || res.timed_out) return;
                if (idx < 0) {
                    ++res.ops;
                    if ((res.ops & 0x3FFFFULL) == 0 && std::chrono::steady_clock::now() >= deadline) {
                        res.timed_out = true;
                        return;
                    }
                    int wt = qudit_wt_fp(buf);
                    if (wt < d_target) {
                        if (!check_S || !in_rowspace_rref(Fp_obj, S_rref, S_pivs, ncols, buf)) {
                            res.failed = true;
                            res.fail_wt = wt;
                            res.fail_self_dual = is_self_dual;
                            return;
                        }
                        res.is_pure = false;
                    }
                    return;
                }
                uint16_t saved[MAX_FP_COLS];
                std::memcpy(saved, buf, sizeof(uint16_t) * static_cast<size_t>(ncols));
                self(self, idx - 1);
                if (res.failed || res.timed_out) return;
                const auto& grow = G_N[idx];
                for (int val = 1; val < p; ++val) {
                    const auto& mv = Fp_obj.mul[val];
                    for (int c = 0; c < ncols; ++c) {
                        buf[c] = Fp_obj.add[saved[c]][mv[grow[c]]];
                    }
                    self(self, idx - 1);
                    if (res.failed || res.timed_out) return;
                }
                std::memcpy(buf, saved, sizeof(uint16_t) * static_cast<size_t>(ncols));
            };
            for (int msb = 0; msb < r_perp && !res.failed && !res.timed_out; ++msb) {
                std::memcpy(buf, G_N[msb].data(), sizeof(uint16_t) * static_cast<size_t>(ncols));
                dfs_enum(dfs_enum, msb - 1);
            }
        }
        return res;
    }

    if (chosen == "bz") {
        int L = static_cast<int>(best_bz.size());
        const uint8_t* add8_tbl = Fp_obj.add8.data();
        const uint8_t* mul8_tbl = Fp_obj.mul8.data();
        std::vector<std::array<uint8_t, MAX_FP_COLS>> fp_stack;
        if (p > 2) fp_stack.resize(static_cast<size_t>(w_stop + 2));

        for (int w = 1; w <= w_stop && !res.failed && !res.timed_out; ++w) {
            int j_lim = (w == w_stop) ? (j_stop + 1) : L;
            for (int j = 0; j < j_lim && !res.failed && !res.timed_out; ++j) {
                const SiteBZMat& bm = best_bz[j];
                if (p == 2) {
                    auto dfs_q2 = [&](auto& self, int depth, int start, const BitVec& cur) -> void {
                        if (res.failed || res.timed_out) return;
                        int end = r_perp - (w - depth);
                        if (depth + 1 == w) {
                            if ((res.ops & 0xFFFFFULL) == 0 && std::chrono::steady_clock::now() >= deadline) {
                                res.timed_out = true;
                                return;
                            }
                            BitVec v;
                            for (int i = start; i <= end; ++i) {
                                xor_into(v, cur, bm.B[i], nw);
                                ++res.ops;
                                int wt = qudit_wt_p2_early(v, n, site_w, nw, d_target);
                                if (wt < d_target) {
                                    if (!check_S || !in_rowspace_p2(v, S_bvec, S_pivs, nw)) {
                                        res.failed = true;
                                        res.fail_wt = wt;
                                        res.fail_self_dual = is_self_dual;
                                        return;
                                    }
                                    res.is_pure = false;
                                }
                            }
                        } else {
                            BitVec nxt;
                            for (int i = start; i <= end; ++i) {
                                xor_into(nxt, cur, bm.B[i], nw);
                                self(self, depth + 1, i + 1, nxt);
                                if (res.failed || res.timed_out) return;
                            }
                        }
                    };
                    BitVec zero{};
                    dfs_q2(dfs_q2, 0, 0, zero);
                } else {
                    std::memset(fp_stack[0].data(), 0, static_cast<size_t>(ncols));
                    const uint8_t* g8_base = bm.G8.data();
                    uint16_t mat_tmp[MAX_FP_COLS];

                    auto dfs_fp = [&](auto& self, int depth, int start) -> void {
                        if (res.failed || res.timed_out) return;
                        int end = r_perp - (w - depth);
                        const uint8_t* cur = fp_stack[static_cast<size_t>(depth)].data();
                        int val_end = (depth == 0) ? 1 : (p - 1);

                        if (depth + 1 == w) {
                            for (int i = start; i <= end && !res.failed && !res.timed_out; ++i) {
                                const uint8_t* grow = g8_base + static_cast<size_t>(i) * ncols;
                                for (int val = 1; val <= val_end; ++val) {
                                    ++res.ops;
                                    if ((res.ops & 0x3FFFFULL) == 0 && std::chrono::steady_clock::now() >= deadline) {
                                        res.timed_out = true;
                                        return;
                                    }
                                    const uint8_t* mv = mul8_tbl + static_cast<size_t>(val) * 256;
                                    int wt = 0;
                                    if (site_w == 1) {
                                        for (int s = 0; s < n; ++s) {
                                            uint8_t gv = grow[s];
                                            uint8_t cv = cur[s];
                                            uint8_t sm = gv ? add8_tbl[static_cast<size_t>(cv) * 256 + mv[gv]] : cv;
                                            if (sm) {
                                                ++wt;
                                                if (wt >= d_target) break;
                                            }
                                        }
                                    } else {
                                        for (int s = 0; s < n; ++s) {
                                            int base = s * site_w;
                                            bool nz = false;
                                            for (int o = 0; o < site_w; ++o) {
                                                uint8_t gv = grow[base + o];
                                                uint8_t cv = cur[base + o];
                                                uint8_t sm = gv ? add8_tbl[static_cast<size_t>(cv) * 256 + mv[gv]] : cv;
                                                if (sm) {
                                                    nz = true;
                                                    break;
                                                }
                                            }
                                            if (nz) {
                                                ++wt;
                                                if (wt >= d_target) break;
                                            }
                                        }
                                    }
                                    if (wt < d_target) {
                                        for (int c = 0; c < ncols; ++c) {
                                            mat_tmp[c] = add8_tbl[static_cast<size_t>(cur[c]) * 256 + mv[grow[c]]];
                                        }
                                        if (!check_S || !in_rowspace_rref(Fp_obj, S_rref, S_pivs, ncols, mat_tmp)) {
                                            res.failed = true;
                                            res.fail_wt = wt;
                                            res.fail_self_dual = is_self_dual;
                                            return;
                                        }
                                        res.is_pure = false;
                                    }
                                }
                            }
                            return;
                        }

                        uint8_t* nxt = fp_stack[static_cast<size_t>(depth + 1)].data();
                        for (int i = start; i <= end && !res.failed && !res.timed_out; ++i) {
                            const uint8_t* grow = g8_base + static_cast<size_t>(i) * ncols;
                            for (int val = 1; val <= val_end && !res.failed && !res.timed_out; ++val) {
                                const uint8_t* mv = mul8_tbl + static_cast<size_t>(val) * 256;
                                for (int c = 0; c < ncols; ++c) {
                                    uint8_t gv = grow[c];
                                    nxt[c] = gv ? add8_tbl[static_cast<size_t>(cur[c]) * 256 + mv[gv]] : cur[c];
                                }
                                self(self, depth + 1, i + 1);
                            }
                        }
                    };
                    dfs_fp(dfs_fp, 0, 0);
                }
            }
        }
        return res;
    }

    // Mode C: C(n, d_target - 1) incremental site-block rank-duality DFS with verified orbit pruning.
    // For every subset T of size t = |T| <= d_target - 1:
    //   dim(C_T) = site_w*t - rank(G_parity_T),  dim(S_T) = site_w*t - rank(K_check_T).
    //   No logical operator on T <=> rank(G_parity_T) >= rank(K_check_T).
    //   For is_self_dual, no nonzero stabilizer on T <=> rank(K_check_T) == site_w*t.
    //   Code is pure to d_target <=> rank(G_parity_T) == site_w*t for all |T| = d_target - 1.
    const bool use_auto = autos.active();
    const int auto_max_depth = std::min(w_sub - 2, 3);
    const int k_rows = static_cast<int>(K_check.size());
    int prefix_sites[MAX_N];

    auto should_skip_site = [&](int depth, int s) -> bool {
        if (!use_auto) return false;
        if (depth == 0) {
            return autos.min_img[static_cast<size_t>(s)] < s;
        }
        if (autos.min_img[static_cast<size_t>(s)] < prefix_sites[0]) return true;
        if (depth <= auto_max_depth) {
            prefix_sites[depth] = s;
            if (!autos.is_prefix_canonical(prefix_sites, depth + 1)) return true;
        }
        return false;
    };

    if (p == 2) {
        int words_K = (k_rows + 63) / 64;
        std::vector<std::array<uint64_t, MAX_FP_WORDS>> k_cols(static_cast<size_t>(ncols));
        for (int c = 0; c < ncols; ++c) {
            k_cols[c].fill(0);
            for (int r = 0; r < k_rows; ++r) {
                if (K_check[r][c]) k_cols[c][r >> 6] |= (1ULL << (r & 63));
            }
        }
        int max_b = site_w * w_sub;
        std::vector<std::array<uint64_t, MAX_FP_WORDS>> bas_K(static_cast<size_t>(max_b));
        std::vector<int> piv_K_w(static_cast<size_t>(max_b));
        std::vector<uint64_t> piv_K_m(static_cast<size_t>(max_b));

        auto push_bitcol = [&](
            const std::array<uint64_t, MAX_FP_WORDS>& col, int words,
            std::vector<std::array<uint64_t, MAX_FP_WORDS>>& bas,
            std::vector<int>& pw, std::vector<uint64_t>& pm, int& rk, bool save_basis
        ) {
            uint64_t v[MAX_FP_WORDS];
            for (int w = 0; w < words; ++w) v[w] = col[w];
            for (int i = 0; i < rk; ++i) {
                if (v[pw[i]] & pm[i]) {
                    const auto& bi = bas[i];
                    for (int w = 0; w < words; ++w) v[w] ^= bi[w];
                }
            }
            for (int w = 0; w < words; ++w) {
                if (v[w]) {
                    if (save_basis) {
                        auto& dst = bas[rk];
                        for (int u = 0; u < words; ++u) dst[u] = v[u];
                        pw[rk] = w;
                        pm[rk] = (1ULL << __builtin_ctzll(v[w]));
                    }
                    ++rk;
                    return;
                }
            }
        };

        std::vector<std::vector<BitVec>> schur_p2(static_cast<size_t>(w_sub + 1));
        for (int d = 0; d <= w_sub; ++d) {
            schur_p2[static_cast<size_t>(d)].resize(static_cast<size_t>(r_fp));
        }
        for (int r = 0; r < r_fp; ++r) {
            schur_p2[0][static_cast<size_t>(r)].clear();
            for (int c = 0; c < ncols; ++c) {
                if (G_parity[r][c]) schur_p2[0][static_cast<size_t>(r)].set(c);
            }
        }
        std::vector<BitVec> leaf_tmp(static_cast<size_t>(r_fp));
        std::vector<std::vector<uint64_t>> col64_buf(
            static_cast<size_t>(w_sub + 1),
            std::vector<uint64_t>(static_cast<size_t>(ncols), 0ULL)
        );

        auto compute_k_rank_for_prefix = [&](int len_sites) -> int {
            int rk = 0;
            for (int si = 0; si < len_sites; ++si) {
                int base_c = prefix_sites[si] * site_w;
                for (int o = 0; o < site_w; ++o) {
                    bool save_now = (si + 1 < len_sites) || (o + 1 < site_w);
                    push_bitcol(k_cols[base_c + o], words_K, bas_K, piv_K_w, piv_K_m, rk, save_now);
                }
            }
            return rk;
        };

        auto dfs_p2_col64 = [&](auto& self, int depth, int start, int rk_G, const uint64_t* C) -> void {
            if (res.failed || res.timed_out) return;
            int rem = w_sub - depth;
            int end = n - rem;
            bool is_leaf = (depth + 1 == w_sub);
            int exp_cols = site_w * (depth + 1);
            if (is_leaf) {
                bool prefix_full = (rk_G == site_w * depth);
                uint64_t lb[16];
                uint64_t lpm[16];
                for (int s = start; s <= end; ++s) {
                    if (depth == 0 && use_auto && autos.min_img[static_cast<size_t>(s)] < s) continue;
                    if (depth > 0 && use_auto && autos.min_img[static_cast<size_t>(s)] < prefix_sites[0]) continue;
                    if (((res.ops & 0xFFFFULL) == 0) && std::chrono::steady_clock::now() >= deadline) {
                        res.timed_out = true;
                        return;
                    }
                    int base_c = s * site_w;
                    int rk = 0;
                    for (int o = 0; o < site_w; ++o) {
                        uint64_t v = C[base_c + o];
                        for (int i = 0; i < rk; ++i) {
                            v ^= lb[i] & ((v & lpm[i]) ? ~0ULL : 0ULL);
                        }
                        if (v) {
                            if (o + 1 < site_w) {
                                lb[rk] = v;
                                lpm[rk] = 1ULL << __builtin_ctzll(v);
                            }
                            ++rk;
                        }
                    }
                    if (prefix_full && rk == site_w) {
                        ++res.ops;
                        continue;
                    }
                    int n_rkG = rk_G + rk;
                    if (n_rkG < exp_cols) res.is_pure = false;
                    prefix_sites[depth] = s;
                    int n_rkK = compute_k_rank_for_prefix(depth + 1);
                    if (n_rkK > n_rkG) {
                        res.failed = true;
                        res.fail_wt = depth + 1;
                        res.fail_self_dual = is_self_dual;
                        return;
                    }
                    if (is_self_dual && n_rkK < exp_cols) {
                        res.failed = true;
                        res.fail_wt = depth + 1;
                        res.fail_self_dual = true;
                        return;
                    }
                    ++res.ops;
                }
                return;
            }

            uint64_t* nxt = col64_buf[static_cast<size_t>(depth + 1)].data();
            for (int s = start; s <= end; ++s) {
                if (should_skip_site(depth, s)) continue;
                int base_c = s * site_w;
                int copy_len = ncols - base_c;
                std::memcpy(nxt + base_c, C + base_c, sizeof(uint64_t) * static_cast<size_t>(copy_len));
                int r_s = 0;
                for (int o = 0; o < site_w; ++o) {
                    uint64_t v = nxt[base_c + o];
                    if (!v) continue;
                    uint64_t m_o = 1ULL << __builtin_ctzll(v);
                    uint64_t r_o = v ^ m_o;
                    uint64_t not_m = ~m_o;
                    ++r_s;
                    for (int c = base_c + o + 1; c < ncols; ++c) {
                        uint64_t x = nxt[c];
                        uint64_t mask = (x & m_o) ? ~0ULL : 0ULL;
                        nxt[c] = (x ^ (r_o & mask)) & not_m;
                    }
                }
                int n_rkG = rk_G + r_s;
                prefix_sites[depth] = s;
                if (n_rkG < exp_cols) {
                    int n_rkK = compute_k_rank_for_prefix(depth + 1);
                    if (n_rkG < n_rkK) {
                        res.failed = true;
                        res.fail_wt = depth + 1;
                        res.fail_self_dual = is_self_dual;
                        return;
                    }
                    if (is_self_dual && n_rkK < exp_cols) {
                        res.failed = true;
                        res.fail_wt = depth + 1;
                        res.fail_self_dual = true;
                        return;
                    }
                }
                self(self, depth + 1, s + 1, n_rkG, nxt);
                if (res.failed || res.timed_out) return;
            }
        };

        auto elim_site_rows = [&](BitVec* rows, int D_G, int col_start, int w_start) -> int {
            int r_s = 0;
            for (int o = 0; o < site_w && r_s < D_G; ++o) {
                int col = col_start + o;
                int wi = col >> 6;
                uint64_t bm = 1ULL << (col & 63);
                int piv = -1;
                for (int r = r_s; r < D_G; ++r) {
                    if (rows[r].w[wi] & bm) {
                        piv = r;
                        break;
                    }
                }
                if (piv < 0) continue;
                if (piv != r_s) {
                    for (int w = w_start; w < nw; ++w) std::swap(rows[r_s].w[w], rows[piv].w[w]);
                }
                const BitVec& pr = rows[r_s];
                for (int r = r_s + 1; r < D_G; ++r) {
                    if (rows[r].w[wi] & bm) {
                        for (int w = w_start; w < nw; ++w) rows[r].w[w] ^= pr.w[w];
                    }
                }
                ++r_s;
            }
            return r_s;
        };

        auto dfs_p2_schur = [&](auto& self, int depth, int start, int rk_G, int D_G, const BitVec* PG) -> void {
            if (res.failed || res.timed_out) return;
            if (D_G <= 64 && site_w <= 16) {
                uint64_t* cbuf = col64_buf[static_cast<size_t>(depth)].data();
                int c_start = start * site_w;
                std::memset(cbuf + c_start, 0, sizeof(uint64_t) * static_cast<size_t>(ncols - c_start));
                for (int r = 0; r < D_G; ++r) {
                    const BitVec& row = PG[r];
                    uint64_t rbit = 1ULL << r;
                    for (int c = c_start; c < ncols; ++c) {
                        if ((row.w[c >> 6] >> (c & 63)) & 1ULL) cbuf[c] |= rbit;
                    }
                }
                dfs_p2_col64(dfs_p2_col64, depth, start, rk_G, cbuf);
                return;
            }
            int rem = w_sub - depth;
            int end = n - rem;
            bool is_leaf = (depth + 1 == w_sub);
            int exp_cols = site_w * (depth + 1);
            if (is_leaf) {
                bool prefix_full = (rk_G == site_w * depth);
                for (int s = start; s <= end; ++s) {
                    if (depth == 0 && use_auto && autos.min_img[static_cast<size_t>(s)] < s) continue;
                    if (depth > 0 && use_auto && autos.min_img[static_cast<size_t>(s)] < prefix_sites[0]) continue;
                    if (((res.ops & 0xFFFFULL) == 0) && std::chrono::steady_clock::now() >= deadline) {
                        res.timed_out = true;
                        return;
                    }
                    int base_c = s * site_w;
                    int w_start = base_c >> 6;
                    for (int r = 0; r < D_G; ++r) {
                        for (int w = w_start; w < nw; ++w) leaf_tmp[static_cast<size_t>(r)].w[w] = PG[r].w[w];
                    }
                    int r_s = elim_site_rows(leaf_tmp.data(), D_G, base_c, w_start);
                    int n_rkG = rk_G + r_s;
                    if (prefix_full && r_s == site_w) {
                        ++res.ops;
                        continue;
                    }
                    if (n_rkG < exp_cols) res.is_pure = false;
                    prefix_sites[depth] = s;
                    int n_rkK = compute_k_rank_for_prefix(depth + 1);
                    if (n_rkK > n_rkG) {
                        res.failed = true;
                        res.fail_wt = depth + 1;
                        res.fail_self_dual = is_self_dual;
                        return;
                    }
                    if (is_self_dual && n_rkK < exp_cols) {
                        res.failed = true;
                        res.fail_wt = depth + 1;
                        res.fail_self_dual = true;
                        return;
                    }
                    ++res.ops;
                }
                return;
            }

            BitVec* nxt = schur_p2[static_cast<size_t>(depth + 1)].data();
            for (int s = start; s <= end; ++s) {
                if (should_skip_site(depth, s)) continue;
                int base_c = s * site_w;
                int w_start = base_c >> 6;
                for (int r = 0; r < D_G; ++r) {
                    for (int w = w_start; w < nw; ++w) nxt[r].w[w] = PG[r].w[w];
                }
                int r_s = elim_site_rows(nxt, D_G, base_c, w_start);
                int n_rkG = rk_G + r_s;
                prefix_sites[depth] = s;
                if (n_rkG < exp_cols) {
                    int n_rkK = compute_k_rank_for_prefix(depth + 1);
                    if (n_rkG < n_rkK) {
                        res.failed = true;
                        res.fail_wt = depth + 1;
                        res.fail_self_dual = is_self_dual;
                        return;
                    }
                    if (is_self_dual && n_rkK < exp_cols) {
                        res.failed = true;
                        res.fail_wt = depth + 1;
                        res.fail_self_dual = true;
                        return;
                    }
                }
                self(self, depth + 1, s + 1, n_rkG, D_G - r_s, nxt + r_s);
                if (res.failed || res.timed_out) return;
            }
        };
        dfs_p2_schur(dfs_p2_schur, 0, 0, 0, r_fp, schur_p2[0].data());
        return res;
    }

    // Exact Schur-complement Mode C DFS over F_p (p > 2).
    int max_b = site_w * w_sub;
    int dimK_pad = (k_rows + 7) & ~7;
    std::vector<uint16_t> k_flat(static_cast<size_t>(ncols) * static_cast<size_t>(dimK_pad), 0);
    for (int c = 0; c < ncols; ++c) {
        for (int r = 0; r < k_rows; ++r) k_flat[static_cast<size_t>(c) * dimK_pad + r] = K_check[r][c];
    }
    std::vector<uint16_t> basK_flat(static_cast<size_t>(max_b) * static_cast<size_t>(dimK_pad), 0);
    std::vector<int> piv_K(static_cast<size_t>(max_b), -1);

    auto push_k = [&](int col_idx, int& rk, bool save_basis) {
        const uint16_t* col = k_flat.data() + static_cast<size_t>(col_idx) * dimK_pad;
        uint32_t v[MAX_FP_COLS + 8];
        const uint32_t up = static_cast<uint32_t>(p);
        for (int r = 0; r < k_rows; ++r) v[r] = col[r];
        for (int i = 0; i < rk; ++i) {
            int pi = piv_K[i];
            uint32_t fac = v[pi] % up;
            if (!fac) continue;
            uint32_t mf = up - fac;
            v[pi] = 0;
            const uint16_t* bi = basK_flat.data() + static_cast<size_t>(i) * dimK_pad;
            for (int r = pi + 1; r < k_rows; ++r) v[r] += mf * bi[r];
        }
        int pr = -1;
        uint32_t lead = 0;
        for (int r = 0; r < k_rows; ++r) {
            uint32_t vr = v[r] % up;
            if (vr) {
                pr = r;
                lead = vr;
                break;
            }
        }
        if (pr >= 0) {
            if (save_basis) {
                uint16_t* dst = basK_flat.data() + static_cast<size_t>(rk) * dimK_pad;
                std::memset(dst, 0, sizeof(uint16_t) * static_cast<size_t>(dimK_pad));
                dst[pr] = 1;
                uint32_t ip = Fp_obj.inv[lead];
                for (int r = pr + 1; r < k_rows; ++r) {
                    dst[r] = static_cast<uint16_t>(((v[r] % up) * ip) % up);
                }
                piv_K[rk] = pr;
            }
            ++rk;
        }
    };

    auto local_col_rank = [&](const uint16_t* mat, int rows, int stride, int c0, int ccnt) -> int {
        if (rows <= 0 || ccnt <= 0) return 0;
        if (ccnt == 1) {
            for (int r = 0; r < rows; ++r) {
                if (mat[static_cast<size_t>(r) * stride + c0] != 0) return 1;
            }
            return 0;
        }
        if (ccnt == 2) {
            int i0 = -1;
            uint32_t u0 = 0, v0 = 0;
            for (int r = 0; r < rows; ++r) {
                uint32_t a = mat[static_cast<size_t>(r) * stride + c0];
                uint32_t b = mat[static_cast<size_t>(r) * stride + c0 + 1];
                if (a | b) {
                    i0 = r;
                    u0 = a;
                    v0 = b;
                    break;
                }
            }
            if (i0 < 0) return 0;
            auto scan_2 = [&](auto p_tag) -> int {
                constexpr uint32_t UP = decltype(p_tag)::value;
                for (int r = i0 + 1; r < rows; ++r) {
                    uint32_t a = mat[static_cast<size_t>(r) * stride + c0];
                    uint32_t b = mat[static_cast<size_t>(r) * stride + c0 + 1];
                    uint32_t lhs = u0 * b;
                    uint32_t rhs = v0 * a;
                    if (lhs != rhs && ((lhs >= rhs ? lhs - rhs : rhs - lhs) % UP) != 0) {
                        return 2;
                    }
                }
                return 1;
            };
            switch (p) {
                case 3:  return scan_2(std::integral_constant<uint32_t, 3>{});
                case 5:  return scan_2(std::integral_constant<uint32_t, 5>{});
                case 7:  return scan_2(std::integral_constant<uint32_t, 7>{});
                case 11: return scan_2(std::integral_constant<uint32_t, 11>{});
                case 13: return scan_2(std::integral_constant<uint32_t, 13>{});
                case 17: return scan_2(std::integral_constant<uint32_t, 17>{});
                case 19: return scan_2(std::integral_constant<uint32_t, 19>{});
                case 23: return scan_2(std::integral_constant<uint32_t, 23>{});
                case 29: return scan_2(std::integral_constant<uint32_t, 29>{});
                case 31: return scan_2(std::integral_constant<uint32_t, 31>{});
                default: break;
            }
            const uint32_t up = static_cast<uint32_t>(p);
            for (int r = i0 + 1; r < rows; ++r) {
                uint32_t a = mat[static_cast<size_t>(r) * stride + c0];
                uint32_t b = mat[static_cast<size_t>(r) * stride + c0 + 1];
                uint32_t lhs = u0 * b;
                uint32_t rhs = v0 * a;
                if (lhs != rhs && ((lhs >= rhs ? lhs - rhs : rhs - lhs) % up) != 0) {
                    return 2;
                }
            }
            return 1;
        }
        std::vector<uint16_t> tmp(static_cast<size_t>(rows) * static_cast<size_t>(ccnt));
        for (int r = 0; r < rows; ++r) {
            const uint16_t* src = mat + static_cast<size_t>(r) * stride + c0;
            std::memcpy(tmp.data() + static_cast<size_t>(r) * ccnt, src, sizeof(uint16_t) * static_cast<size_t>(ccnt));
        }
        int rk = 0;
        for (int c = 0; c < ccnt && rk < rows; ++c) {
            int piv = -1;
            for (int r = rk; r < rows; ++r) {
                if (tmp[static_cast<size_t>(r) * ccnt + c] != 0) {
                    piv = r;
                    break;
                }
            }
            if (piv < 0) continue;
            if (piv != rk) {
                for (int j = c; j < ccnt; ++j) {
                    std::swap(tmp[static_cast<size_t>(rk) * ccnt + j], tmp[static_cast<size_t>(piv) * ccnt + j]);
                }
            }
            uint16_t ip = Fp_obj.inv[tmp[static_cast<size_t>(rk) * ccnt + c]];
            if (ip != 1) {
                const auto& mp = Fp_obj.mul[ip];
                for (int j = c; j < ccnt; ++j) {
                    tmp[static_cast<size_t>(rk) * ccnt + j] = mp[tmp[static_cast<size_t>(rk) * ccnt + j]];
                }
            }
            for (int r = rk + 1; r < rows; ++r) {
                uint16_t fac = tmp[static_cast<size_t>(r) * ccnt + c];
                if (!fac) continue;
                const auto& mf = Fp_obj.mul[fac];
                for (int j = c; j < ccnt; ++j) {
                    uint16_t tr = tmp[static_cast<size_t>(rk) * ccnt + j];
                    if (tr) tmp[static_cast<size_t>(r) * ccnt + j] = Fp_obj.sub[tmp[static_cast<size_t>(r) * ccnt + j]][mf[tr]];
                }
            }
            ++rk;
        }
        return rk;
    };

    std::vector<std::vector<uint16_t>> schur_buf(static_cast<size_t>(w_sub));
    for (int d = 0; d < w_sub; ++d) {
        schur_buf[static_cast<size_t>(d)].assign(static_cast<size_t>(r_fp) * static_cast<size_t>(ncols), 0);
    }
    for (int r = 0; r < r_fp; ++r) {
        std::memcpy(schur_buf[0].data() + static_cast<size_t>(r) * ncols, G_parity[r].data(), sizeof(uint16_t) * static_cast<size_t>(ncols));
    }
    std::vector<std::vector<uint16_t>> work_buf(static_cast<size_t>(w_sub));
    for (int d = 0; d < w_sub; ++d) {
        work_buf[static_cast<size_t>(d)].assign(static_cast<size_t>(r_fp) * static_cast<size_t>(ncols), 0);
    }

    auto dfs_schur = [&](auto& self, int depth, int start, int rk_G, int D_G, int rk_K, const uint16_t* PG, int stride) -> void {
        if (res.failed || res.timed_out) return;
        int rem = w_sub - depth;
        int end = n - rem;
        bool is_leaf = (depth + 1 == w_sub);
        int exp_cols = site_w * (depth + 1);
        if (is_leaf) {
            bool prefix_full = (rk_G == site_w * depth);
            for (int s = start; s <= end; ++s) {
                if (depth == 0 && use_auto && autos.min_img[static_cast<size_t>(s)] < s) continue;
                if (depth > 0 && use_auto && autos.min_img[static_cast<size_t>(s)] < prefix_sites[0]) continue;
                if (((res.ops & 0xFFFFULL) == 0) && std::chrono::steady_clock::now() >= deadline) {
                    res.timed_out = true;
                    return;
                }
                int c0 = (s - start) * site_w;
                int r_s = local_col_rank(PG, D_G, stride, c0, site_w);
                int n_rkG = rk_G + r_s;
                if (prefix_full && r_s == site_w) {
                    ++res.ops;
                    continue;
                }
                if (n_rkG < exp_cols) res.is_pure = false;
                int n_rkK = rk_K;
                int kbase = s * site_w;
                for (int o = 0; o < site_w; ++o) {
                    push_k(kbase + o, n_rkK, o + 1 < site_w);
                    if (n_rkK > n_rkG) {
                        res.failed = true;
                        res.fail_wt = depth + 1;
                        res.fail_self_dual = is_self_dual;
                        return;
                    }
                }
                if (is_self_dual && n_rkK < exp_cols) {
                    res.failed = true;
                    res.fail_wt = depth + 1;
                    res.fail_self_dual = true;
                    return;
                }
                ++res.ops;
            }
            return;
        }

        uint16_t* wb = work_buf[static_cast<size_t>(depth)].data();
        uint16_t* nxt_base = schur_buf[static_cast<size_t>(depth + 1)].data();
        for (int s = start; s <= end; ++s) {
            if (should_skip_site(depth, s)) continue;
            prefix_sites[depth] = s;
            int n_rkK = rk_K;
            int kbase = s * site_w;
            for (int o = 0; o < site_w; ++o) push_k(kbase + o, n_rkK, true);

            int c0 = (s - start) * site_w;
            int c_next = (s + 1 - start) * site_w;
            int rem_cols = (n - (s + 1)) * site_w;
            int w_stride = site_w + rem_cols;
            for (int r = 0; r < D_G; ++r) {
                const uint16_t* src = PG + static_cast<size_t>(r) * stride;
                uint16_t* dst = wb + static_cast<size_t>(r) * w_stride;
                std::memcpy(dst, src + c0, sizeof(uint16_t) * static_cast<size_t>(site_w));
                if (rem_cols > 0) {
                    std::memcpy(dst + site_w, src + c_next, sizeof(uint16_t) * static_cast<size_t>(rem_cols));
                }
            }
            int r_s = 0;
            for (int c = 0; c < site_w && r_s < D_G; ++c) {
                int piv = -1;
                for (int r = r_s; r < D_G; ++r) {
                    if (wb[static_cast<size_t>(r) * w_stride + c] != 0) {
                        piv = r;
                        break;
                    }
                }
                if (piv < 0) continue;
                if (piv != r_s) {
                    uint16_t* r1 = wb + static_cast<size_t>(r_s) * w_stride;
                    uint16_t* r2 = wb + static_cast<size_t>(piv) * w_stride;
                    for (int j = c; j < w_stride; ++j) std::swap(r1[j], r2[j]);
                }
                uint16_t* pr = wb + static_cast<size_t>(r_s) * w_stride;
                uint16_t ip = Fp_obj.inv[pr[c]];
                if (ip != 1) {
                    const auto& mp = Fp_obj.mul[ip];
                    for (int j = c; j < w_stride; ++j) pr[j] = mp[pr[j]];
                }
                for (int r = r_s + 1; r < D_G; ++r) {
                    uint16_t* rr = wb + static_cast<size_t>(r) * w_stride;
                    uint16_t fac = rr[c];
                    if (!fac) continue;
                    uint16_t mf = static_cast<uint16_t>(p - fac);
                    for (int j = c; j < w_stride; ++j) {
                        rr[j] = static_cast<uint16_t>(
                            (static_cast<uint32_t>(rr[j]) + static_cast<uint32_t>(mf) * pr[j]) % static_cast<uint32_t>(p)
                        );
                    }
                }
                ++r_s;
            }
            int n_rkG = rk_G + r_s;
            if (n_rkG < n_rkK) {
                res.failed = true;
                res.fail_wt = depth + 1;
                res.fail_self_dual = is_self_dual;
                return;
            }
            if (is_self_dual && n_rkK < exp_cols) {
                res.failed = true;
                res.fail_wt = depth + 1;
                res.fail_self_dual = true;
                return;
            }
            int nxt_D = D_G - r_s;
            for (int r = 0; r < nxt_D; ++r) {
                std::memcpy(
                    nxt_base + static_cast<size_t>(r) * rem_cols,
                    wb + static_cast<size_t>(r_s + r) * w_stride + site_w,
                    sizeof(uint16_t) * static_cast<size_t>(rem_cols)
                );
            }
            self(self, depth + 1, s + 1, n_rkG, nxt_D, n_rkK, nxt_base, rem_cols);
            if (res.failed || res.timed_out) return;
        }
    };
    dfs_schur(dfs_schur, 0, 0, 0, r_fp, 0, schur_buf[0].data(), ncols);
    return res;
}

static void process_one(
    const std::string& id,
    int p,
    int m,
    int n,
    int k_val,
    int d_target,
    double timeout_sec,
    const Mat& H_block,
    const std::vector<ExplicitAutoGen>& explicit_autos
) {
    auto t0 = std::chrono::steady_clock::now();
    auto elapsed = [&]() -> double {
        return std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    };

    if (!std::isfinite(timeout_sec) || timeout_sec <= 0.0) {
        std::printf("%s FAIL stage=params mode=none sec=%.6f msg=bad_timeout\n", id.c_str(), elapsed());
        return;
    }
    timeout_sec = std::min(timeout_sec, 86400.0 * 365.0);
    Fp Fp_obj;
    if (!Fp_obj.init(p)) {
        std::printf("%s FAIL stage=prime mode=none sec=%.6f msg=bad_prime\n", id.c_str(), elapsed());
        return;
    }
    if (n < 1 || n > MAX_N || m < 1 || m > MAX_FP_COLS / (2 * n) ||
        k_val < 0 || k_val > n || d_target < 1 || d_target > n + 1) {
        std::printf("%s FAIL stage=bounds mode=none sec=%.6f msg=bad_params\n", id.c_str(), elapsed());
        return;
    }
    int nm = m * n;
    int ncols = 2 * nm;
    int r_fp = m * (n - k_val);

    auto deadline = t0 + std::chrono::duration_cast<std::chrono::steady_clock::duration>(
        std::chrono::duration<double>(timeout_sec));

    // Check exact symplectic isotropy directly on block form H = [H_X | H_Z]:
    //   H_X * H_Z^T - H_Z * H_X^T == 0 (mod p).
    for (int a = 0; a < r_fp; ++a) {
        for (int b = a; b < r_fp; ++b) {
            long long acc = 0;
            for (int c = 0; c < nm; ++c) {
                acc += static_cast<long long>(H_block[a][c]) * H_block[b][nm + c]
                     - static_cast<long long>(H_block[a][nm + c]) * H_block[b][c];
            }
            if (((acc % p) + p) % p != 0) {
                std::printf("%s FAIL stage=isotropy mode=none sec=%.6f msg=pair_%d_%d\n",
                            id.c_str(), elapsed(), a, b);
                return;
            }
        }
    }

    // Check exact F_p row rank on block form H = [H_X | H_Z].
    {
        Mat H_chk = H_block;
        std::vector<int> ord(static_cast<size_t>(ncols));
        for (int c = 0; c < ncols; ++c) ord[c] = c;
        std::vector<int> h_pivs;
        int rk_H = rref_ordered(Fp_obj, H_chk, r_fp, ncols, ord, h_pivs);
        if (rk_H != r_fp) {
            std::printf("%s FAIL stage=rank mode=none sec=%.6f msg=rk_%d_ne_%d\n",
                        id.c_str(), elapsed(), rk_H, r_fp);
            return;
        }
    }

    // Interleave block form [H_X | H_Z] into per-qudit paired-site layout:
    //   qudit s, coord o -> columns (s*2m + 2o, s*2m + 2o + 1).
    int two_m = 2 * m;
    Mat G(static_cast<size_t>(r_fp), std::vector<uint16_t>(static_cast<size_t>(ncols), 0));
    for (int r = 0; r < r_fp; ++r) {
        for (int s = 0; s < n; ++s) {
            int dst_base = s * two_m;
            int src_base = s * m;
            for (int o = 0; o < m; ++o) {
                G[r][dst_base + 2 * o] = H_block[r][src_base + o];
                G[r][dst_base + 2 * o + 1] = H_block[r][nm + src_base + o];
            }
        }
    }

    Mat S_rref = G;
    std::vector<int> order_cols(static_cast<size_t>(ncols));
    for (int c = 0; c < ncols; ++c) order_cols[c] = c;
    std::vector<int> S_pivs;
    int rk_G = rref_ordered(Fp_obj, S_rref, r_fp, ncols, order_cols, S_pivs);
    if (rk_G != r_fp) {
        std::printf("%s FAIL stage=rank mode=none sec=%.6f msg=interleaved_rk_%d_ne_%d\n",
                    id.c_str(), elapsed(), rk_G, r_fp);
        return;
    }

    // Verify ALL explicit automorphism generators fail-closed before any shortcut!
    std::vector<std::vector<int>> verified_perm_gens;
    bool has_mono_auto = false;
    for (size_t gi = 0; gi < explicit_autos.size(); ++gi) {
        std::string err_msg;
        if (!verify_explicit_auto(Fp_obj, G, S_rref, S_pivs, m, n, explicit_autos[gi], err_msg)) {
            std::printf("%s FAIL stage=automorphism mode=none sec=%.6f msg=gen%zu_%s\n",
                        id.c_str(), elapsed(), gi, err_msg.c_str());
            return;
        }
        verified_perm_gens.push_back(explicit_autos[gi].pi);
        if (explicit_autos[gi].is_mono) has_mono_auto = true;
    }

    if (d_target <= 1) {
        std::printf("%s PASS mode=trivial is_pure=1 ops=0 sec=%.6f\n", id.c_str(), elapsed());
        return;
    }
    if (r_fp == 0) {
        std::printf("%s FAIL stage=dist mode=trivial sec=%.6f msg=wt_1\n", id.c_str(), elapsed());
        return;
    }

    // Check whether H_block is exact CSS (every row pure-X or pure-Z, both non-empty).
    // Skip CSS decoupling if explicit MONO automorphisms were supplied (which may mix X and Z).
    bool is_css = !has_mono_auto;
    Mat A_X, A_Z;
    if (is_css) {
        for (int r = 0; r < r_fp; ++r) {
            bool has_x = false, has_z = false;
            for (int c = 0; c < nm; ++c) {
                if (H_block[r][c]) { has_x = true; break; }
            }
            for (int c = nm; c < ncols; ++c) {
                if (H_block[r][c]) { has_z = true; break; }
            }
            if (has_x && has_z) {
                is_css = false;
                break;
            }
            if (has_x) {
                A_X.emplace_back(H_block[r].begin(), H_block[r].begin() + nm);
            } else if (has_z) {
                A_Z.emplace_back(H_block[r].begin() + nm, H_block[r].end());
            }
        }
        if (A_X.empty() || A_Z.empty()) is_css = false;
    }

    uint64_t est_comb_full = safe_comb(n, d_target - 1);
    if (is_css) {
        int r_X = static_cast<int>(A_X.size());
        int r_Z = static_cast<int>(A_Z.size());
        Mat AX_rref = A_X, AZ_rref = A_Z;
        std::vector<int> nm_order(static_cast<size_t>(nm));
        std::iota(nm_order.begin(), nm_order.end(), 0);
        std::vector<int> AX_pivs, AZ_pivs;
        rref_ordered(Fp_obj, AX_rref, r_X, nm, nm_order, AX_pivs);
        rref_ordered(Fp_obj, AZ_rref, r_Z, nm, nm_order, AZ_pivs);

        Mat C_Z = compute_nullspace(Fp_obj, A_Z, r_Z, nm);  // dim nm - r_Z
        Mat C_X = compute_nullspace(Fp_obj, A_X, r_X, nm);  // dim nm - r_X

        // Check exact CSS symmetry rowspace(A_X) == rowspace(A_Z) to avoid checking identical halves twice.
        bool css_same = (r_X == r_Z);
        if (css_same) {
            for (int r = 0; r < r_Z; ++r) {
                if (!in_rowspace_rref(Fp_obj, AX_rref, AX_pivs, nm, A_Z[r].data())) {
                    css_same = false;
                    break;
                }
            }
        }

        // Auto-discover verified site-permutation symmetries on CSS halves when helpful.
        std::vector<std::vector<int>> css_perms_x = verified_perm_gens;
        std::vector<std::vector<int>> css_perms_z = verified_perm_gens;
        if (verified_perm_gens.empty() && n >= 4 && d_target >= 3 && est_comb_full > 5000ULL) {
            auto cand_x = discover_verified_perms(
                Fp_obj, A_X, AX_rref, AX_pivs, n, m, /*allow_negacyclic=*/css_same
            );
            bool has_cyc1 = false;
            std::vector<int> cyc1(static_cast<size_t>(n));
            for (int s = 0; s < n; ++s) cyc1[s] = (s + 1) % n;
            for (const auto& pi : cand_x) {
                if (css_same || verify_perm_preserves_rowspace(Fp_obj, A_Z, AZ_rref, AZ_pivs, n, m, pi)) {
                    css_perms_x.push_back(pi);
                    css_perms_z.push_back(pi);
                    if (pi == cyc1) has_cyc1 = true;
                }
            }
            if (!css_same && !has_cyc1 &&
                verify_negacyclic_shift(Fp_obj, A_X, AX_rref, AX_pivs, n, m) &&
                verify_negacyclic_shift(Fp_obj, A_Z, AZ_rref, AZ_pivs, n, m)) {
                css_perms_x.push_back(cyc1);
                css_perms_z.push_back(cyc1);
            }
        }
        AutoOrbitSet autos_x, autos_z;
        autos_x.init(n, css_perms_x);
        autos_z.init(n, css_perms_z);

        // Half 1: C_Z mod S_X (G_parity = A_Z, K_check = C_X, G_N = C_Z, S_rref = AX_rref).
        SiteCheckResult r1 = check_site_code(
            Fp_obj, n, m, d_target, (k_val == 0),
            A_Z, C_X, C_Z, AX_rref, AX_pivs, autos_x, deadline
        );
        uint64_t total_ops = r1.ops;
        bool is_pure = r1.is_pure;
        std::string mode_out = r1.mode;

        if (!r1.failed && !r1.timed_out && !css_same) {
            // Half 2: C_X mod S_Z (G_parity = A_X, K_check = C_Z, G_N = C_X, S_rref = AZ_rref).
            SiteCheckResult r2 = check_site_code(
                Fp_obj, n, m, d_target, (k_val == 0),
                A_X, C_Z, C_X, AZ_rref, AZ_pivs, autos_z, deadline
            );
            total_ops += r2.ops;
            is_pure = is_pure && r2.is_pure;
            if (r2.failed || r2.timed_out) {
                r1 = r2;
                mode_out = r2.mode;
            }
        }

        double sec = elapsed();
        if (r1.timed_out) {
            std::printf("%s TIMEOUT mode=%s ops=%llu sec=%.6f\n",
                        id.c_str(), mode_out.c_str(), static_cast<unsigned long long>(total_ops), sec);
        } else if (r1.failed) {
            std::printf("%s FAIL stage=%s mode=%s sec=%.6f msg=wt_%d\n",
                        id.c_str(), r1.fail_self_dual ? "self_dual" : "dist",
                        mode_out.c_str(), sec, r1.fail_wt);
        } else {
            std::printf("%s PASS mode=%s is_pure=%d ops=%llu sec=%.6f\n",
                        id.c_str(), mode_out.c_str(), is_pure ? 1 : 0,
                        static_cast<unsigned long long>(total_ops), sec);
        }
        return;
    }

    // General non-CSS symplectic code: construct N(S) = {v : G Omega v^T = 0} and dual check K.
    Mat H_symp(static_cast<size_t>(r_fp), std::vector<uint16_t>(static_cast<size_t>(ncols), 0));
    for (int r = 0; r < r_fp; ++r) {
        for (int j = 0; j < ncols; j += 2) {
            H_symp[r][j] = Fp_obj.neg[G[r][j + 1]];
            H_symp[r][j + 1] = G[r][j];
        }
    }
    Mat G_N = compute_nullspace(Fp_obj, H_symp, r_fp, ncols);
    int r_perp = ncols - r_fp;
    Mat K(static_cast<size_t>(r_perp), std::vector<uint16_t>(static_cast<size_t>(ncols), 0));
    for (int r = 0; r < r_perp; ++r) {
        for (int j = 0; j < ncols; j += 2) {
            K[r][j] = Fp_obj.neg[G_N[r][j + 1]];
            K[r][j + 1] = G_N[r][j];
        }
    }

    if (verified_perm_gens.empty() && n >= 4 && d_target >= 3 && est_comb_full > 5000ULL) {
        verified_perm_gens = discover_verified_perms(Fp_obj, G, S_rref, S_pivs, n, two_m);
    }
    AutoOrbitSet autos;
    autos.init(n, verified_perm_gens);

    SiteCheckResult res = check_site_code(
        Fp_obj, n, two_m, d_target, (k_val == 0),
        G, K, G_N, S_rref, S_pivs, autos, deadline
    );
    double sec = elapsed();
    if (res.timed_out) {
        std::printf("%s TIMEOUT mode=%s ops=%llu sec=%.6f\n",
                    id.c_str(), res.mode.c_str(), static_cast<unsigned long long>(res.ops), sec);
    } else if (res.failed) {
        std::printf("%s FAIL stage=%s mode=%s sec=%.6f msg=wt_%d\n",
                    id.c_str(), res.fail_self_dual ? "self_dual" : "dist",
                    res.mode.c_str(), sec, res.fail_wt);
    } else {
        std::printf("%s PASS mode=%s is_pure=%d ops=%llu sec=%.6f\n",
                    id.c_str(), res.mode.c_str(), res.is_pure ? 1 : 0,
                    static_cast<unsigned long long>(res.ops), sec);
    }
}

}  // namespace

int main() {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    std::string tag;
    while (std::cin >> tag) {
        bool with_auto = false;
        if (tag == "BLOCK_SYMP") {
            with_auto = false;
        } else if (tag == "BLOCK_SYMP_AUTO") {
            with_auto = true;
        } else {
            std::printf("ERROR FAIL stage=parse mode=none sec=0 msg=unknown_tag\n");
            std::fflush(stdout);
            return 2;
        }
        std::string id;
        int p = 0, m = 0, n = 0, k_val = 0, d_target = 0;
        double timeout_sec = 0.0;
        if (!(std::cin >> id >> p >> m >> n >> k_val >> d_target >> timeout_sec)) {
            std::printf("ERROR FAIL stage=parse mode=none sec=0 msg=truncated_header\n");
            std::fflush(stdout);
            return 2;
        }
        int n_gens = 0;
        if (with_auto) {
            if (!(std::cin >> n_gens) || n_gens < 0 || n_gens > MAX_AUTO_GENS) {
                std::printf("%s FAIL stage=parse mode=none sec=0 msg=bad_auto_count\n", id.c_str());
                std::fflush(stdout);
                return 2;
            }
        }
        if (p < 2 || p > MAX_P || !is_prime_int(p) || n < 1 || n > MAX_N ||
            m < 1 || m > MAX_FP_COLS / (2 * n) || k_val < 0 || k_val > n ||
            d_target < 1 || d_target > n + 1) {
            std::printf("%s FAIL stage=bounds mode=none sec=0 msg=bad_header\n", id.c_str());
            std::fflush(stdout);
            return 2;
        }
        int r_fp = m * (n - k_val);
        int ncols = 2 * m * n;
        Mat H_block(static_cast<size_t>(r_fp), std::vector<uint16_t>(static_cast<size_t>(ncols), 0));
        for (int r = 0; r < r_fp; ++r) {
            for (int c = 0; c < ncols; ++c) {
                long long v = -1;
                if (!(std::cin >> v) || v < 0 || v >= p) {
                    std::printf("%s FAIL stage=parse mode=none sec=0 msg=bad_entry\n", id.c_str());
                    std::fflush(stdout);
                    return 2;
                }
                H_block[r][c] = static_cast<uint16_t>(v);
            }
        }
        std::vector<ExplicitAutoGen> explicit_autos;
        if (with_auto) {
            explicit_autos.reserve(static_cast<size_t>(n_gens));
            int two_m = 2 * m;
            int mat_sz = two_m * two_m;
            for (int gi = 0; gi < n_gens; ++gi) {
                std::string gtype;
                if (!(std::cin >> gtype) || (gtype != "PERM" && gtype != "MONO")) {
                    std::printf("%s FAIL stage=parse mode=none sec=0 msg=bad_auto_kind\n", id.c_str());
                    std::fflush(stdout);
                    return 2;
                }
                ExplicitAutoGen gen;
                gen.is_mono = (gtype == "MONO");
                gen.pi.resize(static_cast<size_t>(n));
                for (int s = 0; s < n; ++s) {
                    long long pv = -1;
                    if (!(std::cin >> pv) || pv < -1000000 || pv > 1000000) {
                        std::printf("%s FAIL stage=parse mode=none sec=0 msg=bad_perm_entry\n", id.c_str());
                        std::fflush(stdout);
                        return 2;
                    }
                    gen.pi[static_cast<size_t>(s)] = static_cast<int>(pv);
                }
                if (gen.is_mono) {
                    gen.local_mats.resize(static_cast<size_t>(n), std::vector<uint16_t>(static_cast<size_t>(mat_sz), 0));
                    for (int s = 0; s < n; ++s) {
                        for (int j = 0; j < mat_sz; ++j) {
                            long long lv = -1;
                            if (!(std::cin >> lv) || lv < 0 || lv >= p) {
                                std::printf("%s FAIL stage=parse mode=none sec=0 msg=bad_local_entry\n", id.c_str());
                                std::fflush(stdout);
                                return 2;
                            }
                            gen.local_mats[static_cast<size_t>(s)][static_cast<size_t>(j)] = static_cast<uint16_t>(lv);
                        }
                    }
                }
                explicit_autos.push_back(std::move(gen));
            }
        }
        process_one(id, p, m, n, k_val, d_target, timeout_sec, H_block, explicit_autos);
        std::fflush(stdout);
    }
    return 0;
}
