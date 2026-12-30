// Independent Multi-Core C++17 Verifier for Wave 17 Symmetry-Reduced
// Brouwer-Zimmermann (2-Transitive Variance-BZ) & 3-Projection Paley Graph-State Proofs.
//
// Zero external dependencies (pure C++17 stdlib + pthreads). Completely independent of
// exact_search_kernel.cpp and exact_stabilizer_verifier.cpp. Fail-closed on any
// invalid header, reducible mod_poly (Rabin test), rank/orthogonality failure,
// invalid automorphism or semilinear swap, failed 2-transitivity check, op-limit
// overflow (exit 4), or any nonzero codeword of weight < d_target (exit 1).
//
// Supported stdin protocols (strict integer tokens):
//
//   1. HERMITIAN_2TRANS_SYMBZ <p> <m> <n> <d_target> <has_swap> <n_trans> <n_stab> <stab_pt> <n_h>
//      <mod_poly[0..2m]>
//      <k = n/2 rows of H, each n ints in 0..p^(2m)-1>
//      <k ints of info_set_0>
//      <if has_swap: perm[0..n-1] scale[0..n-1] frob_exp>
//      <n_trans lines: perm[0..n-1] scale[0..n-1]>
//      <n_stab lines:  perm[0..n-1] scale[0..n-1]>
//      <n_h lines:     perm[0..n-1] scale[0..n-1]>
//
//      Mathematical theorem independently verified before search:
//        - F_{q^2} = F_p[x]/(mod_poly) irreducible (Rabin), q = p^m.
//        - rank(H) == k = n/2 and H * H^dagger == 0  =>  C = rowspace(H) = C^{perp_H},
//          giving pure self-dual [[n, 0, d]]_q (pure_to == d).
//        - If q == 2 (F_4 Hermitian SD), every codeword has even weight (div = 2); else div = 1.
//        - Every generator in trans_gens and stab_gens is a valid monomial automorphism of C;
//          trans_gens is transitive on {0..n-1}, stab_gens fixes stab_pt and is transitive
//          on {0..n-1} \ {stab_pt}  =>  G = <trans_gens, stab_gens> <= Aut(C) is 2-transitive.
//        - Both I_0 and I_1 = {0..n-1} \ I_0 have full rank k in H.
//        - If has_swap == 1: swap_aut (monomial + Frobenius x -> x^{q^{frob_exp}}) preserves C
//          as a set, preserves Hamming weight, and maps I_0 bijectively onto I_1.
//        - Every h_gen is a monomial automorphism of C stabilizing I_0; H_perm <= Sym(I_0) is
//          closed under composition (or falls back to verified closed subgroup {id}).
//        - Exact integer 2-transitive variance bound: for every 1 <= t <= d_target - 1
//          (with div | t), any codeword of weight t satisfies X(g) = |supp(c) cap g(I_0)|
//          with E[X] = t/2 and Var(X) = t*(n-t)/(4*(n-1)). Ruling out X <= w_var on both I_0
//          and I_1 (via swap_aut or explicit check of both) forces |X - t/2| <= t/2 - (w_var+1),
//          where w_var = max_{t} max{a in [0, t/2] : (n-1)*(t - 2a)^2 >= t*(n-t)}, giving
//          Var(X) <= (t/2 - (w_var+1))^2 < t*(n-t)/(4*(n-1)), contradiction!
//        - Exhaustively tests every canonical H_perm-orbit representative of w-subsets of I_0
//          (for w = 1..w_var) across all projective F_{q^2}* combinations; fails if any wt < d_target.
//
//   2. PALEY_3PROJ <n> <d_target> <n_auts>
//      <n rows of binary symmetric zero-diagonal adjacency matrix A, each n ints in {0,1}>
//      <n_auts lines: perm[0..n-1]>
//
//      Mathematical theorem independently verified before search:
//        - A is symmetric zero-diagonal over F_2 => S = [I_n | A] is symplectic self-dual
//          binary stabilizer code [[n, 0, d]]_2 (pure_to == d).
//        - Every codeword c = (x, xA) satisfies 2 * wt_4(c) = wt_2(x) + wt_2(xA) + wt_2(x ^ xA),
//          hence wt_4(c) <= d_target - 1 implies min(wt_2(x), wt_2(xA), wt_2(x ^ xA)) <= w_max,
//          where w_max = floor(2 * (d_target - 1) / 3).
//        - Every perm in aut_gens preserves A => commutes with A and (I ^ A) and preserves
//          all four weights. Closed subgroup G_aut <= Aut(A) (order <= 4096) decomposes
//          supports of weight <= w_max via exact 2-anchor orbit tasks across all 3 projections
//          (handling ker(A) and ker(I ^ A) exhaustively).
//
//   3. HERMITIAN_2INF_SYMBZ <p> <m> <n> <d_target> <has_swap> <n_h>
//      <mod_poly[0..2m]>
//      <k = n/2 rows of H, each n ints in 0..p^(2m)-1>
//      <k ints of info_set_0>
//      <if has_swap: perm[0..n-1] scale[0..n-1] frob_exp>
//      <n_h lines: perm[0..n-1] scale[0..n-1]>
//
//      Mathematical theorem independently verified before search:
//        - Same exact field irreducibility, rank(H) == k, H * H^dagger == 0, full-rank
//          disjoint complementary information sets I_0 and I_1, h_gens preserving C and
//          stabilizing I_0 (hence also I_1), and optional swap_aut mapping I_0 <-> I_1.
//        - Unconditional integer pigeonhole bound (no 2-transitivity assumed): every
//          nonzero codeword c in C has wt(c) divisible by div (2 if q == 2 else 1) and
//          wt(c|_{I_0}) >= 1, wt(c|_{I_1}) >= 1 (since I_0, I_1 are information sets).
//          Hence wt(c) <= d_target - 1 implies wt(c) <= t_max = ((d_target - 1)/div)*div,
//          so min(wt(c|_{I_0}), wt(c|_{I_1})) <= w_max = t_max / 2.
//        - Exhaustively tests every canonical H_perm0-orbit representative on I_0 (w=1..w_max),
//          and if has_swap == 0 also every canonical H_perm1-orbit representative on I_1.
//
//   4. HERMITIAN_ORBIT_BZ <p> <m> <n> <k_q> <d_target> <n_info> <n_cover>
//      <mod_poly[0..2m]>
//      <r_H = (n - k_q)/2 rows of H, each n ints in 0..p^(2m)-1>
//      <n_cover lines: perm[0..n-1] scale[0..n-1] frob_exp>
//      <for t = 0..n_info-1:
//         <K_dual = (n + k_q)/2 ints of I_t>
//         <n_stab_t>
//         <n_stab_t lines: perm[0..n-1] scale[0..n-1] frob_exp>
//      >
//
//      Mathematical theorem independently verified before search:
//        - F_{q^2} = F_p[x]/(mod_poly) irreducible (Rabin), q = p^m, 0 <= k_q < n, (n-k_q) even.
//        - rank(H) == r_H = (n - k_q)/2 and H * H^dagger == 0 => C = rowspace(H) <= C^{perp_H} = D,
//          where D = ker(H^*) has dim K_dual = (n + k_q)/2; ruling out nonzero c in D of weight
//          < d_target certifies pure [[n, k_q, d_target]]_q (pure_to == d_target).
//        - Every generator in cover_gens and stab_gens[t] is a verified semi-linear monomial
//          automorphism of D (preserving D and Hamming weight).
//        - A_perm = <cover_gens.perm> <= Sym(n) is closed strictly within kMaxAutGroup.
//        - Each I_t has exact full rank K_dual on D; stab_gens[t] stabilizes I_t setwise.
//        - Let cov[j] = sum_{t, a in A_perm} 1[j in a(I_t)] and m_max = max_j cov[j].
//          For any c in D \ {0} of weight W <= t_max = ((d_target - 1)/div)*div
//          (div = 2 if q == 2 && k_q == 0 else 1), sum_{t, a} wt((a^{-1} c)|_{I_t}) <= m_max * W,
//          hence min_{t, a} wt((a^{-1} c)|_{I_t}) <= w_max = floor(m_max * t_max / (n_info * |A_perm|)).
//          Since every a(I_t) is an info set of D, wt((a^{-1} c)|_{I_t}) >= 1; thus w_max == 0
//          immediately proves no codeword of weight <= t_max exists, and otherwise exhaustively
//          checking canonical H_perm_t-orbit representatives of size 1..w_max on each I_t suffices.
//
//   5. LINEAR_ORBIT_BZ <p> <m> <n> <r_H> <d_target> <n_info> <n_cover>
//      <mod_poly[0..2m]>
//      <r_H rows of H, each n ints in 0..p^(2m)-1>
//      <n_cover lines: perm[0..n-1] scale[0..n-1] frob_exp>
//      <for t = 0..n_info-1:
//         <K_dual = n - r_H ints of I_t>
//         <n_stab_t>
//         <n_stab_t lines: perm[0..n-1] scale[0..n-1] frob_exp>
//      >
//      Verifies d(ker(H^*)) >= d_target for any full-rank r_H x n matrix H over F_{q^2}
//      (0 <= r_H < n, div = 1 always since ker(H^*) is not assumed self-dual).
//
//   6. HERMITIAN_CX_ORBIT_BZ <p> <m> <n> <k_q> <d_target> <pure_to> <is_pure>
//                            <n_base> <r_0> <e> <d_1> <d_2> <aux_type> <n_a> <d_a>
//      <mod_poly[0..2m]>
//      <r_0 rows of H_0 (n_base cols)>
//      <e rows of U (n_base cols)>
//      <if d_1 >= 2: n_info_1 n_cover_1 + LinearOrbitCert for H_0>
//      <if d_2 >= 2 && r_0 + e < n_base: n_info_2 n_cover_2 + LinearOrbitCert for [H_0; U]>
//      <if aux_type == 1 (explicit):
//         <m_a = (n_a - e)/2 rows of S_a (n_a cols)>
//         <e rows of L_a (n_a cols)>
//         <if d_a >= 2: n_info_a n_cover_a + LinearOrbitCert for S_a>
//      >
//      Independently verifies full Quantum Construction X over F_{q^2} (pure or degenerate):
//        - rank(H_0)=r_0, H_0 H_0^dagger=0, rank([H_0;U])=r_0+e, U H_0^dagger=0,
//          constructive Hermitian congruence P_U (U U^dagger) P_U^dagger = -I_e;
//        - for explicit aux: rank(S_a)=m_a, S_a S_a^dagger=0, rank([S_a;L_a])=m_a+e,
//          L_a S_a^dagger=0, constructive congruence P_L (L_a L_a^dagger) P_L^dagger = +I_e;
//        - exact LINEAR_ORBIT_BZ (div=1) bounds d(H_0^{perp_H})>=d_1, d([H_0;U]^{perp_H})>=d_2,
//          and (for explicit aux) d(S_a^{perp_H})>=d_a under a shared max_ops budget.
//
// CLI:
//   w17_sym_bz_verifier [--threads T] [--max-ops M] [--timeout-sec S] [--force-scalar]
//
// Exit codes:
//   0: PASS <MODE> ...
//   1: FAIL LOW_WEIGHT ...
//   2: FAIL INVALID ...
//   3: FAIL TIMEOUT ...
//   4: FAIL OP_LIMIT ...

#include <algorithm>
#include <array>
#include <atomic>
#include <cerrno>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <limits>
#include <mutex>
#include <numeric>
#include <queue>
#include <string>
#include <thread>
#include <unordered_set>
#include <vector>

#if defined(W17_HAS_METAL) && W17_HAS_METAL
#include "w17_sym_bz_metal.h"
#else
#define W17_HAS_METAL 0
#endif

#if !defined(W17_FORCE_NO_NEON) && defined(__aarch64__)
#include <arm_neon.h>
#define W17_HAS_NEON 1
#else
#define W17_HAS_NEON 0
#endif

namespace {

constexpr int kMaxN = 128;
constexpr int kMaxQ = 256;
constexpr int kMaxAutGroup = 4096;
constexpr int kMaxAutGroupV2 = 65536;
constexpr int kMaxHGroup = 4096;
constexpr uint64_t kDefaultMaxOps = 120000000000000ULL;
constexpr int kDefaultTimeoutSec = 14400;

struct RunOpts {
    int part = 0, parts = 1;
    std::string receipt() const {
        if (parts == 1) return "PASS";
        return "PARTIAL-" + std::to_string(part) + "/" + std::to_string(parts);
    }
    // Route a whole canonical support, including all coefficient assignments.
    // Unsigned wraparound is defined. Collisions merely colocate work. Each
    // support has exactly one residue, independent of thread count and ISA.
    bool handles(const int* support, int size) const {
        if (parts == 1) return true;
        uint64_t h = static_cast<uint64_t>(size);
        for (int i = 0; i < size; ++i)
            h = (h ^ static_cast<uint64_t>(support[i])) * 1099511628211ULL;
        h ^= h >> 30;
        h *= 0xbf58476d1ce4e5b9ULL;
        h ^= h >> 27;
        h *= 0x94d049bb133111ebULL;
        h ^= h >> 31;
        return static_cast<int>(h % static_cast<uint64_t>(parts)) == part;
    }
    int threads = 2;
    uint64_t max_ops = kDefaultMaxOps;
    bool force_scalar = false;
    bool force_cpu = false;
    bool use_gpu = false;
    bool has_deadline = false;
    std::chrono::steady_clock::time_point deadline_tp{};
};

static inline bool deadline_expired(const RunOpts& opts) {
    return opts.has_deadline && std::chrono::steady_clock::now() >= opts.deadline_tp;
}

#if W17_HAS_METAL
static bool reslock_blocks_gpu() {
    const char* held = std::getenv("RESLOCK_HELD");
    if (held == nullptr || held[0] == '\0') return true;
    const std::string s(held);
    size_t pos = 0;
    while ((pos = s.find("gpu:", pos)) != std::string::npos) {
        bool left_ok = (pos == 0 || s[pos - 1] == ',' || s[pos - 1] == ';' || s[pos - 1] == ' ');
        if (left_ok) {
            size_t i = pos + 4;
            uint64_t val = 0;
            bool has_dig = false;
            while (i < s.size() && s[i] >= '0' && s[i] <= '9') {
                has_dig = true;
                if (val < 1000000ULL) val = val * 10ULL + static_cast<uint64_t>(s[i] - '0');
                ++i;
            }
            bool right_ok = (i == s.size() || s[i] == ',' || s[i] == ';' || s[i] == ' ');
            if (has_dig && right_ok && val >= 1ULL) return false;
        }
        pos += 4;
    }
    return true;
}
#endif

static bool parse_u64_strict(const std::string& s, uint64_t& out) {
    if (s.empty()) return false;
    for (char ch : s) {
        if (ch < '0' || ch > '9') return false;
    }
    errno = 0;
    char* endp = nullptr;
    unsigned long long v = std::strtoull(s.c_str(), &endp, 10);
    if (errno == ERANGE || !endp || *endp != '\0') return false;
    out = static_cast<uint64_t>(v);
    return true;
}

static bool parse_int_strict(const std::string& s, int& out) {
    uint64_t u = 0;
    if (!parse_u64_strict(s, u)) return false;
    if (u > static_cast<uint64_t>(std::numeric_limits<int>::max())) return false;
    out = static_cast<int>(u);
    return true;
}

static bool is_prime_int(int n) {
    if (n < 2) return false;
    if (n % 2 == 0) return n == 2;
    for (int d = 3; d * d <= n; d += 2) {
        if (n % d == 0) return false;
    }
    return true;
}

// ---------------------------------------------------------------------------
// Exact Finite Field F_{p^deg} (Q <= 256) with Rabin Irreducibility Test
// ---------------------------------------------------------------------------

using Poly = std::vector<int>;

static void poly_trim(Poly& a) {
    while (!a.empty() && a.back() == 0) a.pop_back();
}

static int mod_inv_prime(int a, int p) {
    a %= p;
    if (a < 0) a += p;
    if (a == 0) return 0;
    int t = 0, newt = 1;
    int r = p, newr = a;
    while (newr != 0) {
        int q = r / newr;
        int tmp_t = t - q * newt; t = newt; newt = tmp_t;
        int tmp_r = r - q * newr; r = newr; newr = tmp_r;
    }
    if (t < 0) t += p;
    return t;
}

static uint64_t pow_sat(uint64_t base, int exp) {
    uint64_t res = 1ULL;
    for (int i = 0; i < exp; ++i) {
        if (base > 0 && res > std::numeric_limits<uint64_t>::max() / base) {
            return std::numeric_limits<uint64_t>::max();
        }
        res *= base;
    }
    return res;
}

static Poly poly_mod(Poly a, Poly m, int p) {
    for (int& v : a) {
        v %= p;
        if (v < 0) v += p;
    }
    for (int& v : m) {
        v %= p;
        if (v < 0) v += p;
    }
    poly_trim(a);
    poly_trim(m);
    if (m.empty()) return {};
    int dm = static_cast<int>(m.size()) - 1;
    int lc = m.back();
    int inv_lc = (lc == 1) ? 1 : mod_inv_prime(lc, p);
    while (!a.empty() && static_cast<int>(a.size()) - 1 >= dm) {
        int c = (a.back() * inv_lc) % p;
        int sh = static_cast<int>(a.size()) - 1 - dm;
        for (int i = 0; i <= dm; ++i) {
            a[sh + i] = ((a[sh + i] - c * m[i]) % p + p) % p;
        }
        poly_trim(a);
    }
    return a;
}

static Poly poly_mul_mod(const Poly& a, const Poly& b, const Poly& m, int p) {
    if (a.empty() || b.empty()) return {};
    Poly res(a.size() + b.size() - 1, 0);
    for (size_t i = 0; i < a.size(); ++i) {
        if (!a[i]) continue;
        for (size_t j = 0; j < b.size(); ++j) {
            if (b[j]) res[i + j] = (res[i + j] + a[i] * b[j]) % p;
        }
    }
    return poly_mod(std::move(res), m, p);
}

static Poly poly_pow_mod(Poly base, uint64_t exp, const Poly& m, int p) {
    Poly res = {1};
    base = poly_mod(std::move(base), m, p);
    while (exp > 0) {
        if (exp & 1ULL) res = poly_mul_mod(res, base, m, p);
        exp >>= 1ULL;
        if (exp > 0) base = poly_mul_mod(base, base, m, p);
    }
    return res;
}

static Poly poly_gcd(Poly a, Poly b, int p) {
    poly_trim(a);
    poly_trim(b);
    while (!b.empty()) {
        Poly r = poly_mod(std::move(a), b, p);
        a = std::move(b);
        b = std::move(r);
    }
    if (!a.empty()) {
        int lc = a.back();
        int inv = 1;
        for (int x = 1; x < p; ++x) {
            if ((x * lc) % p == 1) { inv = x; break; }
        }
        for (int& v : a) v = (v * inv) % p;
    }
    return a;
}

static bool is_irreducible_rabin(int p, int deg, const Poly& poly) {
    if (!is_prime_int(p) || deg < 1 || static_cast<int>(poly.size()) != deg + 1 || poly[deg] != 1) {
        return false;
    }
    for (int v : poly) {
        if (v < 0 || v >= p) return false;
    }
    if (deg == 1) return true;
    Poly x_poly = {0, 1};
    Poly x_pow = x_poly;
    for (int i = 0; i < deg; ++i) {
        x_pow = poly_pow_mod(x_pow, static_cast<uint64_t>(p), poly, p);
    }
    Poly diff = x_pow;
    if (diff.size() < 2) diff.resize(2, 0);
    diff[1] = (diff[1] - 1 + p) % p;
    poly_trim(diff);
    if (!diff.empty()) return false;

    int tmp = deg;
    std::vector<int> pfacs;
    for (int d = 2; d * d <= tmp; ++d) {
        if (tmp % d == 0) {
            pfacs.push_back(d);
            while (tmp % d == 0) tmp /= d;
        }
    }
    if (tmp > 1) pfacs.push_back(tmp);

    for (int pf : pfacs) {
        int e = deg / pf;
        Poly xp = x_poly;
        for (int i = 0; i < e; ++i) {
            xp = poly_pow_mod(xp, static_cast<uint64_t>(p), poly, p);
        }
        if (xp.size() < 2) xp.resize(2, 0);
        xp[1] = (xp[1] - 1 + p) % p;
        poly_trim(xp);
        Poly g = poly_gcd(poly, xp, p);
        if (g.size() != 1 || g[0] != 1) return false;
    }
    return true;
}

struct GF {
    int p = 2, m = 1, deg = 2, q = 2, Q = 4;
    uint8_t add[kMaxQ][kMaxQ]{};
    uint8_t sub[kMaxQ][kMaxQ]{};
    uint8_t mul[kMaxQ][kMaxQ]{};
    uint8_t inv[kMaxQ]{};
    uint8_t neg[kMaxQ]{};
    uint8_t conj[kMaxQ]{};     // x -> x^q
    uint8_t frob[8][kMaxQ]{};  // frob[e][x] = x^{p^e} for 0 <= e < deg = 2m

    bool init_fq2(int prime, int m_exp, const Poly& poly) {
        if (!is_prime_int(prime) || m_exp < 1 || m_exp > 4) return false;
        long long qv = 1;
        for (int i = 0; i < m_exp; ++i) {
            if (qv > kMaxQ / prime) return false;
            qv *= prime;
        }
        if (qv > kMaxQ / qv) return false;
        int d = 2 * m_exp;
        if (!is_irreducible_rabin(prime, d, poly)) return false;
        p = prime;
        m = m_exp;
        deg = d;
        q = static_cast<int>(qv);
        Q = static_cast<int>(qv * qv);

        std::vector<int> pw(deg + 1, 1);
        for (int i = 1; i <= deg; ++i) pw[i] = pw[i - 1] * p;
        auto dec = [&](int u, std::vector<int>& out) {
            for (int i = 0; i < deg; ++i) out[i] = (u / pw[i]) % p;
        };
        auto enc = [&](const std::vector<int>& v) -> uint8_t {
            int s = 0;
            for (int i = 0; i < deg; ++i) s += ((v[i] % p + p) % p) * pw[i];
            return static_cast<uint8_t>(s);
        };
        std::vector<int> da(deg), db(deg), pr(2 * deg);
        for (int a = 0; a < Q; ++a) {
            dec(a, da);
            for (int b = 0; b < Q; ++b) {
                dec(b, db);
                std::vector<int> ds(deg), dd(deg);
                for (int i = 0; i < deg; ++i) {
                    ds[i] = (da[i] + db[i]) % p;
                    dd[i] = (da[i] - db[i] + p) % p;
                }
                add[a][b] = enc(ds);
                sub[a][b] = enc(dd);
                std::fill(pr.begin(), pr.end(), 0);
                for (int i = 0; i < deg; ++i) {
                    if (!da[i]) continue;
                    for (int j = 0; j < deg; ++j) {
                        if (db[j]) pr[i + j] = (pr[i + j] + da[i] * db[j]) % p;
                    }
                }
                for (int k = 2 * deg - 2; k >= deg; --k) {
                    int c = pr[k];
                    if (c) {
                        int sh = k - deg;
                        for (int j = 0; j <= deg; ++j) {
                            pr[sh + j] = ((pr[sh + j] - c * poly[j]) % p + p) % p;
                        }
                    }
                }
                mul[a][b] = enc(pr);
            }
            neg[a] = sub[0][a];
        }
        inv[0] = 0;
        for (int a = 1; a < Q; ++a) {
            inv[a] = 0;
            for (int b = 1; b < Q; ++b) {
                if (mul[a][b] == 1) { inv[a] = static_cast<uint8_t>(b); break; }
            }
            if (inv[a] == 0) return false;
        }
        for (int a = 0; a < Q; ++a) {
            uint8_t r = 1, b = static_cast<uint8_t>(a);
            int e = q;
            while (e > 0) {
                if (e & 1) r = mul[r][b];
                b = mul[b][b];
                e >>= 1;
            }
            conj[a] = (a == 0) ? 0 : r;
        }
        for (int a = 0; a < Q; ++a) {
            frob[0][a] = static_cast<uint8_t>(a);
            uint8_t rp = 1, bp = static_cast<uint8_t>(a);
            int ep = p;
            while (ep > 0) {
                if (ep & 1) rp = mul[rp][bp];
                bp = mul[bp][bp];
                ep >>= 1;
            }
            frob[1][a] = (a == 0) ? 0 : rp;
        }
        for (int e = 2; e < deg; ++e) {
            for (int a = 0; a < Q; ++a) {
                frob[e][a] = frob[1][frob[e - 1][a]];
            }
        }
        for (int a = 0; a < Q; ++a) {
            if (frob[m][a] != conj[a]) return false;
        }
        return true;
    }
};

using Mat = std::vector<std::vector<uint8_t>>;

static int rref_ordered(
    const GF& F,
    Mat& M,
    int rows,
    int cols,
    const std::vector<int>& col_ord,
    std::vector<int>& pivs
) {
    pivs.clear();
    int r = 0;
    for (int idx = 0; idx < cols && r < rows; ++idx) {
        int c = col_ord[idx];
        int piv = -1;
        for (int i = r; i < rows; ++i) {
            if (M[i][c]) { piv = i; break; }
        }
        if (piv < 0) continue;
        if (piv != r) std::swap(M[r], M[piv]);
        uint8_t ip = F.inv[M[r][c]];
        if (ip != 1) {
            for (int j = 0; j < cols; ++j) M[r][j] = F.mul[ip][M[r][j]];
        }
        for (int i = 0; i < rows; ++i) {
            if (i != r && M[i][c]) {
                uint8_t fac = M[i][c];
                for (int j = 0; j < cols; ++j) {
                    if (M[r][j]) M[i][j] = F.sub[M[i][j]][F.mul[fac][M[r][j]]];
                }
            }
        }
        pivs.push_back(c);
        ++r;
    }
    return r;
}

static bool in_rowspace_rref(
    const GF& F,
    const Mat& R,
    const std::vector<int>& pivs,
    int cols,
    const std::vector<uint8_t>& v
) {
    std::vector<uint8_t> tmp = v;
    for (size_t i = 0; i < pivs.size(); ++i) {
        int pc = pivs[i];
        uint8_t fac = tmp[pc];
        if (!fac) continue;
        for (int c = 0; c < cols; ++c) {
            if (R[i][c]) tmp[c] = F.sub[tmp[c]][F.mul[fac][R[i][c]]];
        }
    }
    for (int c = 0; c < cols; ++c) {
        if (tmp[c] != 0) return false;
    }
    return true;
}

struct MonoAut {
    std::vector<int> perm;
    std::vector<uint8_t> scale;
    int frob_exp = 0;  // prime-field Frobenius exponent in [0, F.deg - 1]: x -> x^{p^{frob_exp}}
};

static bool read_mono_aut(int n, const GF& F, bool with_frob, bool prime_frob_mode, MonoAut& out) {
    out.perm.assign(n, 0);
    out.scale.assign(n, 0);
    out.frob_exp = 0;
    std::vector<uint8_t> seen(n, 0);
    for (int j = 0; j < n; ++j) {
        int pv = 0;
        if (!(std::cin >> pv) || pv < 0 || pv >= n || seen[pv]) return false;
        seen[pv] = 1;
        out.perm[j] = pv;
    }
    for (int j = 0; j < n; ++j) {
        int sv = 0;
        if (!(std::cin >> sv) || sv <= 0 || sv >= F.Q) return false;
        out.scale[j] = static_cast<uint8_t>(sv);
    }
    if (with_frob) {
        int fe = 0;
        if (prime_frob_mode) {
            if (!(std::cin >> fe) || fe < 0 || fe >= F.deg) return false;
            out.frob_exp = fe;
        } else {
            if (!(std::cin >> fe) || (fe != 0 && fe != 1)) return false;
            out.frob_exp = fe * F.m;
        }
    }
    return true;
}

static bool preserves_hermitian_norm(const GF& F, int n, const MonoAut& aut) {
    if (n <= 0 || static_cast<int>(aut.scale.size()) != n) return false;
    uint8_t nu0 = F.mul[aut.scale[0]][F.conj[aut.scale[0]]];
    if (nu0 == 0) return false;
    for (int j = 1; j < n; ++j) {
        if (F.mul[aut.scale[j]][F.conj[aut.scale[j]]] != nu0) return false;
    }
    return true;
}

static bool preserves_code(
    const GF& F,
    const Mat& H,
    const Mat& H_rref,
    const std::vector<int>& H_pivs,
    int n,
    const MonoAut& aut
) {
    std::vector<uint8_t> img(n, 0);
    for (const auto& row : H) {
        for (int j = 0; j < n; ++j) {
            uint8_t v = F.mul[row[j]][aut.scale[j]];
            if (aut.frob_exp > 0) v = F.frob[aut.frob_exp][v];
            img[aut.perm[j]] = v;
        }
        if (!in_rowspace_rref(F, H_rref, H_pivs, n, img)) return false;
    }
    return true;
}

static bool preserves_dual_nullspace(
    const GF& F,
    const Mat& H_conj,
    const Mat& G_dual,
    int n,
    const MonoAut& aut
) {
    if (H_conj.empty()) return true;
    std::vector<uint8_t> img(n, 0);
    for (const auto& row : G_dual) {
        for (int j = 0; j < n; ++j) {
            uint8_t v = F.mul[row[j]][aut.scale[j]];
            if (aut.frob_exp > 0) v = F.frob[aut.frob_exp][v];
            img[aut.perm[j]] = v;
        }
        for (const auto& hrow : H_conj) {
            uint8_t acc = 0;
            for (int c = 0; c < n; ++c) {
                if (hrow[c] && img[c]) {
                    acc = F.add[acc][F.mul[hrow[c]][img[c]]];
                }
            }
            if (acc != 0) return false;
        }
    }
    return true;
}

static bool is_transitive_on(
    int n,
    const std::vector<std::vector<int>>& perms,
    const std::vector<uint8_t>& allowed,
    int start_pt
) {
    if (!allowed[start_pt]) return false;
    std::vector<uint8_t> vis(n, 0);
    std::queue<int> q;
    vis[start_pt] = 1;
    q.push(start_pt);
    while (!q.empty()) {
        int u = q.front();
        q.pop();
        for (const auto& p : perms) {
            int v = p[u];
            if (allowed[v] && !vis[v]) {
                vis[v] = 1;
                q.push(v);
            }
        }
    }
    for (int i = 0; i < n; ++i) {
        if (allowed[i] && !vis[i]) return false;
    }
    return true;
}

struct PermGroup {
    int n = 0;
    std::vector<std::vector<int>> elems;

    static std::string pack_perm_key(const std::vector<int>& p) {
        std::string s(p.size(), '\0');
        for (size_t i = 0; i < p.size(); ++i) s[i] = static_cast<char>(p[i]);
        return s;
    }

    bool build(
        int n_pts,
        const std::vector<std::vector<int>>& gens,
        int cap,
        const RunOpts* opts = nullptr,
        bool* timed_out = nullptr
    ) {
        n = n_pts;
        std::vector<int> id(n);
        for (int i = 0; i < n; ++i) id[i] = i;
        elems.clear();
        elems.push_back(id);
        if (opts && deadline_expired(*opts)) {
            if (timed_out) *timed_out = true;
            return false;
        }
        if (gens.empty()) return true;

        std::unordered_set<std::string> seen;
        seen.reserve(static_cast<size_t>(std::min(cap, 1024)) * 2ULL);
        seen.insert(pack_perm_key(id));

        uint64_t steps = 0;
        for (size_t idx = 0; idx < elems.size() && static_cast<int>(elems.size()) < cap; ++idx) {
            for (const auto& g : gens) {
                if (opts && ((++steps & 1023ULL) == 0ULL) && deadline_expired(*opts)) {
                    if (timed_out) *timed_out = true;
                    return false;
                }
                std::vector<int> prod(n);
                for (int i = 0; i < n; ++i) prod[i] = g[elems[idx][i]];
                std::string key = pack_perm_key(prod);
                if (seen.insert(std::move(key)).second) {
                    elems.push_back(std::move(prod));
                    if (static_cast<int>(elems.size()) >= cap) break;
                }
            }
        }
        if (static_cast<int>(elems.size()) >= cap) {
            bool closed = true;
            for (size_t idx = 0; idx < elems.size() && closed; ++idx) {
                for (const auto& g : gens) {
                    if (opts && ((++steps & 1023ULL) == 0ULL) && deadline_expired(*opts)) {
                        if (timed_out) *timed_out = true;
                        return false;
                    }
                    std::vector<int> prod(n);
                    for (int i = 0; i < n; ++i) prod[i] = g[elems[idx][i]];
                    if (seen.find(pack_perm_key(prod)) == seen.end()) { closed = false; break; }
                }
            }
            if (!closed) {
                elems.clear();
                elems.push_back(id);
                for (const auto& g : gens) {
                    if (opts && deadline_expired(*opts)) {
                        if (timed_out) *timed_out = true;
                        return false;
                    }
                    std::vector<std::vector<int>> cyc;
                    cyc.push_back(id);
                    std::vector<int> cur = g;
                    while (cur != id && static_cast<int>(cyc.size()) < cap) {
                        if (opts && ((++steps & 1023ULL) == 0ULL) && deadline_expired(*opts)) {
                            if (timed_out) *timed_out = true;
                            return false;
                        }
                        cyc.push_back(cur);
                        std::vector<int> nxt(n);
                        for (int i = 0; i < n; ++i) nxt[i] = g[cur[i]];
                        cur = std::move(nxt);
                    }
                    if (cur == id && cyc.size() > elems.size()) {
                        elems = std::move(cyc);
                    }
                }
            }
        }
        return true;
    }

    bool build_strict(
        int n_pts,
        const std::vector<std::vector<int>>& gens,
        int cap,
        const RunOpts* opts = nullptr,
        bool* timed_out = nullptr
    ) {
        n = n_pts;
        std::vector<int> id(n);
        for (int i = 0; i < n; ++i) id[i] = i;
        elems.clear();
        elems.push_back(id);
        if (opts && deadline_expired(*opts)) {
            if (timed_out) *timed_out = true;
            return false;
        }
        if (gens.empty()) return true;

        std::unordered_set<std::string> seen;
        seen.reserve(static_cast<size_t>(std::min(cap, 2048)) * 2ULL);
        seen.insert(pack_perm_key(id));

        uint64_t steps = 0;
        for (size_t idx = 0; idx < elems.size(); ++idx) {
            for (const auto& g : gens) {
                if (opts && ((++steps & 1023ULL) == 0ULL) && deadline_expired(*opts)) {
                    if (timed_out) *timed_out = true;
                    return false;
                }
                std::vector<int> prod(n);
                for (int i = 0; i < n; ++i) prod[i] = g[elems[idx][i]];
                std::string key = pack_perm_key(prod);
                if (seen.find(key) == seen.end()) {
                    if (static_cast<int>(elems.size()) >= cap) return false;
                    seen.insert(std::move(key));
                    elems.push_back(std::move(prod));
                }
            }
        }
        return true;
    }
};

static bool extend_subgroup_capped(
    PermGroup& H,
    int n_pts,
    const std::vector<std::vector<int>>& base_gens,
    const std::vector<std::vector<int>>& extra_elems,
    int cap,
    const RunOpts* opts = nullptr,
    bool* timed_out = nullptr
) {
    if (!H.build(n_pts, base_gens, cap, opts, timed_out)) return false;
    if (extra_elems.empty() || static_cast<int>(H.elems.size()) * 2 > cap) return true;
    std::vector<std::vector<int>> cur_gens;
    cur_gens.reserve(16);
    std::unordered_set<std::string> seen;
    std::unordered_set<std::string> rejected;
    auto rebuild_seen = [&]() {
        seen.clear();
        seen.reserve(H.elems.size() * 2ULL + 8ULL);
        for (const auto& e : H.elems) seen.insert(PermGroup::pack_perm_key(e));
    };
    rebuild_seen();
    // Seed cur_gens from H (minimal generating set if base_gens overflowed cap, else base_gens)
    {
        PermGroup check_base;
        bool base_to = false;
        if (check_base.build_strict(n_pts, base_gens, cap, opts, &base_to)) {
            if (check_base.elems.size() == H.elems.size()) cur_gens = base_gens;
        } else if (base_to) {
            if (timed_out) *timed_out = true;
            return false;
        }
        if (cur_gens.empty() && H.elems.size() > 1) {
            cur_gens.push_back(H.elems[1]);
        }
    }
    for (const auto& lp : extra_elems) {
        if (opts && deadline_expired(*opts)) {
            if (timed_out) *timed_out = true;
            return false;
        }
        // By Lagrange's theorem, any proper supergroup of H has order >= 2 * |H|.
        if (static_cast<int>(H.elems.size()) * 2 > cap) break;
        std::string key = PermGroup::pack_perm_key(lp);
        if (seen.find(key) != seen.end() || rejected.find(key) != rejected.end()) continue;
        std::vector<std::vector<int>> cand_gens = cur_gens;
        cand_gens.push_back(lp);
        PermGroup cand;
        bool cand_to = false;
        if (cand.build_strict(n_pts, cand_gens, cap, opts, &cand_to)) {
            H = std::move(cand);
            cur_gens = std::move(cand_gens);
            rebuild_seen();
            rejected.clear();
        } else if (cand_to) {
            if (timed_out) *timed_out = true;
            return false;
        } else {
            // Every element in H * lp or lp * H generates the same oversized supergroup <H, lp>.
            rejected.insert(std::move(key));
            if (rejected.size() < 65536ULL) {
                std::vector<int> coset(n_pts);
                for (const auto& h : H.elems) {
                    for (int i = 0; i < n_pts; ++i) coset[i] = lp[h[i]];
                    rejected.insert(PermGroup::pack_perm_key(coset));
                    for (int i = 0; i < n_pts; ++i) coset[i] = h[lp[i]];
                    rejected.insert(PermGroup::pack_perm_key(coset));
                }
            }
        }
    }
    return true;
}

#if W17_HAS_NEON
// Exact reflected radix-base Gray-code helper: visits all base^L tuples in {0..base-1}^L
// starting from (0, ..., 0), changing exactly one coordinate per step.
template <typename EvalFn, typename StepFn>
static inline void run_gray_code(
    int L,
    int base,
    std::atomic<bool>& stop_flag,
    EvalFn&& eval_fn,
    StepFn&& step_fn
) {
    if (L <= 0) {
        eval_fn();
        return;
    }
    int digit[kMaxN]{};
    int dir[kMaxN];
    for (int i = 0; i < L; ++i) dir[i] = 1;
    for (;;) {
        eval_fn();
        if (stop_flag.load(std::memory_order_relaxed)) return;
        int idx = 0;
        while (idx < L) {
            int nd = digit[idx] + dir[idx];
            if (nd >= 0 && nd < base) {
                int old_a = digit[idx] + 1;
                int new_a = nd + 1;
                digit[idx] = nd;
                for (int j = 0; j < idx; ++j) dir[j] = -dir[j];
                step_fn(idx, old_a, new_a);
                break;
            }
            ++idx;
        }
        if (idx == L) break;
    }
}

static inline void add_f9_planes_u64(
    uint64_t& x0, uint64_t& x1, uint64_t& x2, uint64_t& x3,
    uint64_t y0, uint64_t y1, uint64_t y2, uint64_t y3
) {
    uint64_t a0 = x0 ^ y0;
    uint64_t b0 = x1 ^ y1;
    uint64_t z0 = (a0 & ~b0) | (x1 & y1);
    uint64_t z1 = (b0 & ~a0) | (x0 & y0);
    x0 = z0;
    x1 = z1;
    uint64_t a1 = x2 ^ y2;
    uint64_t b1 = x3 ^ y3;
    uint64_t z2 = (a1 & ~b1) | (x3 & y3);
    uint64_t z3 = (b1 & ~a1) | (x2 & y2);
    x2 = z2;
    x3 = z3;
}

static inline uint8x16_t neon_popcnt16_u16(uint16x8_t m0, uint16x8_t m1) {
    uint8x16_t c0 = vcntq_u8(vreinterpretq_u8_u16(m0));
    uint8x16_t c1 = vcntq_u8(vreinterpretq_u8_u16(m1));
    return vpaddq_u8(c0, c1);
}

static inline uint8x16_t neon_popcnt16_u32(uint32x4_t m0, uint32x4_t m1, uint32x4_t m2, uint32x4_t m3) {
    uint8x16_t c0 = vcntq_u8(vreinterpretq_u8_u32(m0));
    uint8x16_t c1 = vcntq_u8(vreinterpretq_u8_u32(m1));
    uint8x16_t c2 = vcntq_u8(vreinterpretq_u8_u32(m2));
    uint8x16_t c3 = vcntq_u8(vreinterpretq_u8_u32(m3));
    uint8x16_t p01 = vpaddq_u8(c0, c1);
    uint8x16_t p23 = vpaddq_u8(c2, c3);
    return vpaddq_u8(p01, p23);
}

static inline uint8x16_t neon_popcnt16_u64(
    uint64x2_t m0, uint64x2_t m1, uint64x2_t m2, uint64x2_t m3,
    uint64x2_t m4, uint64x2_t m5, uint64x2_t m6, uint64x2_t m7
) {
    uint8x16_t p01 = vpaddq_u8(vcntq_u8(vreinterpretq_u8_u64(m0)), vcntq_u8(vreinterpretq_u8_u64(m1)));
    uint8x16_t p23 = vpaddq_u8(vcntq_u8(vreinterpretq_u8_u64(m2)), vcntq_u8(vreinterpretq_u8_u64(m3)));
    uint8x16_t p45 = vpaddq_u8(vcntq_u8(vreinterpretq_u8_u64(m4)), vcntq_u8(vreinterpretq_u8_u64(m5)));
    uint8x16_t p67 = vpaddq_u8(vcntq_u8(vreinterpretq_u8_u64(m6)), vcntq_u8(vreinterpretq_u8_u64(m7)));
    uint8x16_t q03 = vpaddq_u8(p01, p23);
    uint8x16_t q47 = vpaddq_u8(p45, p67);
    return vpaddq_u8(q03, q47);
}
#endif

struct SharedOpBudget {
    std::atomic<uint64_t> reserved_ops;
    std::atomic<bool> drain_credits{false};
    std::atomic<int> bulk_holders{0};
    const uint64_t max_ops;
    const int n_workers;

    SharedOpBudget(uint64_t initial_ops, uint64_t limit, int workers)
        : reserved_ops(initial_ops), max_ops(limit), n_workers(workers) {}
};

struct WorkerCreditLease {
    static constexpr uint64_t kBulkChunk = 65536ULL;
    static constexpr uint64_t kBulkGate = 16777216ULL;

    SharedOpBudget& budget;
    uint64_t local_credit = 0;
    uint64_t local_spent = 0;
    bool has_bulk_hold = false;

    explicit WorkerCreditLease(SharedOpBudget& b) : budget(b) {}

    void release_credit() {
        if (local_credit > 0) {
            budget.reserved_ops.fetch_sub(local_credit, std::memory_order_acq_rel);
            local_credit = 0;
        }
        if (has_bulk_hold) {
            budget.bulk_holders.fetch_sub(1, std::memory_order_seq_cst);
            has_bulk_hold = false;
        }
    }

    inline void maybe_drain() {
        if (__builtin_expect(has_bulk_hold && budget.drain_credits.load(std::memory_order_relaxed), 0)) {
            release_credit();
        }
    }

    template <typename RecordTimeoutFn>
    bool take_ops(
        uint64_t need,
        const RunOpts& opts,
        std::atomic<bool>& stop_flag,
        RecordTimeoutFn&& record_timeout
    ) {
        if (stop_flag.load(std::memory_order_relaxed)) {
            release_credit();
            return false;
        }
        maybe_drain();
        if (local_credit >= need) {
            local_credit -= need;
            local_spent += need;
            if (local_credit == 0 && has_bulk_hold) {
                budget.bulk_holders.fetch_sub(1, std::memory_order_seq_cst);
                has_bulk_hold = false;
            }
            return true;
        }
        if (deadline_expired(opts)) {
            release_credit();
            record_timeout();
            return false;
        }
        bool drained_once = (budget.n_workers <= 1);
        for (;;) {
            if (stop_flag.load(std::memory_order_relaxed)) {
                release_credit();
                return false;
            }
            if (deadline_expired(opts)) {
                release_credit();
                record_timeout();
                return false;
            }
            maybe_drain();
            uint64_t deficit = need - local_credit;
            uint64_t cur_r = budget.reserved_ops.load(std::memory_order_acquire);
            uint64_t avail = (cur_r < budget.max_ops) ? (budget.max_ops - cur_r) : 0ULL;
            if (avail < deficit) {
                if (local_credit > 0 || has_bulk_hold) {
                    release_credit();
                    continue;
                }
                const uint64_t max_reclaim = static_cast<uint64_t>(budget.n_workers) * kBulkChunk;
                if (drained_once || (deficit - avail) > max_reclaim) {
                    return false;
                }
                budget.drain_credits.store(true, std::memory_order_seq_cst);
                while (budget.bulk_holders.load(std::memory_order_seq_cst) > 0) {
                    if (stop_flag.load(std::memory_order_relaxed)) return false;
                    if (deadline_expired(opts)) {
                        record_timeout();
                        return false;
                    }
                    std::this_thread::yield();
                }
                drained_once = true;
                continue;
            }
            bool want_bulk = (avail >= kBulkGate) && (deficit < kBulkChunk) &&
                             (budget.n_workers <= 1 || !budget.drain_credits.load(std::memory_order_relaxed));
            uint64_t take = deficit;
            if (want_bulk) {
                if (budget.n_workers > 1 && !has_bulk_hold) {
                    budget.bulk_holders.fetch_add(1, std::memory_order_seq_cst);
                    has_bulk_hold = true;
                    if (budget.drain_credits.load(std::memory_order_seq_cst)) {
                        release_credit();
                        continue;
                    }
                }
                take = std::min<uint64_t>(avail, kBulkChunk);
            }
            if (budget.reserved_ops.compare_exchange_weak(
                    cur_r, cur_r + take, std::memory_order_acq_rel, std::memory_order_acquire)) {
                local_credit += take;
                local_credit -= need;
                local_spent += need;
                if (local_credit == 0 && has_bulk_hold) {
                    budget.bulk_holders.fetch_sub(1, std::memory_order_seq_cst);
                    has_bulk_hold = false;
                }
                return true;
            }
        }
    }
};

// Shared exact BZ search on one systematic block G_sys (k_rows x n, ordered as [U_t | F_t | other_cols],
// where U_t has size k_u = k_rows - delta_free, F_t has size delta_free in {0, 1, 2}, and other_cols
// has size r_cols = n - k_rows) with stabilizer orbit group Gp <= Sym(k_u).
static void check_systematic_block(
    const GF& F,
    const Mat& G_sys,
    const std::vector<int>& other_cols,
    const PermGroup& Gp,
    int k_rows,
    int r_cols,
    int w_max,
    int d_target,
    const RunOpts& opts,
    std::atomic<uint64_t>& global_ops,
    std::atomic<int>& fail_status,
    std::atomic<int>& fail_wt,
    std::atomic<bool>& stop_flag,
    int delta_free = 0,
    std::atomic<uint64_t>* gpu_ops_out = nullptr
) {
    const int k_u = k_rows - delta_free;
    if (k_u < 1 || delta_free < 0 || delta_free > 2) return;
    if ((w_max <= 0 && delta_free == 0) || stop_flag.load(std::memory_order_relaxed)) return;
    constexpr size_t kSubBatch = 65536;
    const uint64_t max_ops = opts.max_ops;
    const int threads = opts.threads;
#if W17_HAS_NEON
    const bool force_scalar = opts.force_scalar;
#endif
    constexpr uint64_t kTickFlush = 262144ULL;

    auto record_op_limit = [&]() {
        int expected = 0;
        fail_status.compare_exchange_strong(expected, 4, std::memory_order_relaxed);
        stop_flag.store(true, std::memory_order_relaxed);
    };
    auto record_timeout = [&]() {
        int expected = 0;
        fail_status.compare_exchange_strong(expected, 3, std::memory_order_relaxed);
        stop_flag.store(true, std::memory_order_relaxed);
    };
#if W17_HAS_METAL
    auto record_metal_error = [&]() {
        int expected = 0;
        fail_status.compare_exchange_strong(expected, 2, std::memory_order_relaxed);
        stop_flag.store(true, std::memory_order_relaxed);
    };
#endif
    auto check_deadline_now = [&]() -> bool {
        if (opts.has_deadline && std::chrono::steady_clock::now() >= opts.deadline_tp) {
            record_timeout();
            return false;
        }
        return !stop_flag.load(std::memory_order_relaxed);
    };

    const int Q = F.Q;
    const int m_shift = (Q <= 32) ? 5 : ((Q <= 64) ? 6 : 8);
    const int m_stride = 1 << m_shift;
    alignas(64) uint8_t add32[32][32]{};
    if (Q <= 32) {
        for (int a = 0; a < Q; ++a)
            for (int b = 0; b < Q; ++b)
                add32[a][b] = F.add[a][b];
    }

    std::vector<std::vector<std::vector<uint8_t>>> sr(
        k_rows, std::vector<std::vector<uint8_t>>(Q, std::vector<uint8_t>(r_cols, 0))
    );
    std::vector<std::vector<std::vector<uint8_t>>> neg_sr(
        k_rows, std::vector<std::vector<uint8_t>>(Q, std::vector<uint8_t>(r_cols, 0))
    );
    std::vector<std::vector<int>> z_cols(k_rows);
    std::vector<std::vector<uint8_t>> match_flat(k_rows);

    // Bit-sliced tables for Q == 4 (all r_cols <= 128), plus NEON-only tables for Q in {9, 16, 25, 49, 64}
    std::vector<std::array<uint64_t, 4>> q4_lo0(k_rows, {0, 0, 0, 0});
    std::vector<std::array<uint64_t, 4>> q4_hi0(k_rows, {0, 0, 0, 0});
    std::vector<std::array<uint64_t, 4>> q4_lo1(k_rows, {0, 0, 0, 0});
    std::vector<std::array<uint64_t, 4>> q4_hi1(k_rows, {0, 0, 0, 0});
#if W17_HAS_NEON
    std::vector<std::array<std::array<uint64_t, 4>, 9>> q9_planes;
    std::vector<std::array<std::array<uint32_t, 4>, 16>> q16_planes;
    std::vector<std::array<std::array<uint32_t, 6>, 64>> q64_planes;
    if (Q == 9 && r_cols <= 64) {
        q9_planes.assign(k_rows, {});
    }
    if (Q == 16 && r_cols <= 32) {
        q16_planes.assign(k_rows, {});
    }
    if (Q == 64 && F.p == 2 && r_cols <= 32) {
        q64_planes.assign(k_rows, {});
    }

    // Prime-squared digit split / pack tables for Q = 9, 25, 49 (p in {3, 5, 7}, m == 1)
    const bool is_odd_p2 = (F.m == 1 && (F.p == 3 || F.p == 5 || F.p == 7));
    const int p2_shift = (F.p == 3) ? 2 : 3;
    const int p2_hist_sz = (F.p == 3) ? 16 : ((F.p == 5) ? 48 : 64);
    uint8_t p2_lo[kMaxQ]{};
    uint8_t p2_hi[kMaxQ]{};
    uint8_t p2_pack[kMaxQ]{};
    if (is_odd_p2) {
        for (int v = 0; v < Q; ++v) {
            p2_lo[v] = static_cast<uint8_t>(v % F.p);
            p2_hi[v] = static_cast<uint8_t>(v / F.p);
            p2_pack[v] = static_cast<uint8_t>((p2_hi[v] << p2_shift) | p2_lo[v]);
        }
    }
#endif

    for (int r = 0; r < k_rows; ++r) {
        match_flat[r].assign(static_cast<size_t>(r_cols) * static_cast<size_t>(m_stride), 0);
        for (int j = 0; j < r_cols; ++j) {
            uint8_t v = G_sys[r][other_cols[j]];
            if (v == 0) {
                z_cols[r].push_back(j);
            } else {
                uint8_t inv_p = F.inv[v];
                uint8_t* dst = match_flat[r].data() + (static_cast<size_t>(j) << m_shift);
                dst[0] = 0;
                for (int u = 1; u < Q; ++u) {
                    dst[u] = F.mul[F.neg[u]][inv_p];
                }
            }
            for (int a = 1; a < Q; ++a) {
                uint8_t mv = F.mul[a][v];
                sr[r][a][j] = mv;
                neg_sr[r][a][j] = F.neg[mv];
                if (Q == 4) {
                    if (j < 64) {
                        if (mv & 1U) q4_lo0[r][a] |= (1ULL << j);
                        if (mv & 2U) q4_hi0[r][a] |= (1ULL << j);
                    } else {
                        int jb = j - 64;
                        if (mv & 1U) q4_lo1[r][a] |= (1ULL << jb);
                        if (mv & 2U) q4_hi1[r][a] |= (1ULL << jb);
                    }
#if W17_HAS_NEON
                } else if (Q == 9 && r_cols <= 64) {
                    int t0 = mv % 3;
                    int t1 = mv / 3;
                    uint64_t bit = 1ULL << j;
                    if (t0 == 1) q9_planes[r][a][0] |= bit;
                    else if (t0 == 2) q9_planes[r][a][1] |= bit;
                    if (t1 == 1) q9_planes[r][a][2] |= bit;
                    else if (t1 == 2) q9_planes[r][a][3] |= bit;
                } else if (Q == 16 && r_cols <= 32) {
                    uint32_t bit = 1U << j;
                    if (mv & 1U) q16_planes[r][a][0] |= bit;
                    if (mv & 2U) q16_planes[r][a][1] |= bit;
                    if (mv & 4U) q16_planes[r][a][2] |= bit;
                    if (mv & 8U) q16_planes[r][a][3] |= bit;
                } else if (Q == 64 && F.p == 2 && r_cols <= 32) {
                    uint32_t bit = 1U << j;
                    if (mv & 1U) q64_planes[r][a][0] |= bit;
                    if (mv & 2U) q64_planes[r][a][1] |= bit;
                    if (mv & 4U) q64_planes[r][a][2] |= bit;
                    if (mv & 8U) q64_planes[r][a][3] |= bit;
                    if (mv & 16U) q64_planes[r][a][4] |= bit;
                    if (mv & 32U) q64_planes[r][a][5] |= bit;
                }
#else
                }
#endif
            }
        }
    }

#if W17_HAS_METAL
    struct MetalBlockGuard {
        W17MetalBlockCtx* ctx = nullptr;
        ~MetalBlockGuard() {
            if (ctx != nullptr) w17_metal_destroy_block(ctx);
        }
    };
    MetalBlockGuard metal_guard;
    if (opts.use_gpu && !opts.force_cpu && !opts.force_scalar && r_cols >= 1 && k_rows <= kMaxN) {
        const bool q_ok =
            ((Q == 4 && F.p == 2 && r_cols <= 64) ||
             (Q == 9 && F.p == 3 && r_cols <= 64) ||
             (Q == 16 && F.p == 2 && r_cols <= 64) ||
             (Q == 25 && F.p == 5 && r_cols <= 32) ||
             (Q == 49 && F.p == 7 && r_cols <= 32) ||
             (Q == 64 && F.p == 2 && r_cols <= 32));
        if (q_ok) {
            std::vector<uint8_t> sr_flat(
                static_cast<size_t>(k_rows) * static_cast<size_t>(Q) * static_cast<size_t>(r_cols), 0
            );
            for (int r = 0; r < k_rows; ++r) {
                for (int a = 0; a < Q; ++a) {
                    uint8_t* dst = sr_flat.data() +
                        (static_cast<size_t>(r) * static_cast<size_t>(Q) + static_cast<size_t>(a)) *
                        static_cast<size_t>(r_cols);
                    std::memcpy(dst, sr[r][a].data(), static_cast<size_t>(r_cols));
                }
            }
            std::vector<uint8_t> add_flat(static_cast<size_t>(Q) * static_cast<size_t>(Q), 0);
            std::vector<uint8_t> neg_flat(static_cast<size_t>(Q), 0);
            for (int a = 0; a < Q; ++a) {
                neg_flat[a] = F.neg[a];
                for (int b = 0; b < Q; ++b) {
                    add_flat[static_cast<size_t>(a) * static_cast<size_t>(Q) + static_cast<size_t>(b)] = F.add[a][b];
                }
            }
            metal_guard.ctx = w17_metal_create_block(
                Q, F.p, k_rows, r_cols, sr_flat.data(), add_flat.data(), neg_flat.data()
            );
            if (metal_guard.ctx == nullptr) {
                record_metal_error();
                return;
            }
        }
    }

    auto gpu_can_offload = [&](int w_eff, uint32_t& tail_k_out, uint32_t& outer_total_out) -> bool {
        if (metal_guard.ctx == nullptr || w_eff > 12) return false;
        int tk = 0;
        if (Q == 4) {
            if (w_eff < 4) return false;
            tk = (w_eff >= 6) ? 4 : 3;
        } else if (Q == 9) {
            if (w_eff < 3 || w_eff > 10) return false;
            tk = 2;
        } else if (Q == 16) {
            if (w_eff < 3 || w_eff > 9) return false;
            tk = 2;
        } else if (Q == 25) {
            if (w_eff < 3 || w_eff > 8) return false;
            tk = 2;
        } else if (Q == 49 || Q == 64) {
            if (w_eff < 3 || w_eff > 7) return false;
            tk = 1;
        } else {
            return false;
        }
        int ok = w_eff - 1 - tk;
        if (ok < 0 || ok > 8) return false;
        uint64_t ot = pow_sat(static_cast<uint64_t>(Q - 1), ok);
        if (ot == 0 || ot > 0xFFFFFFFFULL) return false;
        tail_k_out = static_cast<uint32_t>(tk);
        outer_total_out = static_cast<uint32_t>(ot);
        return true;
    };

    struct GpuBatchQueue {
        struct Slot {
            int w_eff = 0;
            int need_other = 0;
            uint32_t tail_k = 0;
            uint64_t pending_ops = 0;
            std::vector<W17MetalTask> tasks;
        };
        std::array<Slot, 3> slots;
        W17MetalBlockCtx* ctx = nullptr;
        const RunOpts* opts_p = nullptr;
        std::atomic<int>* fail_status_p = nullptr;
        std::atomic<int>* fail_wt_p = nullptr;
        std::atomic<bool>* stop_flag_p = nullptr;
        std::atomic<uint64_t>* gpu_ops_p = nullptr;
        uint32_t chunk_outer = 2048u;

        bool hard_stopped() const {
            int cur_st = fail_status_p->load(std::memory_order_relaxed);
            return (cur_st == 1 || cur_st == 2 || cur_st == 3);
        }

        void flush_slot(int sidx, bool allow_during_op_limit = true) {
            Slot& sl = slots[sidx];
            if (sl.tasks.empty()) return;
            if (hard_stopped() || (!allow_during_op_limit && stop_flag_p->load(std::memory_order_relaxed))) {
                sl.tasks.clear();
                sl.pending_ops = 0;
                return;
            }
            if (deadline_expired(*opts_p)) {
                int expected = 0;
                fail_status_p->compare_exchange_strong(expected, 3, std::memory_order_relaxed);
                stop_flag_p->store(true, std::memory_order_relaxed);
                sl.tasks.clear();
                sl.pending_ops = 0;
                return;
            }
            uint64_t batch_ops = sl.pending_ops;
            uint32_t min_wt = 0xFFFFFFFFu;
            int rc = w17_metal_eval_batch(
                ctx,
                static_cast<uint32_t>(sl.w_eff),
                sl.tail_k,
                static_cast<uint32_t>(sl.need_other),
                sl.tasks.data(),
                static_cast<uint32_t>(sl.tasks.size()),
                &min_wt
            );
            sl.tasks.clear();
            sl.pending_ops = 0;
            if (rc != 0) {
                int expected = 0;
                if (!fail_status_p->compare_exchange_strong(expected, 2, std::memory_order_relaxed) && expected == 4) {
                    fail_status_p->store(2, std::memory_order_relaxed);
                }
                stop_flag_p->store(true, std::memory_order_relaxed);
                return;
            }
            if (gpu_ops_p != nullptr && batch_ops > 0) {
                gpu_ops_p->fetch_add(batch_ops, std::memory_order_relaxed);
            }
            uint32_t d_lim = static_cast<uint32_t>(sl.w_eff + sl.need_other);
            if (min_wt < d_lim) {
                int cand = static_cast<int>(min_wt);
                int prev = fail_wt_p->load(std::memory_order_relaxed);
                while ((prev == 0 || cand < prev) &&
                       !fail_wt_p->compare_exchange_weak(prev, cand, std::memory_order_relaxed)) {}
                fail_status_p->store(1, std::memory_order_relaxed);
                stop_flag_p->store(true, std::memory_order_relaxed);
                return;
            }
            if (deadline_expired(*opts_p)) {
                int expected = 0;
                fail_status_p->compare_exchange_strong(expected, 3, std::memory_order_relaxed);
                stop_flag_p->store(true, std::memory_order_relaxed);
            }
        }

        void flush_all(bool allow_during_op_limit = true) {
            for (int i = 0; i < 3; ++i) flush_slot(i, allow_during_op_limit);
        }

        void enqueue(int sidx, int w_eff, int need_other, uint32_t tail_k, uint32_t outer_total,
                     uint64_t ops_this_sub, const int* sub) {
            Slot& sl = slots[sidx];
            if (!sl.tasks.empty() && (sl.w_eff != w_eff || sl.need_other != need_other || sl.tail_k != tail_k)) {
                flush_slot(sidx, true);
                if (hard_stopped()) return;
            }
            sl.w_eff = w_eff;
            sl.need_other = need_other;
            sl.tail_k = tail_k;

            uint32_t s0 = 0u, s1 = 0u, s2 = 0u;
            for (int j = 0; j < w_eff; ++j) {
                uint32_t v = static_cast<uint32_t>(sub[j] & 0xFF) << ((j & 3) * 8);
                if (j < 4) s0 |= v;
                else if (j < 8) s1 |= v;
                else s2 |= v;
            }
            uint64_t target_ops = 4000000000ULL;
            if (opts_p->has_deadline) {
                auto rem = std::chrono::duration_cast<std::chrono::milliseconds>(
                    opts_p->deadline_tp - std::chrono::steady_clock::now()
                ).count();
                if (rem <= 0) {
                    int expected = 0;
                    fail_status_p->compare_exchange_strong(expected, 3, std::memory_order_relaxed);
                    stop_flag_p->store(true, std::memory_order_relaxed);
                    return;
                }
                if (rem < 2000) target_ops = 200000000ULL;
            }
            constexpr size_t kMaxTasksPerBatch = 32768u;
            uint64_t tail_ops = (outer_total > 0) ? (ops_this_sub / static_cast<uint64_t>(outer_total)) : 1ULL;
            for (uint32_t os = 0u; os < outer_total; os += chunk_outer) {
                uint32_t oc = std::min(chunk_outer, outer_total - os);
                sl.tasks.push_back(W17MetalTask{s0, s1, s2, os, oc});
                sl.pending_ops += static_cast<uint64_t>(oc) * tail_ops;
                if (sl.pending_ops >= target_ops || sl.tasks.size() >= kMaxTasksPerBatch) {
                    flush_slot(sidx, true);
                    if (hard_stopped()) return;
                }
            }
        }
    };
#endif

    // Core single-subset evaluator for any effective weight w_eff >= 1 (sub[0] fixed to coeff 1,
    // sub[1..w_eff-1] ranging over {1..Q-1}, checking parity weight < need_other = d_target - w_eff).
    // Atomically claims op allowance via take_ops BEFORE evaluating any batch or single coefficient.
    auto eval_one_sub = [&](
        int w_eff, int need_other, const int* sub, uint64_t& l_ops, uint8_t* cur_buf, auto& take_ops, auto& check_tick,
        int gpu_slot, void* gpu_q_raw
    ) -> void {
        if (!opts.handles(sub, w_eff)) return;
        auto record_low_wt = [&](int wt_other) {
            int cand = w_eff + wt_other;
            int prev = fail_wt.load(std::memory_order_relaxed);
            while ((prev == 0 || cand < prev) &&
                   !fail_wt.compare_exchange_weak(prev, cand, std::memory_order_relaxed)) {}
            fail_status.store(1, std::memory_order_relaxed);
            stop_flag.store(true, std::memory_order_relaxed);
        };

        if (w_eff == 1) {
            if (!take_ops(1ULL)) {
                if (!stop_flag.load(std::memory_order_relaxed)) record_op_limit();
                return;
            }
            int r0 = sub[0];
            int wt_o = 0;
            for (int j = 0; j < r_cols; ++j) wt_o += (sr[r0][1][j] != 0);
            if (wt_o < need_other) {
                record_low_wt(wt_o);
                return;
            }
            if (++l_ops >= kTickFlush) check_tick();
            return;
        }

        const uint64_t ops_this_sub = pow_sat(static_cast<uint64_t>(Q - 1), w_eff - 1);
        const bool reserved_whole = take_ops(ops_this_sub);

#if W17_HAS_METAL
        if (gpu_q_raw != nullptr) {
            auto* gq = static_cast<GpuBatchQueue*>(gpu_q_raw);
            if (gq->hard_stopped()) return;
            if (!reserved_whole) {
                gq->flush_all(true);
                if (stop_flag.load(std::memory_order_relaxed)) return;
            } else if (ops_this_sub != std::numeric_limits<uint64_t>::max()) {
                uint32_t gpu_tk = 0u, gpu_ot = 0u;
                if (gpu_can_offload(w_eff, gpu_tk, gpu_ot)) {
                    gq->enqueue(gpu_slot, w_eff, need_other, gpu_tk, gpu_ot, ops_this_sub, sub);
                    return;
                }
            }
        }
#else
        (void)gpu_slot;
        (void)gpu_q_raw;
        (void)gpu_ops_out;
#endif
        if (stop_flag.load(std::memory_order_relaxed)) return;

#if W17_HAS_NEON
                // --- Fast Path 1: Q == 4 (F_4 Hermitian) ARM64 NEON Bit-Sliced Gray-Code ---
                if (reserved_whole && !force_scalar && Q == 4 && w_eff >= 4) {
                    const int tail_k = (w_eff >= 6) ? 4 : 3;
                    const int tail_n = (tail_k == 4) ? 81 : 27;
                    const int n_blocks16 = (tail_k == 4) ? 5 : 2;
                    const int outer_k = w_eff - 1 - tail_k;
                    const int t_base = w_eff - tail_k;

                    uint32_t nz32_q4 = 0;
                    if (r_cols > 32 && r_cols <= 64 && need_other <= 12) {
                        for (int s = 0; s < w_eff; ++s) {
                            nz32_q4 |= static_cast<uint32_t>(q4_lo0[sub[s]][1] | q4_hi0[sub[s]][1]);
                        }
                    }
                    const bool use_prefix32_q4 =
                        (r_cols <= 32) ||
                        (r_cols <= 64 && need_other <= 12 && __builtin_popcount(nz32_q4) >= 30);

                    if (use_prefix32_q4) {
                        alignas(64) uint32_t t_lo[81]{};
                        alignas(64) uint32_t t_hi[81]{};
                        int idx = 0;
                        if (tail_k == 3) {
                            const int r1 = sub[t_base], r2 = sub[t_base + 1], r3 = sub[t_base + 2];
                            for (int a1 = 1; a1 <= 3; ++a1) {
                                uint32_t l1 = static_cast<uint32_t>(q4_lo0[r1][a1]);
                                uint32_t h1 = static_cast<uint32_t>(q4_hi0[r1][a1]);
                                for (int a2 = 1; a2 <= 3; ++a2) {
                                    uint32_t l12 = l1 ^ static_cast<uint32_t>(q4_lo0[r2][a2]);
                                    uint32_t h12 = h1 ^ static_cast<uint32_t>(q4_hi0[r2][a2]);
                                    for (int a3 = 1; a3 <= 3; ++a3) {
                                        t_lo[idx] = l12 ^ static_cast<uint32_t>(q4_lo0[r3][a3]);
                                        t_hi[idx] = h12 ^ static_cast<uint32_t>(q4_hi0[r3][a3]);
                                        ++idx;
                                    }
                                }
                            }
                            for (int p_i = 27; p_i < 32; ++p_i) {
                                t_lo[p_i] = t_lo[0];
                                t_hi[p_i] = t_hi[0];
                            }
                        } else {
                            const int r1 = sub[t_base], r2 = sub[t_base + 1], r3 = sub[t_base + 2], r4 = sub[t_base + 3];
                            for (int a1 = 1; a1 <= 3; ++a1) {
                                uint32_t l1 = static_cast<uint32_t>(q4_lo0[r1][a1]);
                                uint32_t h1 = static_cast<uint32_t>(q4_hi0[r1][a1]);
                                for (int a2 = 1; a2 <= 3; ++a2) {
                                    uint32_t l12 = l1 ^ static_cast<uint32_t>(q4_lo0[r2][a2]);
                                    uint32_t h12 = h1 ^ static_cast<uint32_t>(q4_hi0[r2][a2]);
                                    for (int a3 = 1; a3 <= 3; ++a3) {
                                        uint32_t l123 = l12 ^ static_cast<uint32_t>(q4_lo0[r3][a3]);
                                        uint32_t h123 = h12 ^ static_cast<uint32_t>(q4_hi0[r3][a3]);
                                        for (int a4 = 1; a4 <= 3; ++a4) {
                                            t_lo[idx] = l123 ^ static_cast<uint32_t>(q4_lo0[r4][a4]);
                                            t_hi[idx] = h123 ^ static_cast<uint32_t>(q4_hi0[r4][a4]);
                                            ++idx;
                                        }
                                    }
                                }
                            }
                        }

                        uint64_t clo = q4_lo0[sub[0]][1];
                        uint64_t chi = q4_hi0[sub[0]][1];
                        for (int oi = 0; oi < outer_k; ++oi) {
                            clo ^= q4_lo0[sub[oi + 1]][1];
                            chi ^= q4_hi0[sub[oi + 1]][1];
                        }
                        run_gray_code(
                            outer_k, 3, stop_flag,
                            [&]() {
                                const uint32_t clo32 = static_cast<uint32_t>(clo);
                                const uint32_t chi32 = static_cast<uint32_t>(chi);
                                uint32x4_t vclo = vdupq_n_u32(clo32);
                                uint32x4_t vchi = vdupq_n_u32(chi32);
                                uint8x16_t vmin = vdupq_n_u8(255);
                                for (int b = 0; b < n_blocks16; ++b) {
                                    const uint32_t* lp = t_lo + b * 16;
                                    const uint32_t* hp = t_hi + b * 16;
                                    uint32x4_t m0 = vorrq_u32(veorq_u32(vclo, vld1q_u32(lp + 0)), veorq_u32(vchi, vld1q_u32(hp + 0)));
                                    uint32x4_t m1 = vorrq_u32(veorq_u32(vclo, vld1q_u32(lp + 4)), veorq_u32(vchi, vld1q_u32(hp + 4)));
                                    uint32x4_t m2 = vorrq_u32(veorq_u32(vclo, vld1q_u32(lp + 8)), veorq_u32(vchi, vld1q_u32(hp + 8)));
                                    uint32x4_t m3 = vorrq_u32(veorq_u32(vclo, vld1q_u32(lp + 12)), veorq_u32(vchi, vld1q_u32(hp + 12)));
                                    vmin = vminq_u8(vmin, neon_popcnt16_u32(m0, m1, m2, m3));
                                }
                                int mn = static_cast<int>(vminvq_u8(vmin));
                                if (tail_k == 4) {
                                    int wt80 = __builtin_popcount((clo32 ^ t_lo[80]) | (chi32 ^ t_hi[80]));
                                    if (wt80 < mn) mn = wt80;
                                }
                                l_ops += static_cast<uint64_t>(tail_n);
                                if (__builtin_expect(mn < need_other, 0)) {
                                    if (r_cols <= 32) {
                                        record_low_wt(mn);
                                        return;
                                    }
                                    // Exact 64-bit verification of every tail entry whose 32-col prefix weight < need_other
                                    int mn_full = 255;
                                    for (int i = 0; i < tail_n; ++i) {
                                        if (__builtin_expect(__builtin_popcount((clo32 ^ t_lo[i]) | (chi32 ^ t_hi[i])) < need_other, 0)) {
                                            uint64_t fl = clo, fh = chi;
                                            int rem = i;
                                            for (int tj = tail_k - 1; tj >= 0; --tj) {
                                                int a = 1 + (rem % 3);
                                                rem /= 3;
                                                int rt = sub[t_base + tj];
                                                fl ^= q4_lo0[rt][a];
                                                fh ^= q4_hi0[rt][a];
                                            }
                                            int wt = __builtin_popcountll(fl | fh);
                                            if (wt < mn_full) mn_full = wt;
                                        }
                                    }
                                    if (__builtin_expect(mn_full < need_other, 0)) {
                                        record_low_wt(mn_full);
                                        return;
                                    }
                                }
                                if (__builtin_expect(l_ops >= kTickFlush, 0)) check_tick();
                            },
                            [&](int gi, int old_a, int new_a) {
                                int ri = sub[gi + 1];
                                clo ^= (q4_lo0[ri][old_a] ^ q4_lo0[ri][new_a]);
                                chi ^= (q4_hi0[ri][old_a] ^ q4_hi0[ri][new_a]);
                            }
                        );
                        return;
                    } else if (r_cols <= 64) {
                        alignas(64) uint64_t t_lo[81]{};
                        alignas(64) uint64_t t_hi[81]{};
                        int idx = 0;
                        if (tail_k == 3) {
                            const int r1 = sub[t_base], r2 = sub[t_base + 1], r3 = sub[t_base + 2];
                            for (int a1 = 1; a1 <= 3; ++a1) {
                                uint64_t l1 = q4_lo0[r1][a1], h1 = q4_hi0[r1][a1];
                                for (int a2 = 1; a2 <= 3; ++a2) {
                                    uint64_t l12 = l1 ^ q4_lo0[r2][a2], h12 = h1 ^ q4_hi0[r2][a2];
                                    for (int a3 = 1; a3 <= 3; ++a3) {
                                        t_lo[idx] = l12 ^ q4_lo0[r3][a3];
                                        t_hi[idx] = h12 ^ q4_hi0[r3][a3];
                                        ++idx;
                                    }
                                }
                            }
                            for (int p_i = 27; p_i < 32; ++p_i) {
                                t_lo[p_i] = t_lo[0];
                                t_hi[p_i] = t_hi[0];
                            }
                        } else {
                            const int r1 = sub[t_base], r2 = sub[t_base + 1], r3 = sub[t_base + 2], r4 = sub[t_base + 3];
                            for (int a1 = 1; a1 <= 3; ++a1) {
                                uint64_t l1 = q4_lo0[r1][a1], h1 = q4_hi0[r1][a1];
                                for (int a2 = 1; a2 <= 3; ++a2) {
                                    uint64_t l12 = l1 ^ q4_lo0[r2][a2], h12 = h1 ^ q4_hi0[r2][a2];
                                    for (int a3 = 1; a3 <= 3; ++a3) {
                                        uint64_t l123 = l12 ^ q4_lo0[r3][a3], h123 = h12 ^ q4_hi0[r3][a3];
                                        for (int a4 = 1; a4 <= 3; ++a4) {
                                            t_lo[idx] = l123 ^ q4_lo0[r4][a4];
                                            t_hi[idx] = h123 ^ q4_hi0[r4][a4];
                                            ++idx;
                                        }
                                    }
                                }
                            }
                        }

                        uint64_t clo = q4_lo0[sub[0]][1];
                        uint64_t chi = q4_hi0[sub[0]][1];
                        for (int oi = 0; oi < outer_k; ++oi) {
                            clo ^= q4_lo0[sub[oi + 1]][1];
                            chi ^= q4_hi0[sub[oi + 1]][1];
                        }
                        run_gray_code(
                            outer_k, 3, stop_flag,
                            [&]() {
                                uint64x2_t vclo = vdupq_n_u64(clo);
                                uint64x2_t vchi = vdupq_n_u64(chi);
                                uint8x16_t vmin = vdupq_n_u8(255);
                                for (int b = 0; b < n_blocks16; ++b) {
                                    const uint64_t* lp = t_lo + b * 16;
                                    const uint64_t* hp = t_hi + b * 16;
                                    uint64x2_t m0 = vorrq_u64(veorq_u64(vclo, vld1q_u64(lp + 0)), veorq_u64(vchi, vld1q_u64(hp + 0)));
                                    uint64x2_t m1 = vorrq_u64(veorq_u64(vclo, vld1q_u64(lp + 2)), veorq_u64(vchi, vld1q_u64(hp + 2)));
                                    uint64x2_t m2 = vorrq_u64(veorq_u64(vclo, vld1q_u64(lp + 4)), veorq_u64(vchi, vld1q_u64(hp + 4)));
                                    uint64x2_t m3 = vorrq_u64(veorq_u64(vclo, vld1q_u64(lp + 6)), veorq_u64(vchi, vld1q_u64(hp + 6)));
                                    uint64x2_t m4 = vorrq_u64(veorq_u64(vclo, vld1q_u64(lp + 8)), veorq_u64(vchi, vld1q_u64(hp + 8)));
                                    uint64x2_t m5 = vorrq_u64(veorq_u64(vclo, vld1q_u64(lp + 10)), veorq_u64(vchi, vld1q_u64(hp + 10)));
                                    uint64x2_t m6 = vorrq_u64(veorq_u64(vclo, vld1q_u64(lp + 12)), veorq_u64(vchi, vld1q_u64(hp + 12)));
                                    uint64x2_t m7 = vorrq_u64(veorq_u64(vclo, vld1q_u64(lp + 14)), veorq_u64(vchi, vld1q_u64(hp + 14)));
                                    vmin = vminq_u8(vmin, neon_popcnt16_u64(m0, m1, m2, m3, m4, m5, m6, m7));
                                }
                                int mn = static_cast<int>(vminvq_u8(vmin));
                                if (tail_k == 4) {
                                    int wt80 = __builtin_popcountll((clo ^ t_lo[80]) | (chi ^ t_hi[80]));
                                    if (wt80 < mn) mn = wt80;
                                }
                                l_ops += static_cast<uint64_t>(tail_n);
                                if (mn < need_other) {
                                    record_low_wt(mn);
                                    return;
                                }
                                if (l_ops >= kTickFlush) check_tick();
                            },
                            [&](int gi, int old_a, int new_a) {
                                int ri = sub[gi + 1];
                                clo ^= (q4_lo0[ri][old_a] ^ q4_lo0[ri][new_a]);
                                chi ^= (q4_hi0[ri][old_a] ^ q4_hi0[ri][new_a]);
                            }
                        );
                        return;
                    } else {
                        // 64 < r_cols <= 128: one uint64x2_t holds all 128 bits per plane
                        uint64x2_t t_lo[81];
                        uint64x2_t t_hi[81];
                        auto make128 = [](uint64_t w0, uint64_t w1) -> uint64x2_t {
                            uint64_t pair[2] = {w0, w1};
                            return vld1q_u64(pair);
                        };
                        int idx = 0;
                        if (tail_k == 3) {
                            const int r1 = sub[t_base], r2 = sub[t_base + 1], r3 = sub[t_base + 2];
                            for (int a1 = 1; a1 <= 3; ++a1) {
                                for (int a2 = 1; a2 <= 3; ++a2) {
                                    for (int a3 = 1; a3 <= 3; ++a3) {
                                        t_lo[idx] = make128(
                                            q4_lo0[r1][a1] ^ q4_lo0[r2][a2] ^ q4_lo0[r3][a3],
                                            q4_lo1[r1][a1] ^ q4_lo1[r2][a2] ^ q4_lo1[r3][a3]
                                        );
                                        t_hi[idx] = make128(
                                            q4_hi0[r1][a1] ^ q4_hi0[r2][a2] ^ q4_hi0[r3][a3],
                                            q4_hi1[r1][a1] ^ q4_hi1[r2][a2] ^ q4_hi1[r3][a3]
                                        );
                                        ++idx;
                                    }
                                }
                            }
                            for (int p_i = 27; p_i < 32; ++p_i) {
                                t_lo[p_i] = t_lo[0];
                                t_hi[p_i] = t_hi[0];
                            }
                        } else {
                            const int r1 = sub[t_base], r2 = sub[t_base + 1], r3 = sub[t_base + 2], r4 = sub[t_base + 3];
                            for (int a1 = 1; a1 <= 3; ++a1) {
                                for (int a2 = 1; a2 <= 3; ++a2) {
                                    for (int a3 = 1; a3 <= 3; ++a3) {
                                        for (int a4 = 1; a4 <= 3; ++a4) {
                                            t_lo[idx] = make128(
                                                q4_lo0[r1][a1] ^ q4_lo0[r2][a2] ^ q4_lo0[r3][a3] ^ q4_lo0[r4][a4],
                                                q4_lo1[r1][a1] ^ q4_lo1[r2][a2] ^ q4_lo1[r3][a3] ^ q4_lo1[r4][a4]
                                            );
                                            t_hi[idx] = make128(
                                                q4_hi0[r1][a1] ^ q4_hi0[r2][a2] ^ q4_hi0[r3][a3] ^ q4_hi0[r4][a4],
                                                q4_hi1[r1][a1] ^ q4_hi1[r2][a2] ^ q4_hi1[r3][a3] ^ q4_hi1[r4][a4]
                                            );
                                            ++idx;
                                        }
                                    }
                                }
                            }
                        }
                        uint64_t c_lo0 = q4_lo0[sub[0]][1], c_lo1 = q4_lo1[sub[0]][1];
                        uint64_t c_hi0 = q4_hi0[sub[0]][1], c_hi1 = q4_hi1[sub[0]][1];
                        for (int oi = 0; oi < outer_k; ++oi) {
                            int ri = sub[oi + 1];
                            c_lo0 ^= q4_lo0[ri][1]; c_lo1 ^= q4_lo1[ri][1];
                            c_hi0 ^= q4_hi0[ri][1]; c_hi1 ^= q4_hi1[ri][1];
                        }
                        run_gray_code(
                            outer_k, 3, stop_flag,
                            [&]() {
                                uint64x2_t vclo = make128(c_lo0, c_lo1);
                                uint64x2_t vchi = make128(c_hi0, c_hi1);
                                uint8x16_t vmin = vdupq_n_u8(255);
                                for (int b = 0; b < n_blocks16; ++b) {
                                    uint8x16_t cc[16];
                                    const int base_k = b * 16;
                                    for (int u = 0; u < 16; ++u) {
                                        uint64x2_t m = vorrq_u64(veorq_u64(vclo, t_lo[base_k + u]), veorq_u64(vchi, t_hi[base_k + u]));
                                        cc[u] = vcntq_u8(vreinterpretq_u8_u64(m));
                                    }
                                    uint8x16_t p0 = vpaddq_u8(cc[0], cc[1]), p1 = vpaddq_u8(cc[2], cc[3]);
                                    uint8x16_t p2 = vpaddq_u8(cc[4], cc[5]), p3 = vpaddq_u8(cc[6], cc[7]);
                                    uint8x16_t p4 = vpaddq_u8(cc[8], cc[9]), p5 = vpaddq_u8(cc[10], cc[11]);
                                    uint8x16_t p6 = vpaddq_u8(cc[12], cc[13]), p7 = vpaddq_u8(cc[14], cc[15]);
                                    uint8x16_t q0 = vpaddq_u8(p0, p1), q1 = vpaddq_u8(p2, p3);
                                    uint8x16_t q2 = vpaddq_u8(p4, p5), q3 = vpaddq_u8(p6, p7);
                                    uint8x16_t r0 = vpaddq_u8(q0, q1), r1 = vpaddq_u8(q2, q3);
                                    vmin = vminq_u8(vmin, vpaddq_u8(r0, r1));
                                }
                                int mn = static_cast<int>(vminvq_u8(vmin));
                                if (tail_k == 4) {
                                    uint64x2_t m80 = vorrq_u64(veorq_u64(vclo, t_lo[80]), veorq_u64(vchi, t_hi[80]));
                                    int wt80 = static_cast<int>(vaddvq_u8(vcntq_u8(vreinterpretq_u8_u64(m80))));
                                    if (wt80 < mn) mn = wt80;
                                }
                                l_ops += static_cast<uint64_t>(tail_n);
                                if (mn < need_other) {
                                    record_low_wt(mn);
                                    return;
                                }
                                if (l_ops >= kTickFlush) check_tick();
                            },
                            [&](int gi, int old_a, int new_a) {
                                int ri = sub[gi + 1];
                                c_lo0 ^= (q4_lo0[ri][old_a] ^ q4_lo0[ri][new_a]);
                                c_lo1 ^= (q4_lo1[ri][old_a] ^ q4_lo1[ri][new_a]);
                                c_hi0 ^= (q4_hi0[ri][old_a] ^ q4_hi0[ri][new_a]);
                                c_hi1 ^= (q4_hi1[ri][old_a] ^ q4_hi1[ri][new_a]);
                            }
                        );
                        return;
                    }
                }

                // --- Fast Path 2: Q == 9 (F_9) ARM64 NEON 4-Plane Bit-Sliced Gray-Code (r_cols <= 64) ---
                if (reserved_whole && !force_scalar && Q == 9 && r_cols <= 64 && w_eff >= 3) {
                    const int outer_k = w_eff - 3;
                    const int rA = sub[w_eff - 2];
                    const int rB = sub[w_eff - 1];
                    uint16_t nz16_q9 = 0;
                    if (r_cols > 16 && need_other <= 9) {
                        for (int s = 0; s < w_eff; ++s) {
                            const auto& p1 = q9_planes[sub[s]][1];
                            nz16_q9 |= static_cast<uint16_t>(p1[0] | p1[1] | p1[2] | p1[3]);
                        }
                    }
                    const bool use_prefix16_q9 =
                        (r_cols <= 16) ||
                        (need_other <= 9 && __builtin_popcount(static_cast<unsigned>(nz16_q9)) >= 15);
                    uint32_t nz32_q9 = 0;
                    if (!use_prefix16_q9 && r_cols > 32 && need_other <= 20) {
                        for (int s = 0; s < w_eff; ++s) {
                            const auto& p1 = q9_planes[sub[s]][1];
                            nz32_q9 |= static_cast<uint32_t>(p1[0] | p1[1] | p1[2] | p1[3]);
                        }
                    }
                    const bool use_prefix32_q9 =
                        !use_prefix16_q9 &&
                        ((r_cols <= 32) ||
                         (need_other <= 20 && __builtin_popcount(nz32_q9) >= 30));
                    if (use_prefix16_q9) {
                        const bool use_t3 = (w_eff >= 5);
                        const int ok9 = use_t3 ? (w_eff - 4) : outer_k;
                        const int t_cnt = use_t3 ? 512 : 64;
                        alignas(64) uint16_t t0[512], t1[512], t2[512], t3[512];
                        alignas(64) uint64_t t0_f[512], t1_f[512], t2_f[512], t3_f[512];
                        int idx = 0;
                        auto store_q9 = [&](uint64_t s0, uint64_t s1, uint64_t s2, uint64_t s3) {
                            // Negate F_9 trit pairs: swap (s0,s1) and (s2,s3)
                            t0[idx] = static_cast<uint16_t>(s1);
                            t1[idx] = static_cast<uint16_t>(s0);
                            t2[idx] = static_cast<uint16_t>(s3);
                            t3[idx] = static_cast<uint16_t>(s2);
                            if (r_cols > 16) {
                                t0_f[idx] = s1; t1_f[idx] = s0; t2_f[idx] = s3; t3_f[idx] = s2;
                            }
                            ++idx;
                        };
                        if (use_t3) {
                            const int r0t = sub[w_eff - 3], r1t = sub[w_eff - 2], r2t = sub[w_eff - 1];
                            for (int a = 1; a <= 8; ++a) {
                                const auto& pa = q9_planes[r0t][a];
                                for (int b = 1; b <= 8; ++b) {
                                    const auto& pb = q9_planes[r1t][b];
                                    uint64_t ab0 = pa[0], ab1 = pa[1], ab2 = pa[2], ab3 = pa[3];
                                    add_f9_planes_u64(ab0, ab1, ab2, ab3, pb[0], pb[1], pb[2], pb[3]);
                                    for (int c = 1; c <= 8; ++c) {
                                        const auto& pc = q9_planes[r2t][c];
                                        uint64_t s0 = ab0, s1 = ab1, s2 = ab2, s3 = ab3;
                                        add_f9_planes_u64(s0, s1, s2, s3, pc[0], pc[1], pc[2], pc[3]);
                                        store_q9(s0, s1, s2, s3);
                                    }
                                }
                            }
                        } else {
                            for (int a = 1; a <= 8; ++a) {
                                const auto& pa = q9_planes[rA][a];
                                for (int b = 1; b <= 8; ++b) {
                                    const auto& pb = q9_planes[rB][b];
                                    uint64_t s0 = pa[0], s1 = pa[1], s2 = pa[2], s3 = pa[3];
                                    add_f9_planes_u64(s0, s1, s2, s3, pb[0], pb[1], pb[2], pb[3]);
                                    store_q9(s0, s1, s2, s3);
                                }
                            }
                        }
                        uint64_t u0 = q9_planes[sub[0]][1][0], u1 = q9_planes[sub[0]][1][1];
                        uint64_t u2 = q9_planes[sub[0]][1][2], u3 = q9_planes[sub[0]][1][3];
                        for (int oi = 0; oi < ok9; ++oi) {
                            const auto& po = q9_planes[sub[oi + 1]][1];
                            add_f9_planes_u64(u0, u1, u2, u3, po[0], po[1], po[2], po[3]);
                        }
                        run_gray_code(
                            ok9, 8, stop_flag,
                            [&]() {
                                const uint16_t u0l = static_cast<uint16_t>(u0), u1l = static_cast<uint16_t>(u1);
                                const uint16_t u2l = static_cast<uint16_t>(u2), u3l = static_cast<uint16_t>(u3);
                                uint16x8_t vu0 = vdupq_n_u16(u0l), vu1 = vdupq_n_u16(u1l);
                                uint16x8_t vu2 = vdupq_n_u16(u2l), vu3 = vdupq_n_u16(u3l);
                                uint8x16_t vmin = vdupq_n_u8(255);
                                for (int blk = 0; blk < t_cnt; blk += 16) {
                                    uint16x8_t m0 = vorrq_u16(
                                        vorrq_u16(veorq_u16(vu0, vld1q_u16(t0 + blk)), veorq_u16(vu1, vld1q_u16(t1 + blk))),
                                        vorrq_u16(veorq_u16(vu2, vld1q_u16(t2 + blk)), veorq_u16(vu3, vld1q_u16(t3 + blk)))
                                    );
                                    uint16x8_t m1 = vorrq_u16(
                                        vorrq_u16(veorq_u16(vu0, vld1q_u16(t0 + blk + 8)), veorq_u16(vu1, vld1q_u16(t1 + blk + 8))),
                                        vorrq_u16(veorq_u16(vu2, vld1q_u16(t2 + blk + 8)), veorq_u16(vu3, vld1q_u16(t3 + blk + 8)))
                                    );
                                    vmin = vminq_u8(vmin, neon_popcnt16_u16(m0, m1));
                                }
                                int mn = static_cast<int>(vminvq_u8(vmin));
                                l_ops += static_cast<uint64_t>(t_cnt);
                                if (__builtin_expect(mn < need_other, 0)) {
                                    if (r_cols <= 16) {
                                        record_low_wt(mn);
                                        return;
                                    }
                                    int mn_full = 255;
                                    for (int i = 0; i < t_cnt; ++i) {
                                        uint16_t m16 = static_cast<uint16_t>(
                                            (u0l ^ t0[i]) | (u1l ^ t1[i]) | (u2l ^ t2[i]) | (u3l ^ t3[i])
                                        );
                                        if (__builtin_expect(__builtin_popcount(static_cast<unsigned>(m16)) < need_other, 0)) {
                                            int wt = __builtin_popcountll(
                                                (u0 ^ t0_f[i]) | (u1 ^ t1_f[i]) | (u2 ^ t2_f[i]) | (u3 ^ t3_f[i])
                                            );
                                            if (wt < mn_full) mn_full = wt;
                                        }
                                    }
                                    if (__builtin_expect(mn_full < need_other, 0)) {
                                        record_low_wt(mn_full);
                                        return;
                                    }
                                }
                                if (__builtin_expect(l_ops >= kTickFlush, 0)) check_tick();
                            },
                            [&](int gi, int old_a, int new_a) {
                                uint8_t da = F.sub[new_a][old_a];
                                const auto& pd = q9_planes[sub[gi + 1]][da];
                                add_f9_planes_u64(u0, u1, u2, u3, pd[0], pd[1], pd[2], pd[3]);
                            }
                        );
                        return;
                    } else if (use_prefix32_q9) {
                        const bool use_t3 = (w_eff >= 6);
                        const int ok9 = use_t3 ? (w_eff - 4) : outer_k;
                        const int t_cnt = use_t3 ? 512 : 64;
                        alignas(64) uint32_t t0[512], t1[512], t2[512], t3[512];
                        alignas(64) uint64_t t0_f[512], t1_f[512], t2_f[512], t3_f[512];
                        int idx = 0;
                        auto store_q9_32 = [&](uint64_t s0, uint64_t s1, uint64_t s2, uint64_t s3) {
                            t0[idx] = static_cast<uint32_t>(s1);
                            t1[idx] = static_cast<uint32_t>(s0);
                            t2[idx] = static_cast<uint32_t>(s3);
                            t3[idx] = static_cast<uint32_t>(s2);
                            if (r_cols > 32) {
                                t0_f[idx] = s1; t1_f[idx] = s0; t2_f[idx] = s3; t3_f[idx] = s2;
                            }
                            ++idx;
                        };
                        if (use_t3) {
                            const int r0t = sub[w_eff - 3], r1t = sub[w_eff - 2], r2t = sub[w_eff - 1];
                            for (int a = 1; a <= 8; ++a) {
                                const auto& pa = q9_planes[r0t][a];
                                for (int b = 1; b <= 8; ++b) {
                                    const auto& pb = q9_planes[r1t][b];
                                    uint64_t ab0 = pa[0], ab1 = pa[1], ab2 = pa[2], ab3 = pa[3];
                                    add_f9_planes_u64(ab0, ab1, ab2, ab3, pb[0], pb[1], pb[2], pb[3]);
                                    for (int c = 1; c <= 8; ++c) {
                                        const auto& pc = q9_planes[r2t][c];
                                        uint64_t s0 = ab0, s1 = ab1, s2 = ab2, s3 = ab3;
                                        add_f9_planes_u64(s0, s1, s2, s3, pc[0], pc[1], pc[2], pc[3]);
                                        store_q9_32(s0, s1, s2, s3);
                                    }
                                }
                            }
                        } else {
                            for (int a = 1; a <= 8; ++a) {
                                const auto& pa = q9_planes[rA][a];
                                for (int b = 1; b <= 8; ++b) {
                                    const auto& pb = q9_planes[rB][b];
                                    uint64_t s0 = pa[0], s1 = pa[1], s2 = pa[2], s3 = pa[3];
                                    add_f9_planes_u64(s0, s1, s2, s3, pb[0], pb[1], pb[2], pb[3]);
                                    store_q9_32(s0, s1, s2, s3);
                                }
                            }
                        }
                        uint64_t u0 = q9_planes[sub[0]][1][0], u1 = q9_planes[sub[0]][1][1];
                        uint64_t u2 = q9_planes[sub[0]][1][2], u3 = q9_planes[sub[0]][1][3];
                        for (int oi = 0; oi < ok9; ++oi) {
                            const auto& po = q9_planes[sub[oi + 1]][1];
                            add_f9_planes_u64(u0, u1, u2, u3, po[0], po[1], po[2], po[3]);
                        }
                        run_gray_code(
                            ok9, 8, stop_flag,
                            [&]() {
                                const uint32_t u0l = static_cast<uint32_t>(u0), u1l = static_cast<uint32_t>(u1);
                                const uint32_t u2l = static_cast<uint32_t>(u2), u3l = static_cast<uint32_t>(u3);
                                uint32x4_t vu0 = vdupq_n_u32(u0l), vu1 = vdupq_n_u32(u1l);
                                uint32x4_t vu2 = vdupq_n_u32(u2l), vu3 = vdupq_n_u32(u3l);
                                uint8x16_t vmin = vdupq_n_u8(255);
                                for (int blk = 0; blk < t_cnt; blk += 16) {
                                    auto mk = [&](int off) -> uint32x4_t {
                                        return vorrq_u32(
                                            vorrq_u32(veorq_u32(vu0, vld1q_u32(t0 + off)), veorq_u32(vu1, vld1q_u32(t1 + off))),
                                            vorrq_u32(veorq_u32(vu2, vld1q_u32(t2 + off)), veorq_u32(vu3, vld1q_u32(t3 + off)))
                                        );
                                    };
                                    vmin = vminq_u8(vmin, neon_popcnt16_u32(mk(blk), mk(blk + 4), mk(blk + 8), mk(blk + 12)));
                                }
                                int mn = static_cast<int>(vminvq_u8(vmin));
                                l_ops += static_cast<uint64_t>(t_cnt);
                                if (__builtin_expect(mn < need_other, 0)) {
                                    if (r_cols <= 32) {
                                        record_low_wt(mn);
                                        return;
                                    }
                                    int mn_full = 255;
                                    for (int i = 0; i < t_cnt; ++i) {
                                        uint32_t m32 = (u0l ^ t0[i]) | (u1l ^ t1[i]) | (u2l ^ t2[i]) | (u3l ^ t3[i]);
                                        if (__builtin_expect(__builtin_popcount(m32) < need_other, 0)) {
                                            int wt = __builtin_popcountll(
                                                (u0 ^ t0_f[i]) | (u1 ^ t1_f[i]) | (u2 ^ t2_f[i]) | (u3 ^ t3_f[i])
                                            );
                                            if (wt < mn_full) mn_full = wt;
                                        }
                                    }
                                    if (__builtin_expect(mn_full < need_other, 0)) {
                                        record_low_wt(mn_full);
                                        return;
                                    }
                                }
                                if (__builtin_expect(l_ops >= kTickFlush, 0)) check_tick();
                            },
                            [&](int gi, int old_a, int new_a) {
                                uint8_t da = F.sub[new_a][old_a];
                                const auto& pd = q9_planes[sub[gi + 1]][da];
                                add_f9_planes_u64(u0, u1, u2, u3, pd[0], pd[1], pd[2], pd[3]);
                            }
                        );
                        return;
                    } else {
                        alignas(64) uint64_t t0[64], t1[64], t2[64], t3[64];
                        int idx = 0;
                        for (int a = 1; a <= 8; ++a) {
                            const auto& pa = q9_planes[rA][a];
                            for (int b = 1; b <= 8; ++b) {
                                const auto& pb = q9_planes[rB][b];
                                uint64_t s0 = pa[0], s1 = pa[1], s2 = pa[2], s3 = pa[3];
                                add_f9_planes_u64(s0, s1, s2, s3, pb[0], pb[1], pb[2], pb[3]);
                                t0[idx] = s1; t1[idx] = s0; t2[idx] = s3; t3[idx] = s2;
                                ++idx;
                            }
                        }
                        uint64_t u0 = q9_planes[sub[0]][1][0], u1 = q9_planes[sub[0]][1][1];
                        uint64_t u2 = q9_planes[sub[0]][1][2], u3 = q9_planes[sub[0]][1][3];
                        for (int oi = 0; oi < outer_k; ++oi) {
                            const auto& po = q9_planes[sub[oi + 1]][1];
                            add_f9_planes_u64(u0, u1, u2, u3, po[0], po[1], po[2], po[3]);
                        }
                        run_gray_code(
                            outer_k, 8, stop_flag,
                            [&]() {
                                uint64x2_t vu0 = vdupq_n_u64(u0), vu1 = vdupq_n_u64(u1);
                                uint64x2_t vu2 = vdupq_n_u64(u2), vu3 = vdupq_n_u64(u3);
                                uint8x16_t vmin = vdupq_n_u8(255);
                                for (int blk = 0; blk < 64; blk += 16) {
                                    auto mk = [&](int off) -> uint64x2_t {
                                        return vorrq_u64(
                                            vorrq_u64(veorq_u64(vu0, vld1q_u64(t0 + off)), veorq_u64(vu1, vld1q_u64(t1 + off))),
                                            vorrq_u64(veorq_u64(vu2, vld1q_u64(t2 + off)), veorq_u64(vu3, vld1q_u64(t3 + off)))
                                        );
                                    };
                                    vmin = vminq_u8(
                                        vmin,
                                        neon_popcnt16_u64(
                                            mk(blk), mk(blk + 2), mk(blk + 4), mk(blk + 6),
                                            mk(blk + 8), mk(blk + 10), mk(blk + 12), mk(blk + 14)
                                        )
                                    );
                                }
                                int mn = static_cast<int>(vminvq_u8(vmin));
                                l_ops += 64ULL;
                                if (mn < need_other) {
                                    record_low_wt(mn);
                                    return;
                                }
                                if (l_ops >= kTickFlush) check_tick();
                            },
                            [&](int gi, int old_a, int new_a) {
                                uint8_t da = F.sub[new_a][old_a];
                                const auto& pd = q9_planes[sub[gi + 1]][da];
                                add_f9_planes_u64(u0, u1, u2, u3, pd[0], pd[1], pd[2], pd[3]);
                            }
                        );
                        return;
                    }
                }

                // --- Fast Path 3: Q == 16 (F_16) ARM64 NEON 4-Plane Bit-Sliced Gray-Code (r_cols <= 32) ---
                if (reserved_whole && !force_scalar && Q == 16 && r_cols <= 32 && w_eff >= 3) {
                    const int outer_k = w_eff - 3;
                    const int rA = sub[w_eff - 2];
                    const int rB = sub[w_eff - 1];
                    uint16_t nz16_q16 = 0;
                    if (r_cols > 16 && need_other <= 11) {
                        for (int s = 0; s < w_eff; ++s) {
                            const auto& p1 = q16_planes[sub[s]][1];
                            nz16_q16 |= static_cast<uint16_t>(p1[0] | p1[1] | p1[2] | p1[3]);
                        }
                    }
                    const bool use_prefix16_q16 =
                        (r_cols <= 16) ||
                        (need_other <= 11 && __builtin_popcount(static_cast<unsigned>(nz16_q16)) >= 15);
                    if (use_prefix16_q16) {
                        alignas(64) uint16_t t0[225], t1[225], t2[225], t3[225];
                        alignas(64) uint32_t t0_f[225], t1_f[225], t2_f[225], t3_f[225];
                        int idx = 0;
                        for (int a = 1; a <= 15; ++a) {
                            const auto& pa = q16_planes[rA][a];
                            for (int b = 1; b <= 15; ++b) {
                                const auto& pb = q16_planes[rB][b];
                                uint32_t v0 = pa[0] ^ pb[0], v1 = pa[1] ^ pb[1];
                                uint32_t v2 = pa[2] ^ pb[2], v3 = pa[3] ^ pb[3];
                                t0[idx] = static_cast<uint16_t>(v0);
                                t1[idx] = static_cast<uint16_t>(v1);
                                t2[idx] = static_cast<uint16_t>(v2);
                                t3[idx] = static_cast<uint16_t>(v3);
                                if (r_cols > 16) {
                                    t0_f[idx] = v0; t1_f[idx] = v1; t2_f[idx] = v2; t3_f[idx] = v3;
                                }
                                ++idx;
                            }
                        }
                        uint32_t u0 = q16_planes[sub[0]][1][0], u1 = q16_planes[sub[0]][1][1];
                        uint32_t u2 = q16_planes[sub[0]][1][2], u3 = q16_planes[sub[0]][1][3];
                        for (int oi = 0; oi < outer_k; ++oi) {
                            const auto& po = q16_planes[sub[oi + 1]][1];
                            u0 ^= po[0]; u1 ^= po[1]; u2 ^= po[2]; u3 ^= po[3];
                        }
                        run_gray_code(
                            outer_k, 15, stop_flag,
                            [&]() {
                                const uint16_t u0l = static_cast<uint16_t>(u0), u1l = static_cast<uint16_t>(u1);
                                const uint16_t u2l = static_cast<uint16_t>(u2), u3l = static_cast<uint16_t>(u3);
                                uint16x8_t vu0 = vdupq_n_u16(u0l), vu1 = vdupq_n_u16(u1l);
                                uint16x8_t vu2 = vdupq_n_u16(u2l), vu3 = vdupq_n_u16(u3l);
                                uint8x16_t vmin = vdupq_n_u8(255);
                                for (int blk = 0; blk < 224; blk += 16) {
                                    uint16x8_t m0 = vorrq_u16(
                                        vorrq_u16(veorq_u16(vu0, vld1q_u16(t0 + blk)), veorq_u16(vu1, vld1q_u16(t1 + blk))),
                                        vorrq_u16(veorq_u16(vu2, vld1q_u16(t2 + blk)), veorq_u16(vu3, vld1q_u16(t3 + blk)))
                                    );
                                    uint16x8_t m1 = vorrq_u16(
                                        vorrq_u16(veorq_u16(vu0, vld1q_u16(t0 + blk + 8)), veorq_u16(vu1, vld1q_u16(t1 + blk + 8))),
                                        vorrq_u16(veorq_u16(vu2, vld1q_u16(t2 + blk + 8)), veorq_u16(vu3, vld1q_u16(t3 + blk + 8)))
                                    );
                                    vmin = vminq_u8(vmin, neon_popcnt16_u16(m0, m1));
                                }
                                int mn = static_cast<int>(vminvq_u8(vmin));
                                int wt224 = __builtin_popcount(static_cast<unsigned>(
                                    static_cast<uint16_t>((u0l ^ t0[224]) | (u1l ^ t1[224]) | (u2l ^ t2[224]) | (u3l ^ t3[224]))
                                ));
                                if (wt224 < mn) mn = wt224;
                                l_ops += 225ULL;
                                if (__builtin_expect(mn < need_other, 0)) {
                                    if (r_cols <= 16) {
                                        record_low_wt(mn);
                                        return;
                                    }
                                    int mn_full = 255;
                                    for (int i = 0; i < 225; ++i) {
                                        uint16_t m16 = static_cast<uint16_t>(
                                            (u0l ^ t0[i]) | (u1l ^ t1[i]) | (u2l ^ t2[i]) | (u3l ^ t3[i])
                                        );
                                        if (__builtin_expect(__builtin_popcount(static_cast<unsigned>(m16)) < need_other, 0)) {
                                            int wt = __builtin_popcount(
                                                (u0 ^ t0_f[i]) | (u1 ^ t1_f[i]) | (u2 ^ t2_f[i]) | (u3 ^ t3_f[i])
                                            );
                                            if (wt < mn_full) mn_full = wt;
                                        }
                                    }
                                    if (__builtin_expect(mn_full < need_other, 0)) {
                                        record_low_wt(mn_full);
                                        return;
                                    }
                                }
                                if (__builtin_expect(l_ops >= kTickFlush, 0)) check_tick();
                            },
                            [&](int gi, int old_a, int new_a) {
                                int da = old_a ^ new_a;
                                const auto& pd = q16_planes[sub[gi + 1]][da];
                                u0 ^= pd[0]; u1 ^= pd[1]; u2 ^= pd[2]; u3 ^= pd[3];
                            }
                        );
                        return;
                    } else {
                        alignas(64) uint32_t t0[225], t1[225], t2[225], t3[225];
                        int idx = 0;
                        for (int a = 1; a <= 15; ++a) {
                            const auto& pa = q16_planes[rA][a];
                            for (int b = 1; b <= 15; ++b) {
                                const auto& pb = q16_planes[rB][b];
                                t0[idx] = pa[0] ^ pb[0]; t1[idx] = pa[1] ^ pb[1];
                                t2[idx] = pa[2] ^ pb[2]; t3[idx] = pa[3] ^ pb[3];
                                ++idx;
                            }
                        }
                        uint32_t u0 = q16_planes[sub[0]][1][0], u1 = q16_planes[sub[0]][1][1];
                        uint32_t u2 = q16_planes[sub[0]][1][2], u3 = q16_planes[sub[0]][1][3];
                        for (int oi = 0; oi < outer_k; ++oi) {
                            const auto& po = q16_planes[sub[oi + 1]][1];
                            u0 ^= po[0]; u1 ^= po[1]; u2 ^= po[2]; u3 ^= po[3];
                        }
                        run_gray_code(
                            outer_k, 15, stop_flag,
                            [&]() {
                                uint32x4_t vu0 = vdupq_n_u32(u0), vu1 = vdupq_n_u32(u1);
                                uint32x4_t vu2 = vdupq_n_u32(u2), vu3 = vdupq_n_u32(u3);
                                uint8x16_t vmin = vdupq_n_u8(255);
                                for (int blk = 0; blk < 224; blk += 16) {
                                    auto mk = [&](int off) -> uint32x4_t {
                                        return vorrq_u32(
                                            vorrq_u32(veorq_u32(vu0, vld1q_u32(t0 + off)), veorq_u32(vu1, vld1q_u32(t1 + off))),
                                            vorrq_u32(veorq_u32(vu2, vld1q_u32(t2 + off)), veorq_u32(vu3, vld1q_u32(t3 + off)))
                                        );
                                    };
                                    vmin = vminq_u8(vmin, neon_popcnt16_u32(mk(blk), mk(blk + 4), mk(blk + 8), mk(blk + 12)));
                                }
                                int mn = static_cast<int>(vminvq_u8(vmin));
                                int wt224 = __builtin_popcount(
                                    (u0 ^ t0[224]) | (u1 ^ t1[224]) | (u2 ^ t2[224]) | (u3 ^ t3[224])
                                );
                                if (wt224 < mn) mn = wt224;
                                l_ops += 225ULL;
                                if (mn < need_other) {
                                    record_low_wt(mn);
                                    return;
                                }
                                if (l_ops >= kTickFlush) check_tick();
                            },
                            [&](int gi, int old_a, int new_a) {
                                int da = old_a ^ new_a;
                                const auto& pd = q16_planes[sub[gi + 1]][da];
                                u0 ^= pd[0]; u1 ^= pd[1]; u2 ^= pd[2]; u3 ^= pd[3];
                            }
                        );
                        return;
                    }
                }

                // --- Fast Path 4: Q == 25 (F_25) ARM64 NEON 5-Plane Bit-Sliced Gray-Code (r_cols <= 32, w >= 5) ---
                if (reserved_whole && !force_scalar && Q == 25 && r_cols <= 32 && w_eff >= 5) {
                    const int outer_k = w_eff - 3;
                    const int rA = sub[w_eff - 2];
                    const int rB = sub[w_eff - 1];
                    int nz16_q25 = 0;
                    if (r_cols > 16 && need_other <= 11) {
                        for (int j = 0; j < 16; ++j) {
                            bool any = false;
                            for (int s = 0; s < w_eff; ++s) {
                                if (sr[sub[s]][1][j] != 0) { any = true; break; }
                            }
                            nz16_q25 += any ? 1 : 0;
                        }
                    }
                    const bool use_prefix16_q25 = (r_cols <= 16) || (need_other <= 11 && nz16_q25 >= 15);
                    if (use_prefix16_q25) {
                        const int p_cols = std::min(r_cols, 16);
                        alignas(64) uint16_t t0[576], t1[576], t2[576], t3[576], t4[576];
                        int idx = 0;
                        for (int a = 1; a <= 24; ++a) {
                            const uint8_t* va = sr[rA][a].data();
                            for (int b = 1; b <= 24; ++b) {
                                const uint8_t* vb = sr[rB][b].data();
                                uint16_t b0 = 0, b1 = 0, b2 = 0, b3 = 0, b4 = 0;
                                for (int j = 0; j < p_cols; ++j) {
                                    uint8_t nv = F.neg[add32[va[j]][vb[j]]];
                                    uint16_t bit = static_cast<uint16_t>(1U << j);
                                    if (nv & 1U) b0 |= bit;
                                    if (nv & 2U) b1 |= bit;
                                    if (nv & 4U) b2 |= bit;
                                    if (nv & 8U) b3 |= bit;
                                    if (nv & 16U) b4 |= bit;
                                }
                                t0[idx] = b0; t1[idx] = b1; t2[idx] = b2; t3[idx] = b3; t4[idx] = b4;
                                ++idx;
                            }
                        }
                        std::memcpy(cur_buf, sr[sub[0]][1].data(), static_cast<size_t>(r_cols));
                        for (int oi = 0; oi < outer_k; ++oi) {
                            const uint8_t* vo = sr[sub[oi + 1]][1].data();
                            for (int j = 0; j < r_cols; ++j) cur_buf[j] = add32[cur_buf[j]][vo[j]];
                        }
                        run_gray_code(
                            outer_k, 24, stop_flag,
                            [&]() {
                                uint16_t u0 = 0, u1 = 0, u2 = 0, u3 = 0, u4 = 0;
                                for (int j = 0; j < p_cols; ++j) {
                                    uint8_t v = cur_buf[j];
                                    uint16_t bit = static_cast<uint16_t>(1U << j);
                                    if (v & 1U) u0 |= bit;
                                    if (v & 2U) u1 |= bit;
                                    if (v & 4U) u2 |= bit;
                                    if (v & 8U) u3 |= bit;
                                    if (v & 16U) u4 |= bit;
                                }
                                uint16x8_t vu0 = vdupq_n_u16(u0), vu1 = vdupq_n_u16(u1), vu2 = vdupq_n_u16(u2);
                                uint16x8_t vu3 = vdupq_n_u16(u3), vu4 = vdupq_n_u16(u4);
                                uint8x16_t vmin = vdupq_n_u8(255);
                                for (int blk = 0; blk < 576; blk += 16) {
                                    auto mk = [&](int off) -> uint16x8_t {
                                        uint16x8_t m = vorrq_u16(
                                            vorrq_u16(veorq_u16(vu0, vld1q_u16(t0 + off)), veorq_u16(vu1, vld1q_u16(t1 + off))),
                                            vorrq_u16(veorq_u16(vu2, vld1q_u16(t2 + off)), veorq_u16(vu3, vld1q_u16(t3 + off)))
                                        );
                                        return vorrq_u16(m, veorq_u16(vu4, vld1q_u16(t4 + off)));
                                    };
                                    vmin = vminq_u8(vmin, neon_popcnt16_u16(mk(blk), mk(blk + 8)));
                                }
                                int mn = static_cast<int>(vminvq_u8(vmin));
                                l_ops += 576ULL;
                                if (__builtin_expect(mn < need_other, 0)) {
                                    if (r_cols <= 16) {
                                        record_low_wt(mn);
                                        return;
                                    }
                                    int mn_full = 255;
                                    for (int i = 0; i < 576; ++i) {
                                        uint16_t m16 = static_cast<uint16_t>(
                                            (u0 ^ t0[i]) | (u1 ^ t1[i]) | (u2 ^ t2[i]) | (u3 ^ t3[i]) | (u4 ^ t4[i])
                                        );
                                        if (__builtin_expect(__builtin_popcount(static_cast<unsigned>(m16)) < need_other, 0)) {
                                            const uint8_t* va = sr[rA][1 + (i / 24)].data();
                                            const uint8_t* vb = sr[rB][1 + (i % 24)].data();
                                            int wt = 0;
                                            for (int j = 0; j < r_cols; ++j) {
                                                wt += (add32[cur_buf[j]][add32[va[j]][vb[j]]] != 0);
                                            }
                                            if (wt < mn_full) mn_full = wt;
                                        }
                                    }
                                    if (__builtin_expect(mn_full < need_other, 0)) {
                                        record_low_wt(mn_full);
                                        return;
                                    }
                                }
                                if (__builtin_expect(l_ops >= kTickFlush, 0)) check_tick();
                            },
                            [&](int gi, int old_a, int new_a) {
                                uint8_t da = F.sub[new_a][old_a];
                                const uint8_t* vd = sr[sub[gi + 1]][da].data();
                                for (int j = 0; j < r_cols; ++j) cur_buf[j] = add32[cur_buf[j]][vd[j]];
                            }
                        );
                        return;
                    } else {
                        alignas(64) uint32_t t0[576], t1[576], t2[576], t3[576], t4[576];
                        int idx = 0;
                        for (int a = 1; a <= 24; ++a) {
                            const uint8_t* va = sr[rA][a].data();
                            for (int b = 1; b <= 24; ++b) {
                                const uint8_t* vb = sr[rB][b].data();
                                uint32_t b0 = 0, b1 = 0, b2 = 0, b3 = 0, b4 = 0;
                                for (int j = 0; j < r_cols; ++j) {
                                    uint8_t nv = F.neg[add32[va[j]][vb[j]]];
                                    uint32_t bit = 1U << j;
                                    if (nv & 1U) b0 |= bit;
                                    if (nv & 2U) b1 |= bit;
                                    if (nv & 4U) b2 |= bit;
                                    if (nv & 8U) b3 |= bit;
                                    if (nv & 16U) b4 |= bit;
                                }
                                t0[idx] = b0; t1[idx] = b1; t2[idx] = b2; t3[idx] = b3; t4[idx] = b4;
                                ++idx;
                            }
                        }
                        std::memcpy(cur_buf, sr[sub[0]][1].data(), static_cast<size_t>(r_cols));
                        for (int oi = 0; oi < outer_k; ++oi) {
                            const uint8_t* vo = sr[sub[oi + 1]][1].data();
                            for (int j = 0; j < r_cols; ++j) cur_buf[j] = add32[cur_buf[j]][vo[j]];
                        }
                        run_gray_code(
                            outer_k, 24, stop_flag,
                            [&]() {
                                uint32_t u0 = 0, u1 = 0, u2 = 0, u3 = 0, u4 = 0;
                                for (int j = 0; j < r_cols; ++j) {
                                    uint8_t v = cur_buf[j];
                                    uint32_t bit = 1U << j;
                                    if (v & 1U) u0 |= bit;
                                    if (v & 2U) u1 |= bit;
                                    if (v & 4U) u2 |= bit;
                                    if (v & 8U) u3 |= bit;
                                    if (v & 16U) u4 |= bit;
                                }
                                uint32x4_t vu0 = vdupq_n_u32(u0), vu1 = vdupq_n_u32(u1), vu2 = vdupq_n_u32(u2);
                                uint32x4_t vu3 = vdupq_n_u32(u3), vu4 = vdupq_n_u32(u4);
                                uint8x16_t vmin = vdupq_n_u8(255);
                                for (int blk = 0; blk < 576; blk += 16) {
                                    auto mk = [&](int off) -> uint32x4_t {
                                        uint32x4_t m = vorrq_u32(
                                            vorrq_u32(veorq_u32(vu0, vld1q_u32(t0 + off)), veorq_u32(vu1, vld1q_u32(t1 + off))),
                                            vorrq_u32(veorq_u32(vu2, vld1q_u32(t2 + off)), veorq_u32(vu3, vld1q_u32(t3 + off)))
                                        );
                                        return vorrq_u32(m, veorq_u32(vu4, vld1q_u32(t4 + off)));
                                    };
                                    vmin = vminq_u8(vmin, neon_popcnt16_u32(mk(blk), mk(blk + 4), mk(blk + 8), mk(blk + 12)));
                                }
                                int mn = static_cast<int>(vminvq_u8(vmin));
                                l_ops += 576ULL;
                                if (mn < need_other) {
                                    record_low_wt(mn);
                                    return;
                                }
                                if (l_ops >= kTickFlush) check_tick();
                            },
                            [&](int gi, int old_a, int new_a) {
                                uint8_t da = F.sub[new_a][old_a];
                                const uint8_t* vd = sr[sub[gi + 1]][da].data();
                                for (int j = 0; j < r_cols; ++j) cur_buf[j] = add32[cur_buf[j]][vd[j]];
                            }
                        );
                        return;
                    }
                }

                // --- Fast Path 4b: Q == 49 (F_49) ARM64 NEON 6-Plane Bit-Sliced Gray-Code (r_cols <= 16, w >= 5) ---
                if (reserved_whole && !force_scalar && Q == 49 && r_cols <= 16 && w_eff >= 5) {
                    const int outer_k = w_eff - 3;
                    const int rA = sub[w_eff - 2];
                    const int rB = sub[w_eff - 1];
                    alignas(64) uint16_t t0[2304], t1[2304], t2[2304], t3[2304], t4[2304], t5[2304];
                    int idx = 0;
                    for (int a = 1; a <= 48; ++a) {
                        const uint8_t* va = sr[rA][a].data();
                        for (int b = 1; b <= 48; ++b) {
                            const uint8_t* vb = sr[rB][b].data();
                            uint16_t b0 = 0, b1 = 0, b2 = 0, b3 = 0, b4 = 0, b5 = 0;
                            for (int j = 0; j < r_cols; ++j) {
                                uint8_t nv = F.neg[F.add[va[j]][vb[j]]];
                                uint16_t bit = static_cast<uint16_t>(1U << j);
                                if (nv & 1U) b0 |= bit;
                                if (nv & 2U) b1 |= bit;
                                if (nv & 4U) b2 |= bit;
                                if (nv & 8U) b3 |= bit;
                                if (nv & 16U) b4 |= bit;
                                if (nv & 32U) b5 |= bit;
                            }
                            t0[idx] = b0; t1[idx] = b1; t2[idx] = b2;
                            t3[idx] = b3; t4[idx] = b4; t5[idx] = b5;
                            ++idx;
                        }
                    }
                    std::memcpy(cur_buf, sr[sub[0]][1].data(), static_cast<size_t>(r_cols));
                    for (int oi = 0; oi < outer_k; ++oi) {
                        const uint8_t* vo = sr[sub[oi + 1]][1].data();
                        for (int j = 0; j < r_cols; ++j) cur_buf[j] = F.add[cur_buf[j]][vo[j]];
                    }
                    run_gray_code(
                        outer_k, 48, stop_flag,
                        [&]() {
                            uint16_t u0 = 0, u1 = 0, u2 = 0, u3 = 0, u4 = 0, u5 = 0;
                            for (int j = 0; j < r_cols; ++j) {
                                uint8_t v = cur_buf[j];
                                uint16_t bit = static_cast<uint16_t>(1U << j);
                                if (v & 1U) u0 |= bit;
                                if (v & 2U) u1 |= bit;
                                if (v & 4U) u2 |= bit;
                                if (v & 8U) u3 |= bit;
                                if (v & 16U) u4 |= bit;
                                if (v & 32U) u5 |= bit;
                            }
                            uint16x8_t vu0 = vdupq_n_u16(u0), vu1 = vdupq_n_u16(u1), vu2 = vdupq_n_u16(u2);
                            uint16x8_t vu3 = vdupq_n_u16(u3), vu4 = vdupq_n_u16(u4), vu5 = vdupq_n_u16(u5);
                            uint8x16_t vmin = vdupq_n_u8(255);
                            for (int blk = 0; blk < 2304; blk += 16) {
                                auto mk = [&](int off) -> uint16x8_t {
                                    uint16x8_t m = vorrq_u16(
                                        vorrq_u16(veorq_u16(vu0, vld1q_u16(t0 + off)), veorq_u16(vu1, vld1q_u16(t1 + off))),
                                        vorrq_u16(veorq_u16(vu2, vld1q_u16(t2 + off)), veorq_u16(vu3, vld1q_u16(t3 + off)))
                                    );
                                    return vorrq_u16(m, vorrq_u16(veorq_u16(vu4, vld1q_u16(t4 + off)), veorq_u16(vu5, vld1q_u16(t5 + off))));
                                };
                                vmin = vminq_u8(vmin, neon_popcnt16_u16(mk(blk), mk(blk + 8)));
                            }
                            int mn = static_cast<int>(vminvq_u8(vmin));
                            l_ops += 2304ULL;
                            if (__builtin_expect(mn < need_other, 0)) {
                                record_low_wt(mn);
                                return;
                            }
                            if (__builtin_expect(l_ops >= kTickFlush, 0)) check_tick();
                        },
                        [&](int gi, int old_a, int new_a) {
                            uint8_t da = F.sub[new_a][old_a];
                            const uint8_t* vd = sr[sub[gi + 1]][da].data();
                            for (int j = 0; j < r_cols; ++j) cur_buf[j] = F.add[cur_buf[j]][vd[j]];
                        }
                    );
                    return;
                }

                // --- Fast Path 4c: Q == 64 (F_64, char 2) ARM64 NEON 6-Plane Bit-Sliced Gray-Code (r_cols <= 32, w >= 5) ---
                if (reserved_whole && !force_scalar && Q == 64 && F.p == 2 && r_cols <= 32 && w_eff >= 5) {
                    uint16_t nz16_q64 = 0;
                    if (r_cols > 16 && need_other <= 12) {
                        for (int s = 0; s < w_eff; ++s) {
                            const auto& p1 = q64_planes[sub[s]][1];
                            nz16_q64 |= static_cast<uint16_t>(p1[0] | p1[1] | p1[2] | p1[3] | p1[4] | p1[5]);
                        }
                    }
                    const bool use_prefix16_q64 =
                        (r_cols <= 16) ||
                        (need_other <= 12 && __builtin_popcount(static_cast<unsigned>(nz16_q64)) >= 15);
                    if (use_prefix16_q64) {
                        const int outer_k = w_eff - 3;
                        const int rA = sub[w_eff - 2];
                        const int rB = sub[w_eff - 1];
                        alignas(64) uint16_t t0[3969], t1[3969], t2[3969], t3[3969], t4[3969], t5[3969];
                        int idx = 0;
                        for (int a = 1; a <= 63; ++a) {
                            const auto& pa = q64_planes[rA][a];
                            for (int b = 1; b <= 63; ++b) {
                                const auto& pb = q64_planes[rB][b];
                                t0[idx] = static_cast<uint16_t>(pa[0] ^ pb[0]);
                                t1[idx] = static_cast<uint16_t>(pa[1] ^ pb[1]);
                                t2[idx] = static_cast<uint16_t>(pa[2] ^ pb[2]);
                                t3[idx] = static_cast<uint16_t>(pa[3] ^ pb[3]);
                                t4[idx] = static_cast<uint16_t>(pa[4] ^ pb[4]);
                                t5[idx] = static_cast<uint16_t>(pa[5] ^ pb[5]);
                                ++idx;
                            }
                        }
                        uint32_t u0 = q64_planes[sub[0]][1][0], u1 = q64_planes[sub[0]][1][1];
                        uint32_t u2 = q64_planes[sub[0]][1][2], u3 = q64_planes[sub[0]][1][3];
                        uint32_t u4 = q64_planes[sub[0]][1][4], u5 = q64_planes[sub[0]][1][5];
                        for (int oi = 0; oi < outer_k; ++oi) {
                            const auto& po = q64_planes[sub[oi + 1]][1];
                            u0 ^= po[0]; u1 ^= po[1]; u2 ^= po[2];
                            u3 ^= po[3]; u4 ^= po[4]; u5 ^= po[5];
                        }
                        run_gray_code(
                            outer_k, 63, stop_flag,
                            [&]() {
                                const uint16_t u0l = static_cast<uint16_t>(u0), u1l = static_cast<uint16_t>(u1);
                                const uint16_t u2l = static_cast<uint16_t>(u2), u3l = static_cast<uint16_t>(u3);
                                const uint16_t u4l = static_cast<uint16_t>(u4), u5l = static_cast<uint16_t>(u5);
                                uint16x8_t vu0 = vdupq_n_u16(u0l), vu1 = vdupq_n_u16(u1l), vu2 = vdupq_n_u16(u2l);
                                uint16x8_t vu3 = vdupq_n_u16(u3l), vu4 = vdupq_n_u16(u4l), vu5 = vdupq_n_u16(u5l);
                                uint8x16_t vmin = vdupq_n_u8(255);
                                for (int blk = 0; blk < 3968; blk += 16) {
                                    auto mk = [&](int off) -> uint16x8_t {
                                        uint16x8_t m = vorrq_u16(
                                            vorrq_u16(veorq_u16(vu0, vld1q_u16(t0 + off)), veorq_u16(vu1, vld1q_u16(t1 + off))),
                                            vorrq_u16(veorq_u16(vu2, vld1q_u16(t2 + off)), veorq_u16(vu3, vld1q_u16(t3 + off)))
                                        );
                                        return vorrq_u16(m, vorrq_u16(veorq_u16(vu4, vld1q_u16(t4 + off)), veorq_u16(vu5, vld1q_u16(t5 + off))));
                                    };
                                    vmin = vminq_u8(vmin, neon_popcnt16_u16(mk(blk), mk(blk + 8)));
                                }
                                int mn = static_cast<int>(vminvq_u8(vmin));
                                int wt3968 = __builtin_popcount(static_cast<unsigned>(static_cast<uint16_t>(
                                    (u0l ^ t0[3968]) | (u1l ^ t1[3968]) | (u2l ^ t2[3968]) |
                                    (u3l ^ t3[3968]) | (u4l ^ t4[3968]) | (u5l ^ t5[3968])
                                )));
                                if (wt3968 < mn) mn = wt3968;
                                l_ops += 3969ULL;
                                if (__builtin_expect(mn < need_other, 0)) {
                                    if (r_cols <= 16) {
                                        record_low_wt(mn);
                                        return;
                                    }
                                    int mn_full = 255;
                                    for (int i = 0; i < 3969; ++i) {
                                        uint16_t m16 = static_cast<uint16_t>(
                                            (u0l ^ t0[i]) | (u1l ^ t1[i]) | (u2l ^ t2[i]) |
                                            (u3l ^ t3[i]) | (u4l ^ t4[i]) | (u5l ^ t5[i])
                                        );
                                        if (__builtin_expect(__builtin_popcount(static_cast<unsigned>(m16)) < need_other, 0)) {
                                            const auto& pa = q64_planes[rA][1 + (i / 63)];
                                            const auto& pb = q64_planes[rB][1 + (i % 63)];
                                            int wt = __builtin_popcount(
                                                (u0 ^ pa[0] ^ pb[0]) | (u1 ^ pa[1] ^ pb[1]) |
                                                (u2 ^ pa[2] ^ pb[2]) | (u3 ^ pa[3] ^ pb[3]) |
                                                (u4 ^ pa[4] ^ pb[4]) | (u5 ^ pa[5] ^ pb[5])
                                            );
                                            if (wt < mn_full) mn_full = wt;
                                        }
                                    }
                                    if (__builtin_expect(mn_full < need_other, 0)) {
                                        record_low_wt(mn_full);
                                        return;
                                    }
                                }
                                if (__builtin_expect(l_ops >= kTickFlush, 0)) check_tick();
                            },
                            [&](int gi, int old_a, int new_a) {
                                int da = old_a ^ new_a;
                                const auto& pd = q64_planes[sub[gi + 1]][da];
                                u0 ^= pd[0]; u1 ^= pd[1]; u2 ^= pd[2];
                                u3 ^= pd[3]; u4 ^= pd[4]; u5 ^= pd[5];
                            }
                        );
                        return;
                    }
                }

                // --- Fast Path 5: Q >= 9 (especially Q=49, Q=64, or r_cols > 32) NEON Column-Affine Histogram ---
                if (reserved_whole && !force_scalar && Q > 4 && w_eff >= 3) {
                    const int outer_k = w_eff - 3;
                    const int r_prev = sub[w_eff - 2];
                    const int r_last = sub[w_eff - 1];
                    const uint8_t* mf_prev = match_flat[r_prev].data();
                    const uint8_t* mf_last = match_flat[r_last].data();

                    int zz_cols[kMaxN], zp_cols[kMaxN], pz_cols[kMaxN], pp_cols[kMaxN];
                    int n_zz = 0, n_zp = 0, n_pz = 0, n_pp = 0;
                    uint8_t pp_rho[kMaxN]{};
                    for (int j = 0; j < r_cols; ++j) {
                        uint8_t pj = G_sys[r_last][other_cols[j]];
                        uint8_t qj = G_sys[r_prev][other_cols[j]];
                        if (pj == 0) {
                            if (qj == 0) zz_cols[n_zz++] = j;
                            else zp_cols[n_zp++] = j;
                        } else {
                            if (qj == 0) pz_cols[n_pz++] = j;
                            else {
                                pp_cols[n_pp] = j;
                                pp_rho[n_pp] = F.mul[F.neg[qj]][F.inv[pj]];
                                ++n_pp;
                            }
                        }
                    }
                    const int n_pp16 = (n_pp + 15) & ~15;
                    const int s_stride = (n_pp16 > 0) ? n_pp16 : 16;

                    // Precompute compact L1-dense affine shifts s_tbl[a1 * s_stride + t] = a1 * (-q_j / p_j)
                    const bool char2_fast = (F.p == 2 && Q <= 64);
                    alignas(64) uint8_t s_buf1[64 * kMaxN];
                    alignas(64) uint8_t s_buf2[64 * kMaxN];
                    std::vector<std::array<uint8_t, kMaxN>> s_gen;
                    if (char2_fast) {
                        for (int a1 = 1; a1 < Q; ++a1) {
                            uint8_t* dst = s_buf1 + a1 * s_stride;
                            for (int t = 0; t < n_pp; ++t) dst[t] = F.mul[a1][pp_rho[t]];
                            for (int t = n_pp; t < s_stride; ++t) dst[t] = 0;
                        }
                    } else if (is_odd_p2) {
                        for (int a1 = 1; a1 < Q; ++a1) {
                            uint8_t* dlo = s_buf1 + a1 * s_stride;
                            uint8_t* dhi = s_buf2 + a1 * s_stride;
                            for (int t = 0; t < n_pp; ++t) {
                                uint8_t sv = F.mul[a1][pp_rho[t]];
                                dlo[t] = p2_lo[sv];
                                dhi[t] = p2_hi[sv];
                            }
                            for (int t = n_pp; t < s_stride; ++t) { dlo[t] = 0; dhi[t] = 0; }
                        }
                    } else {
                        s_gen.assign(Q, {});
                        for (int a1 = 1; a1 < Q; ++a1) {
                            for (int t = 0; t < n_pp; ++t) s_gen[a1][t] = F.mul[a1][pp_rho[t]];
                        }
                    }

                    std::memcpy(cur_buf, sr[sub[0]][1].data(), static_cast<size_t>(r_cols));
                    for (int oi = 0; oi < outer_k; ++oi) {
                        const uint8_t* vo = sr[sub[oi + 1]][1].data();
                        for (int j = 0; j < r_cols; ++j) cur_buf[j] = F.add[cur_buf[j]][vo[j]];
                    }

                    const int hist_sz = char2_fast ? Q : (is_odd_p2 ? p2_hist_sz : ((Q + 15) & ~15));
                    const int n_hvec = hist_sz / 16;

                    run_gray_code(
                        outer_k, Q - 1, stop_flag,
                        [&]() {
                            int base_all_m = 0;
                            for (int i = 0; i < n_zz; ++i) base_all_m += (cur_buf[zz_cols[i]] == 0);

                            uint8_t zp_bonus[kMaxQ]{};
                            if (n_zp > 0) {
                                for (int i = 0; i < n_zp; ++i) {
                                    int j = zp_cols[i];
                                    ++zp_bonus[mf_prev[(j << m_shift) | cur_buf[j]]];
                                }
                            }

                            alignas(64) uint8_t base_cnt[kMaxQ]{};
                            if (n_pz > 0) {
                                for (int i = 0; i < n_pz; ++i) {
                                    int j = pz_cols[i];
                                    uint8_t mv = mf_last[(j << m_shift) | cur_buf[j]];
                                    ++base_cnt[is_odd_p2 ? p2_pack[mv] : mv];
                                }
                                base_cnt[0] = 0;
                            }

                            alignas(64) uint8_t up_c2[kMaxN]{};
                            alignas(64) uint8_t up_lo[kMaxN]{};
                            alignas(64) uint8_t up_hi[kMaxN]{};
                            if (char2_fast || !is_odd_p2) {
                                for (int t = 0; t < n_pp; ++t) {
                                    int j = pp_cols[t];
                                    up_c2[t] = mf_last[(j << m_shift) | cur_buf[j]];
                                }
                            } else {
                                for (int t = 0; t < n_pp; ++t) {
                                    int j = pp_cols[t];
                                    uint8_t mv = mf_last[(j << m_shift) | cur_buf[j]];
                                    up_lo[t] = p2_lo[mv];
                                    up_hi[t] = p2_hi[mv];
                                }
                            }

                            alignas(64) uint8_t a_buf[kMaxN];
                            alignas(64) uint8_t cnt[kMaxQ];

                            if (char2_fast) {
                                uint8x16_t vb0 = vld1q_u8(base_cnt + 0);
                                uint8x16_t vb1 = (n_hvec > 1) ? vld1q_u8(base_cnt + 16) : vdupq_n_u8(0);
                                uint8x16_t vb2 = (n_hvec > 2) ? vld1q_u8(base_cnt + 32) : vdupq_n_u8(0);
                                uint8x16_t vb3 = (n_hvec > 3) ? vld1q_u8(base_cnt + 48) : vdupq_n_u8(0);
                                uint8x16_t vup0 = vld1q_u8(up_c2 + 0);
                                uint8x16_t vup1 = (n_pp > 16) ? vld1q_u8(up_c2 + 16) : vdupq_n_u8(0);
                                for (int a1 = 1; a1 < Q; ++a1) {
                                    const uint8_t* sp = s_buf1 + a1 * s_stride;
                                    if (n_pp <= 16) {
                                        vst1q_u8(a_buf, veorq_u8(vup0, vld1q_u8(sp)));
                                    } else if (n_pp <= 32) {
                                        vst1q_u8(a_buf, veorq_u8(vup0, vld1q_u8(sp)));
                                        vst1q_u8(a_buf + 16, veorq_u8(vup1, vld1q_u8(sp + 16)));
                                    } else {
                                        for (int off = 0; off < n_pp16; off += 16) {
                                            vst1q_u8(a_buf + off, veorq_u8(vld1q_u8(up_c2 + off), vld1q_u8(sp + off)));
                                        }
                                    }
                                    vst1q_u8(cnt + 0, vb0);
                                    if (n_hvec > 1) vst1q_u8(cnt + 16, vb1);
                                    if (n_hvec > 2) { vst1q_u8(cnt + 32, vb2); vst1q_u8(cnt + 48, vb3); }
                                    int t = 0;
                                    for (; t + 3 < n_pp; t += 4) {
                                        ++cnt[a_buf[t]]; ++cnt[a_buf[t + 1]];
                                        ++cnt[a_buf[t + 2]]; ++cnt[a_buf[t + 3]];
                                    }
                                    for (; t < n_pp; ++t) ++cnt[a_buf[t]];
                                    cnt[0] = 0;
                                    uint8x16_t mxv = vld1q_u8(cnt + 0);
                                    if (n_hvec > 1) mxv = vmaxq_u8(mxv, vld1q_u8(cnt + 16));
                                    if (n_hvec > 2) {
                                        uint8x16_t m23 = vmaxq_u8(vld1q_u8(cnt + 32), vld1q_u8(cnt + 48));
                                        mxv = vmaxq_u8(mxv, m23);
                                    }
                                    int mx = static_cast<int>(vmaxvq_u8(mxv));
                                    l_ops += static_cast<uint64_t>(Q - 1);
                                    int min_wt_o = r_cols - (base_all_m + static_cast<int>(zp_bonus[a1]) + mx);
                                    if (__builtin_expect(min_wt_o < need_other, 0)) {
                                        record_low_wt(min_wt_o);
                                        return;
                                    }
                                    if (__builtin_expect(l_ops >= kTickFlush, 0) && !check_tick()) return;
                                }
                            } else if (is_odd_p2) {
                                uint8x16_t vp = vdupq_n_u8(static_cast<uint8_t>(F.p));
                                uint8x16_t vb0 = vld1q_u8(base_cnt + 0);
                                uint8x16_t vb1 = (n_hvec > 1) ? vld1q_u8(base_cnt + 16) : vdupq_n_u8(0);
                                uint8x16_t vb2 = (n_hvec > 2) ? vld1q_u8(base_cnt + 32) : vdupq_n_u8(0);
                                uint8x16_t vb3 = (n_hvec > 3) ? vld1q_u8(base_cnt + 48) : vdupq_n_u8(0);
                                uint8x16_t vulo0 = vld1q_u8(up_lo + 0), vuhi0 = vld1q_u8(up_hi + 0);
                                uint8x16_t vulo1 = (n_pp > 16) ? vld1q_u8(up_lo + 16) : vdupq_n_u8(0);
                                uint8x16_t vuhi1 = (n_pp > 16) ? vld1q_u8(up_hi + 16) : vdupq_n_u8(0);
                                for (int a1 = 1; a1 < Q; ++a1) {
                                    const uint8_t* spl = s_buf1 + a1 * s_stride;
                                    const uint8_t* sph = s_buf2 + a1 * s_stride;
                                    auto step_p2 = [&](uint8x16_t ul, uint8x16_t uh, const uint8_t* sl, const uint8_t* sh, uint8_t* dst) {
                                        uint8x16_t slo = vaddq_u8(ul, vld1q_u8(sl));
                                        slo = vminq_u8(slo, vsubq_u8(slo, vp));
                                        uint8x16_t shi = vaddq_u8(uh, vld1q_u8(sh));
                                        shi = vminq_u8(shi, vsubq_u8(shi, vp));
                                        vst1q_u8(dst, (p2_shift == 2) ? vsliq_n_u8(slo, shi, 2) : vsliq_n_u8(slo, shi, 3));
                                    };
                                    if (n_pp <= 16) {
                                        step_p2(vulo0, vuhi0, spl, sph, a_buf);
                                    } else if (n_pp <= 32) {
                                        step_p2(vulo0, vuhi0, spl, sph, a_buf);
                                        step_p2(vulo1, vuhi1, spl + 16, sph + 16, a_buf + 16);
                                    } else {
                                        for (int off = 0; off < n_pp16; off += 16) {
                                            step_p2(vld1q_u8(up_lo + off), vld1q_u8(up_hi + off), spl + off, sph + off, a_buf + off);
                                        }
                                    }
                                    vst1q_u8(cnt + 0, vb0);
                                    if (n_hvec > 1) vst1q_u8(cnt + 16, vb1);
                                    if (n_hvec > 2) vst1q_u8(cnt + 32, vb2);
                                    if (n_hvec > 3) vst1q_u8(cnt + 48, vb3);
                                    int t = 0;
                                    for (; t + 3 < n_pp; t += 4) {
                                        ++cnt[a_buf[t]]; ++cnt[a_buf[t + 1]];
                                        ++cnt[a_buf[t + 2]]; ++cnt[a_buf[t + 3]];
                                    }
                                    for (; t < n_pp; ++t) ++cnt[a_buf[t]];
                                    cnt[0] = 0;
                                    uint8x16_t mxv = vld1q_u8(cnt + 0);
                                    if (n_hvec > 1) mxv = vmaxq_u8(mxv, vld1q_u8(cnt + 16));
                                    if (n_hvec > 2) mxv = vmaxq_u8(mxv, vld1q_u8(cnt + 32));
                                    if (n_hvec > 3) mxv = vmaxq_u8(mxv, vld1q_u8(cnt + 48));
                                    int mx = static_cast<int>(vmaxvq_u8(mxv));
                                    l_ops += static_cast<uint64_t>(Q - 1);
                                    int min_wt_o = r_cols - (base_all_m + static_cast<int>(zp_bonus[a1]) + mx);
                                    if (__builtin_expect(min_wt_o < need_other, 0)) {
                                        record_low_wt(min_wt_o);
                                        return;
                                    }
                                    if (__builtin_expect(l_ops >= kTickFlush, 0) && !check_tick()) return;
                                }
                            } else {
                                for (int a1 = 1; a1 < Q; ++a1) {
                                    std::memcpy(cnt, base_cnt, static_cast<size_t>(hist_sz));
                                    const uint8_t* sv = s_gen[a1].data();
                                    for (int t = 0; t < n_pp; ++t) ++cnt[F.add[up_c2[t]][sv[t]]];
                                    cnt[0] = 0;
                                    uint8x16_t mxv = vld1q_u8(cnt);
                                    for (int h_off = 16; h_off < hist_sz; h_off += 16) {
                                        mxv = vmaxq_u8(mxv, vld1q_u8(cnt + h_off));
                                    }
                                    int mx = static_cast<int>(vmaxvq_u8(mxv));
                                    l_ops += static_cast<uint64_t>(Q - 1);
                                    int min_wt_o = r_cols - (base_all_m + static_cast<int>(zp_bonus[a1]) + mx);
                                    if (min_wt_o < need_other) {
                                        record_low_wt(min_wt_o);
                                        return;
                                    }
                                    if (l_ops >= kTickFlush && !check_tick()) return;
                                }
                            }
                        },
                        [&](int gi, int old_a, int new_a) {
                            uint8_t da = F.sub[new_a][old_a];
                            const uint8_t* vd = sr[sub[gi + 1]][da].data();
                            if (char2_fast) {
                                for (int j = 0; j < r_cols; ++j) cur_buf[j] ^= vd[j];
                            } else {
                                for (int j = 0; j < r_cols; ++j) cur_buf[j] = F.add[cur_buf[j]][vd[j]];
                            }
                        }
                    );
                    return;
                }
#endif

                // --- Portable Scalar Path (also invoked when --force-scalar or tight budget fallback) ---
                if (Q == 4 && r_cols <= 64) {
                    auto dfs_q4 = [&](auto& self, int d_idx, uint64_t clo, uint64_t chi) -> void {
                        if (stop_flag.load(std::memory_order_relaxed)) return;
                        int r_i = sub[d_idx];
                        if (d_idx == w_eff - 1) {
                            if (reserved_whole) {
                                int wt1 = __builtin_popcountll((clo ^ q4_lo0[r_i][1]) | (chi ^ q4_hi0[r_i][1]));
                                int wt2 = __builtin_popcountll((clo ^ q4_lo0[r_i][2]) | (chi ^ q4_hi0[r_i][2]));
                                int wt3 = __builtin_popcountll((clo ^ q4_lo0[r_i][3]) | (chi ^ q4_hi0[r_i][3]));
                                l_ops += 3;
                                int mn = std::min(wt1, std::min(wt2, wt3));
                                if (mn < need_other) {
                                    record_low_wt(mn);
                                    return;
                                }
                                if (l_ops >= kTickFlush) check_tick();
                                return;
                            }
                            for (int a = 1; a <= 3; ++a) {
                                if (!take_ops(1ULL)) {
                                    if (!stop_flag.load(std::memory_order_relaxed)) record_op_limit();
                                    return;
                                }
                                int wt = __builtin_popcountll((clo ^ q4_lo0[r_i][a]) | (chi ^ q4_hi0[r_i][a]));
                                if (wt < need_other) {
                                    record_low_wt(wt);
                                    return;
                                }
                                if (++l_ops >= kTickFlush && !check_tick()) return;
                            }
                            return;
                        }
                        self(self, d_idx + 1, clo ^ q4_lo0[r_i][1], chi ^ q4_hi0[r_i][1]);
                        if (stop_flag.load(std::memory_order_relaxed)) return;
                        self(self, d_idx + 1, clo ^ q4_lo0[r_i][2], chi ^ q4_hi0[r_i][2]);
                        if (stop_flag.load(std::memory_order_relaxed)) return;
                        self(self, d_idx + 1, clo ^ q4_lo0[r_i][3], chi ^ q4_hi0[r_i][3]);
                    };
                    dfs_q4(dfs_q4, 1, q4_lo0[sub[0]][1], q4_hi0[sub[0]][1]);
                } else if (Q == 4) {
                    auto dfs_q4_128 = [&](auto& self, int d_idx, uint64_t l0, uint64_t h0, uint64_t l1, uint64_t h1) -> void {
                        if (stop_flag.load(std::memory_order_relaxed)) return;
                        int r_i = sub[d_idx];
                        if (d_idx == w_eff - 1) {
                            if (reserved_whole) {
                                int wt1 = __builtin_popcountll((l0 ^ q4_lo0[r_i][1]) | (h0 ^ q4_hi0[r_i][1])) +
                                          __builtin_popcountll((l1 ^ q4_lo1[r_i][1]) | (h1 ^ q4_hi1[r_i][1]));
                                int wt2 = __builtin_popcountll((l0 ^ q4_lo0[r_i][2]) | (h0 ^ q4_hi0[r_i][2])) +
                                          __builtin_popcountll((l1 ^ q4_lo1[r_i][2]) | (h1 ^ q4_hi1[r_i][2]));
                                int wt3 = __builtin_popcountll((l0 ^ q4_lo0[r_i][3]) | (h0 ^ q4_hi0[r_i][3])) +
                                          __builtin_popcountll((l1 ^ q4_lo1[r_i][3]) | (h1 ^ q4_hi1[r_i][3]));
                                l_ops += 3;
                                int mn = std::min(wt1, std::min(wt2, wt3));
                                if (mn < need_other) {
                                    record_low_wt(mn);
                                    return;
                                }
                                if (l_ops >= kTickFlush) check_tick();
                                return;
                            }
                            for (int a = 1; a <= 3; ++a) {
                                if (!take_ops(1ULL)) {
                                    if (!stop_flag.load(std::memory_order_relaxed)) record_op_limit();
                                    return;
                                }
                                int wt = __builtin_popcountll((l0 ^ q4_lo0[r_i][a]) | (h0 ^ q4_hi0[r_i][a])) +
                                         __builtin_popcountll((l1 ^ q4_lo1[r_i][a]) | (h1 ^ q4_hi1[r_i][a]));
                                if (wt < need_other) {
                                    record_low_wt(wt);
                                    return;
                                }
                                if (++l_ops >= kTickFlush && !check_tick()) return;
                            }
                            return;
                        }
                        for (int a = 1; a <= 3; ++a) {
                            self(self, d_idx + 1, l0 ^ q4_lo0[r_i][a], h0 ^ q4_hi0[r_i][a],
                                 l1 ^ q4_lo1[r_i][a], h1 ^ q4_hi1[r_i][a]);
                            if (stop_flag.load(std::memory_order_relaxed)) return;
                        }
                    };
                    dfs_q4_128(dfs_q4_128, 1, q4_lo0[sub[0]][1], q4_hi0[sub[0]][1],
                               q4_lo1[sub[0]][1], q4_hi1[sub[0]][1]);
                } else {
                    std::memcpy(cur_buf, sr[sub[0]][1].data(), static_cast<size_t>(r_cols));
                    const bool use_hist = reserved_whole;
                    const int r_last = sub[w_eff - 1];
                    const auto& zc = z_cols[r_last];
                    const int n_z = static_cast<int>(zc.size());
                    const uint8_t* mf = match_flat[r_last].data();

                    auto eval_leaf_hist = [&](const uint8_t* vec) -> void {
                        int all_m = 0;
                        for (int zi = 0; zi < n_z; ++zi) {
                            all_m += (vec[zc[zi]] == 0);
                        }
                        uint8_t cnt[kMaxQ];
                        std::memset(cnt, 0, static_cast<size_t>(Q));
                        for (int j = 0; j < r_cols; ++j) {
                            ++cnt[mf[(j << m_shift) | vec[j]]];
                        }
                        int mx = 0;
                        for (int a = 1; a < Q; ++a) {
                            if (cnt[a] > mx) mx = cnt[a];
                        }
                        l_ops += static_cast<uint64_t>(Q - 1);
                        int min_wt_o = r_cols - (all_m + mx);
                        if (min_wt_o < need_other) {
                            record_low_wt(min_wt_o);
                            return;
                        }
                        if (l_ops >= kTickFlush) check_tick();
                    };

                    auto dfs_fq = [&](auto& self, int d_idx) -> void {
                        if (stop_flag.load(std::memory_order_relaxed)) return;
                        int r_i = sub[d_idx];
                        if (d_idx == w_eff - 1) {
                            if (use_hist) {
                                eval_leaf_hist(cur_buf);
                                return;
                            }
                            const auto& nsr = neg_sr[r_i];
                            for (int a = 1; a < Q; ++a) {
                                if (!take_ops(1ULL)) {
                                    if (!stop_flag.load(std::memory_order_relaxed)) record_op_limit();
                                    return;
                                }
                                const uint8_t* nv = nsr[a].data();
                                int wt_o = 0;
                                for (int j = 0; j < r_cols; ++j) {
                                    wt_o += (cur_buf[j] != nv[j]);
                                }
                                if (wt_o < need_other) {
                                    record_low_wt(wt_o);
                                    return;
                                }
                                if (++l_ops >= kTickFlush && !check_tick()) return;
                            }
                            return;
                        }
                        if (use_hist && d_idx == w_eff - 2) {
                            const auto& sri = sr[r_i];
                            if (Q <= 32) {
                                for (int a1 = 1; a1 < Q; ++a1) {
                                    const uint8_t* av = sri[a1].data();
                                    uint8_t cnt[32]{};
                                    for (int j = 0; j < r_cols; ++j) {
                                        ++cnt[mf[(j << 5) | add32[cur_buf[j]][av[j]]]];
                                    }
                                    int all_m = 0;
                                    for (int zi = 0; zi < n_z; ++zi) {
                                        int zj = zc[zi];
                                        all_m += (add32[cur_buf[zj]][av[zj]] == 0);
                                    }
                                    int mx = 0;
                                    for (int a = 1; a < Q; ++a) {
                                        if (cnt[a] > mx) mx = cnt[a];
                                    }
                                    l_ops += static_cast<uint64_t>(Q - 1);
                                    int min_wt_o = r_cols - (all_m + mx);
                                    if (min_wt_o < need_other) {
                                        record_low_wt(min_wt_o);
                                        return;
                                    }
                                    if (l_ops >= kTickFlush && !check_tick()) return;
                                }
                            } else {
                                for (int a1 = 1; a1 < Q; ++a1) {
                                    const uint8_t* av = sri[a1].data();
                                    uint8_t cnt[kMaxQ];
                                    std::memset(cnt, 0, static_cast<size_t>(Q));
                                    for (int j = 0; j < r_cols; ++j) {
                                        ++cnt[mf[(j << m_shift) | F.add[cur_buf[j]][av[j]]]];
                                    }
                                    int all_m = 0;
                                    for (int zi = 0; zi < n_z; ++zi) {
                                        int zj = zc[zi];
                                        all_m += (F.add[cur_buf[zj]][av[zj]] == 0);
                                    }
                                    int mx = 0;
                                    for (int a = 1; a < Q; ++a) {
                                        if (cnt[a] > mx) mx = cnt[a];
                                    }
                                    l_ops += static_cast<uint64_t>(Q - 1);
                                    int min_wt_o = r_cols - (all_m + mx);
                                    if (min_wt_o < need_other) {
                                        record_low_wt(min_wt_o);
                                        return;
                                    }
                                    if (l_ops >= kTickFlush && !check_tick()) return;
                                }
                            }
                            return;
                        }
                        uint8_t saved[kMaxN];
                        std::memcpy(saved, cur_buf, static_cast<size_t>(r_cols));
                        const auto& sri = sr[r_i];
                        for (int a = 1; a < Q && !stop_flag.load(std::memory_order_relaxed); ++a) {
                            const uint8_t* av = sri[a].data();
                            for (int j = 0; j < r_cols; ++j) {
                                cur_buf[j] = F.add[saved[j]][av[j]];
                            }
                            self(self, d_idx + 1);
                        }
                        std::memcpy(cur_buf, saved, static_cast<size_t>(r_cols));
                    };
                    dfs_fq(dfs_fq, 1);
                }
    };

    // Batch evaluator used for small weights (w == 0 with delta_free >= 1, and w <= 2).
    auto eval_subset_batch = [&](int w_eff, std::vector<int>& batch_subs, size_t& batch_count) {
        if (batch_count == 0 || stop_flag.load(std::memory_order_relaxed)) {
            batch_subs.clear();
            batch_count = 0;
            return;
        }
        const int need_other = d_target - w_eff;
        if (need_other <= 0) {
            batch_subs.clear();
            batch_count = 0;
            return;
        }
        const size_t total = batch_count;
        std::atomic<size_t> next_idx{0};
        const int n_workers = (total <= 32) ? 1 : std::max(1, std::min<int>(threads, static_cast<int>(total)));
        const size_t chunk = (total >= static_cast<size_t>(n_workers) * 32) ? 32 : 1;
        SharedOpBudget budget(global_ops.load(std::memory_order_relaxed), max_ops, n_workers);

        auto worker = [&]() {
            uint64_t l_ops = 0;
            WorkerCreditLease lease(budget);
            alignas(64) uint8_t cur_buf[kMaxN];
#if W17_HAS_METAL
            GpuBatchQueue gpu_q;
            void* gpu_q_ptr = nullptr;
            if (metal_guard.ctx != nullptr) {
                gpu_q.ctx = metal_guard.ctx;
                gpu_q.opts_p = &opts;
                gpu_q.fail_status_p = &fail_status;
                gpu_q.fail_wt_p = &fail_wt;
                gpu_q.stop_flag_p = &stop_flag;
                gpu_q.gpu_ops_p = gpu_ops_out;
                gpu_q.chunk_outer = (Q <= 9) ? 4096u : 2048u;
                gpu_q_ptr = &gpu_q;
            }
#else
            void* gpu_q_ptr = nullptr;
#endif
            auto take_ops = [&](uint64_t need) -> bool {
                return lease.take_ops(need, opts, stop_flag, record_timeout);
            };
            auto check_tick = [&]() -> bool {
                l_ops = 0;
                lease.maybe_drain();
                if (deadline_expired(opts)) {
                    record_timeout();
                    return false;
                }
                return !stop_flag.load(std::memory_order_relaxed);
            };

            while (!stop_flag.load(std::memory_order_relaxed)) {
                lease.maybe_drain();
                size_t lo = next_idx.fetch_add(chunk, std::memory_order_relaxed);
                if (lo >= total) break;
                size_t hi = std::min(lo + chunk, total);
                for (size_t bi = lo; bi < hi && !stop_flag.load(std::memory_order_relaxed); ++bi) {
                    const int* sub = batch_subs.data() + bi * static_cast<size_t>(w_eff);
                    eval_one_sub(w_eff, need_other, sub, l_ops, cur_buf, take_ops, check_tick, 0, gpu_q_ptr);
                    lease.maybe_drain();
                }
            }
#if W17_HAS_METAL
            if (gpu_q_ptr != nullptr) gpu_q.flush_all();
#endif
            lease.release_credit();
            if (lease.local_spent > 0) {
                global_ops.fetch_add(lease.local_spent, std::memory_order_relaxed);
            }
            if (deadline_expired(opts)) {
                record_timeout();
            }
        };

        if (n_workers == 1) {
            worker();
        } else {
            std::vector<std::thread> ths;
            ths.reserve(n_workers);
            for (int tw = 0; tw < n_workers; ++tw) ths.emplace_back(worker);
            for (auto& th : ths) th.join();
        }
        batch_subs.clear();
        batch_count = 0;
    };

    // If delta_free >= 1, ALWAYS check w == 0 first (nonzero codewords with 0 support on U_t,
    // supported on F_t union other_cols)!
    if (delta_free >= 1 && check_deadline_now()) {
        for (int wf = 1; wf <= delta_free && !stop_flag.load(std::memory_order_relaxed); ++wf) {
            if (wf >= d_target) continue;
            std::vector<int> f_batch;
            size_t f_cnt = 0;
            if (wf == 1) {
                for (int fi = 0; fi < delta_free; ++fi) {
                    f_batch.push_back(k_u + fi);
                    ++f_cnt;
                }
            } else {
                // wf == 2 && delta_free == 2
                f_batch.push_back(k_u);
                f_batch.push_back(k_u + 1);
                f_cnt = 1;
            }
            eval_subset_batch(wf, f_batch, f_cnt);
        }
    }

    const int eff_w_max = std::min(w_max, k_u);
    if (eff_w_max <= 0 || stop_flag.load(std::memory_order_relaxed)) return;

    // Exact orbit-min, point-stabilizer-min, and preimage-indexed canonicality tables on U_t = {0 .. k_u - 1}.
    const bool has_gp = (Gp.elems.size() > 1);
    std::vector<int> orb_min(k_u, k_u);
    for (int i = 0; i < k_u; ++i) {
        int mn = i;
        for (const auto& pi : Gp.elems) {
            if (pi[i] < mn) mn = pi[i];
        }
        orb_min[i] = mn;
    }
    std::vector<std::vector<int>> stab_min(k_u, std::vector<int>(k_u, k_u));
    std::vector<std::vector<uint8_t>> inv_elems;
    std::vector<std::vector<uint16_t>> stab_list(k_u);
    std::vector<std::vector<std::vector<uint16_t>>> nonstab_to;
    if (has_gp) {
        inv_elems.resize(Gp.elems.size(), std::vector<uint8_t>(k_u, 0));
        for (size_t gi = 0; gi < Gp.elems.size(); ++gi) {
            const auto& pi = Gp.elems[gi];
            for (int x = 0; x < k_u; ++x) {
                inv_elems[gi][pi[x]] = static_cast<uint8_t>(x);
            }
        }
        nonstab_to.assign(k_u, {});
        for (int x0 = 0; x0 < k_u; ++x0) {
            if (orb_min[x0] != x0) continue;
            for (int y = 0; y < k_u; ++y) stab_min[x0][y] = y;
            nonstab_to[x0].assign(k_u, {});
            for (size_t gi = 1; gi < Gp.elems.size(); ++gi) {
                const auto& pi = Gp.elems[gi];
                if (pi[x0] == x0) {
                    stab_list[x0].push_back(static_cast<uint16_t>(gi));
                    for (int y = 0; y < k_u; ++y) {
                        if (pi[y] < stab_min[x0][y]) stab_min[x0][y] = pi[y];
                    }
                } else {
                    int y_pre = inv_elems[gi][x0];
                    if (y_pre > x0) {
                        nonstab_to[x0][y_pre].push_back(static_cast<uint16_t>(gi));
                    }
                }
            }
        }
    }

    // Precompute subset combinations of F_t for wf = 0..delta_free
    std::array<std::vector<std::vector<int>>, 3> f_subsets;
    f_subsets[0].push_back({});
    if (delta_free >= 1) {
        for (int fi = 0; fi < delta_free; ++fi) f_subsets[1].push_back({k_u + fi});
    }
    if (delta_free == 2) {
        f_subsets[2].push_back({k_u, k_u + 1});
    }

    for (int w = 1; w <= eff_w_max && !stop_flag.load(std::memory_order_relaxed); ++w) {
        if (w >= d_target) continue;
        if (!check_deadline_now()) break;

        // Small weights (w <= 2): tiny subset count, batch evaluation keeps overhead negligible.
        if (w <= 2) {
            auto compute_batch_limit_for_wf = [&](int wf) -> size_t {
                int w_eff = w + wf;
                uint64_t ops_per_sub = (w_eff == 1) ? 1ULL : pow_sat(static_cast<uint64_t>(Q - 1), w_eff - 1);
                uint64_t used = global_ops.load(std::memory_order_relaxed);
                if (used >= max_ops) return 1;
                uint64_t rem = max_ops - used;
                if (ops_per_sub > rem) return 1;
                uint64_t max_subs = rem / ops_per_sub + 1ULL;
                return static_cast<size_t>(std::min<uint64_t>(kSubBatch, std::max<uint64_t>(1ULL, max_subs)));
            };

            std::array<size_t, 3> batch_limits{1, 1, 1};
            std::array<std::vector<int>, 3> batch_subs;
            std::array<size_t, 3> batch_counts{0, 0, 0};
            for (int wf = 0; wf <= delta_free; ++wf) {
                if (w + wf < d_target) {
                    batch_limits[wf] = compute_batch_limit_for_wf(wf);
                    batch_subs[wf].reserve(
                        std::min<size_t>(batch_limits[wf], kSubBatch) * static_cast<size_t>(w + wf)
                    );
                }
            }

            std::vector<int> cur(w);
            int img[kMaxN]{};
            auto is_canon_small = [&](const std::vector<int>& sub) -> bool {
                if (!has_gp) return true;
                const int s0 = sub[0];
                for (size_t gi = 1; gi < Gp.elems.size(); ++gi) {
                    const auto& pi = Gp.elems[gi];
                    int min_im = k_u;
                    for (int idx = 0; idx < w; ++idx) {
                        int v = pi[sub[idx]];
                        img[idx] = v;
                        if (v < min_im) min_im = v;
                    }
                    if (min_im > s0) continue;
                    if (min_im < s0) return false;
                    if (w == 2 && img[0] > img[1]) std::swap(img[0], img[1]);
                    for (int idx = 0; idx < w; ++idx) {
                        if (img[idx] < sub[idx]) return false;
                        if (img[idx] > sub[idx]) break;
                    }
                }
                return true;
            };

            auto emit_small = [&]() {
                if (!is_canon_small(cur)) return;
                for (int wf = 0; wf <= delta_free; ++wf) {
                    if (w + wf >= d_target) continue;
                    auto& dst = batch_subs[wf];
                    for (const auto& fs : f_subsets[wf]) {
                        for (int j = 0; j < w; ++j) dst.push_back(cur[j]);
                        for (int fv : fs) dst.push_back(fv);
                        ++batch_counts[wf];
                    }
                    if (batch_counts[wf] >= batch_limits[wf]) {
                        eval_subset_batch(w + wf, dst, batch_counts[wf]);
                        if (stop_flag.load(std::memory_order_relaxed)) return;
                        batch_limits[wf] = compute_batch_limit_for_wf(wf);
                    }
                }
            };

            if (w == 1) {
                for (int i = 0; i < k_u && !stop_flag.load(std::memory_order_relaxed); ++i) {
                    if (orb_min[i] != i) continue;
                    cur[0] = i;
                    emit_small();
                }
            } else {
                for (int i = 0; i <= k_u - 2 && !stop_flag.load(std::memory_order_relaxed); ++i) {
                    if (orb_min[i] != i) continue;
                    cur[0] = i;
                    const int* smin = has_gp ? stab_min[i].data() : nullptr;
                    for (int j = i + 1; j < k_u && !stop_flag.load(std::memory_order_relaxed); ++j) {
                        if (has_gp && (orb_min[j] < i || smin[j] != j)) continue;
                        cur[1] = j;
                        emit_small();
                    }
                }
            }
            for (int wf = 0; wf <= delta_free && !stop_flag.load(std::memory_order_relaxed); ++wf) {
                if (w + wf < d_target && batch_counts[wf] > 0) {
                    eval_subset_batch(w + wf, batch_subs[wf], batch_counts[wf]);
                }
            }
            continue;
        }

        // w >= 3: Parallel zero-copy (x0, x1) or (x0, x1, x2) work-stealing with O(1) preimage-indexed
        // canonicality testing — eliminates single-threaded DFS and O(|Gp|) canonicality bottlenecks.
        struct PrefixTask {
            int x0, x1, x2;
        };
        std::vector<PrefixTask> tasks;
        const int n_workers_cfg = std::max(1, threads);
        // Count valid (x0, x1) pairs first so we only expand to (x0, x1, x2) when needed for load balancing.
        std::vector<std::pair<int, int>> pairs01;
        for (int x0 = 0; x0 <= k_u - w; ++x0) {
            if (orb_min[x0] != x0) continue;
            const int* smin = has_gp ? stab_min[x0].data() : nullptr;
            for (int x1 = x0 + 1; x1 <= k_u - (w - 1); ++x1) {
                if (has_gp && (orb_min[x1] < x0 || smin[x1] != x1)) continue;
                pairs01.emplace_back(x0, x1);
            }
        }
        const bool split_x2 = (w >= 4 && pairs01.size() < static_cast<size_t>(n_workers_cfg) * 64ULL);
        if (!split_x2) {
            tasks.reserve(pairs01.size());
            for (const auto& pr : pairs01) tasks.push_back({pr.first, pr.second, -1});
        } else {
            for (const auto& pr : pairs01) {
                int x0 = pr.first, x1 = pr.second;
                const int* smin = has_gp ? stab_min[x0].data() : nullptr;
                for (int x2 = x1 + 1; x2 <= k_u - (w - 2); ++x2) {
                    if (has_gp && (orb_min[x2] < x0 || smin[x2] < x1)) continue;
                    tasks.push_back({x0, x1, x2});
                }
            }
        }
        if (tasks.empty()) continue;

        const size_t n_tasks = tasks.size();
        const int n_workers = std::max(1, std::min<int>(n_workers_cfg, static_cast<int>(n_tasks)));
        std::atomic<size_t> next_task{0};
        SharedOpBudget budget(global_ops.load(std::memory_order_relaxed), max_ops, n_workers);

        auto par_worker = [&]() {
            uint64_t l_ops = 0;
            WorkerCreditLease lease(budget);
            uint64_t local_canon_checks = 0;
            alignas(64) uint8_t cur_buf[kMaxN];
#if W17_HAS_METAL
            GpuBatchQueue gpu_q;
            void* gpu_q_ptr = nullptr;
            if (metal_guard.ctx != nullptr) {
                gpu_q.ctx = metal_guard.ctx;
                gpu_q.opts_p = &opts;
                gpu_q.fail_status_p = &fail_status;
                gpu_q.fail_wt_p = &fail_wt;
                gpu_q.stop_flag_p = &stop_flag;
                gpu_q.gpu_ops_p = gpu_ops_out;
                gpu_q.chunk_outer = (Q <= 9) ? 4096u : 2048u;
                gpu_q_ptr = &gpu_q;
            }
#else
            void* gpu_q_ptr = nullptr;
#endif
            int cur[kMaxN]{};
            int sub_buf[kMaxN]{};
            int img[kMaxN]{};
            int cached_x0 = -1, cached_x1 = -1;
            bool has_stab_x0 = false;
            std::vector<std::vector<uint16_t>> stab_to_x1;
            if (has_gp) stab_to_x1.resize(k_u);

            auto take_ops = [&](uint64_t need) -> bool {
                return lease.take_ops(need, opts, stop_flag, record_timeout);
            };
            auto check_tick = [&]() -> bool {
                l_ops = 0;
                lease.maybe_drain();
                if (deadline_expired(opts)) {
                    record_timeout();
                    return false;
                }
                return !stop_flag.load(std::memory_order_relaxed);
            };

            auto full_lex_smaller = [&](const std::vector<int>& pi) -> bool {
                for (int idx = 0; idx < w; ++idx) img[idx] = pi[cur[idx]];
                for (int i = 1; i < w; ++i) {
                    int key = img[i];
                    int j = i - 1;
                    while (j >= 0 && img[j] > key) {
                        img[j + 1] = img[j];
                        --j;
                    }
                    img[j + 1] = key;
                }
                for (int idx = 0; idx < w; ++idx) {
                    if (img[idx] < cur[idx]) return true;
                    if (img[idx] > cur[idx]) return false;
                }
                return false;
            };

            auto is_canon_fast = [&]() -> bool {
                if (!has_gp) return true;
                const int x0 = cur[0];
                const int x1 = cur[1];
                const auto& ns_x0 = nonstab_to[x0];
                for (int k = 1; k < w; ++k) {
                    const auto& glist = ns_x0[cur[k]];
                    for (uint16_t gi : glist) {
                        const auto& pi = Gp.elems[gi];
                        int m2 = k_u;
                        for (int idx = 0; idx < w; ++idx) {
                            if (idx == k) continue;
                            int v = pi[cur[idx]];
                            if (v < m2) m2 = v;
                        }
                        if (m2 < x1) return false;
                        if (m2 == x1 && full_lex_smaller(pi)) return false;
                    }
                }
                if (has_stab_x0) {
                    const int x2 = cur[2];
                    for (int k = 1; k < w; ++k) {
                        const auto& glist = stab_to_x1[cur[k]];
                        for (uint16_t gi : glist) {
                            const auto& pi = Gp.elems[gi];
                            int m3 = k_u;
                            for (int idx = 1; idx < w; ++idx) {
                                if (idx == k) continue;
                                int v = pi[cur[idx]];
                                if (v < m3) m3 = v;
                            }
                            if (m3 < x2) return false;
                            if (m3 == x2 && full_lex_smaller(pi)) return false;
                        }
                    }
                }
                return true;
            };

            auto emit_leaf = [&]() {
                lease.maybe_drain();
                if ((++local_canon_checks & 0xFFFFULL) == 0ULL && !check_deadline_now()) return;
                if (!is_canon_fast()) return;
                for (int wf = 0; wf <= delta_free && !stop_flag.load(std::memory_order_relaxed); ++wf) {
                    int w_eff = w + wf;
                    if (w_eff >= d_target) continue;
                    int need_other = d_target - w_eff;
                    for (const auto& fs : f_subsets[wf]) {
                        for (int j = 0; j < w; ++j) sub_buf[j] = cur[j];
                        for (size_t fi = 0; fi < fs.size(); ++fi) sub_buf[w + static_cast<int>(fi)] = fs[fi];
                        eval_one_sub(w_eff, need_other, sub_buf, l_ops, cur_buf, take_ops, check_tick, wf, gpu_q_ptr);
                        lease.maybe_drain();
                        if (stop_flag.load(std::memory_order_relaxed)) return;
                    }
                }
            };

            while (!stop_flag.load(std::memory_order_relaxed)) {
                lease.maybe_drain();
                size_t ti = next_task.fetch_add(1, std::memory_order_relaxed);
                if (ti >= n_tasks) break;
                const PrefixTask& tk = tasks[ti];
                const int x0 = tk.x0;
                const int x1 = tk.x1;
                if (has_gp && (x0 != cached_x0 || x1 != cached_x1)) {
                    cached_x0 = x0;
                    cached_x1 = x1;
                    has_stab_x0 = !stab_list[x0].empty();
                    if (has_stab_x0) {
                        for (int y = 0; y < k_u; ++y) stab_to_x1[y].clear();
                        for (uint16_t gi : stab_list[x0]) {
                            int y = inv_elems[gi][x1];
                            if (y >= x1) stab_to_x1[y].push_back(gi);
                        }
                    }
                }
                cur[0] = x0;
                cur[1] = x1;
                const int* smin = has_gp ? stab_min[x0].data() : nullptr;

                auto dfs_tail = [&](auto& self, int depth, int start) -> void {
                    if (stop_flag.load(std::memory_order_relaxed)) return;
                    lease.maybe_drain();
                    if (depth == w) {
                        emit_leaf();
                        return;
                    }
                    const int end = k_u - (w - depth);
                    for (int i = start; i <= end; ++i) {
                        if (stop_flag.load(std::memory_order_relaxed)) return;
                        if (has_gp && (orb_min[i] < x0 || smin[i] < x1)) continue;
                        cur[depth] = i;
                        self(self, depth + 1, i + 1);
                    }
                };

                if (tk.x2 >= 0) {
                    cur[2] = tk.x2;
                    dfs_tail(dfs_tail, 3, tk.x2 + 1);
                } else {
                    dfs_tail(dfs_tail, 2, x1 + 1);
                }
            }

#if W17_HAS_METAL
            if (gpu_q_ptr != nullptr) gpu_q.flush_all();
#endif
            lease.release_credit();
            if (lease.local_spent > 0) {
                global_ops.fetch_add(lease.local_spent, std::memory_order_relaxed);
            }
            if (deadline_expired(opts)) {
                record_timeout();
            }
        };

        if (n_workers == 1) {
            par_worker();
        } else {
            std::vector<std::thread> ths;
            ths.reserve(n_workers);
            for (int tw = 0; tw < n_workers; ++tw) ths.emplace_back(par_worker);
            for (auto& th : ths) th.join();
        }
    }
}

// Exact integer 2-transitive variance bound:
// Largest a in [0, t/2] such that (n-1)*(t - 2a)^2 >= t*(n - t).
static int compute_w_var_exact(int n, int d_target, int div) {
    int w_var = 0;
    for (int t = 1; t < d_target; ++t) {
        if (div > 1 && (t % div) != 0) continue;
        int64_t rhs = static_cast<int64_t>(t) * static_cast<int64_t>(n - t);
        int64_t nm1 = static_cast<int64_t>(n - 1);
        int best_a = 0;
        for (int a = 0; 2 * a <= t; ++a) {
            int64_t diff = static_cast<int64_t>(t - 2 * a);
            if (nm1 * diff * diff >= rhs) {
                best_a = a;
            }
        }
        if (best_a > w_var) w_var = best_a;
    }
    return w_var;
}

// Exact integer unconditional pigeonhole bound for two disjoint complementary
// information sets I_0, I_1: every nonzero codeword has weight divisible by div
// (2 if q == 2 else 1) and at least 1 on both I_0 and I_1.
static int compute_w_pigeonhole_exact(int d_target, int div) {
    if (d_target <= 1) return 0;
    int t_max = ((d_target - 1) / div) * div;
    return t_max / 2;
}

// ---------------------------------------------------------------------------
// Mode 1 & Mode 3: HERMITIAN_2TRANS_SYMBZ / HERMITIAN_2INF_SYMBZ
// ---------------------------------------------------------------------------

static int run_hermitian_symbz_core(
    bool is_2trans,
    bool is_v2,
    bool prime_frob,
    int p, int m, int n, int d_target, int has_swap, int n_trans, int n_stab, int stab_pt, int n_h, int n_aut,
    const RunOpts& opts
) {
    const char* mode_tag = is_2trans ? "HERMITIAN_2TRANS_SYMBZ" : "HERMITIAN_2INF_SYMBZ";
    const char* algo_tag = is_2trans ? "hermitian_2trans_symbz" : "hermitian_2inf_symbz";
    auto t0 = std::chrono::steady_clock::now();
    if (p < 2 || p > kMaxQ || m < 1 || m > 4 || n < 2 || n > kMaxN || (n & 1) != 0 || d_target < 1 || d_target > n / 2 + 1) {
        printf("FAIL INVALID header_bounds\n");
        return 2;
    }
    if ((has_swap != 0 && has_swap != 1) || n_h < 0 || n_h > 64 || n_aut < 0 || n_aut > 64) {
        printf("FAIL INVALID aut_counts\n");
        return 2;
    }
    if (is_2trans && (n_trans < 1 || n_trans > 64 || n_stab < 1 || n_stab > 64 || stab_pt < 0 || stab_pt >= n)) {
        printf("FAIL INVALID aut_counts\n");
        return 2;
    }
    int k = n / 2;
    Poly mod_poly(2 * m + 1);
    for (int i = 0; i <= 2 * m; ++i) {
        if (!(std::cin >> mod_poly[i])) {
            printf("FAIL INVALID eof_mod_poly\n");
            return 2;
        }
    }
    GF F;
    if (!F.init_fq2(p, m, mod_poly)) {
        printf("FAIL INVALID field_or_reducible_poly\n");
        return 2;
    }

    Mat H(k, std::vector<uint8_t>(n, 0));
    for (int r = 0; r < k; ++r) {
        for (int c = 0; c < n; ++c) {
            int v = 0;
            if (!(std::cin >> v) || v < 0 || v >= F.Q) {
                printf("FAIL INVALID bad_H_entry\n");
                return 2;
            }
            H[r][c] = static_cast<uint8_t>(v);
        }
    }

    std::vector<int> I0(k);
    std::vector<uint8_t> in_I0(n, 0);
    for (int i = 0; i < k; ++i) {
        if (!(std::cin >> I0[i]) || I0[i] < 0 || I0[i] >= n || in_I0[I0[i]]) {
            printf("FAIL INVALID bad_info_set_0\n");
            return 2;
        }
        in_I0[I0[i]] = 1;
    }
    std::vector<int> I1;
    I1.reserve(k);
    for (int j = 0; j < n; ++j) {
        if (!in_I0[j]) I1.push_back(j);
    }

    MonoAut swap_aut;
    if (has_swap) {
        if (!read_mono_aut(n, F, true, prime_frob, swap_aut)) {
            printf("FAIL INVALID bad_swap_aut\n");
            return 2;
        }
    }
    std::vector<MonoAut> trans_gens;
    std::vector<MonoAut> stab_gens;
    if (is_2trans) {
        trans_gens.resize(n_trans);
        for (int i = 0; i < n_trans; ++i) {
            if (!read_mono_aut(n, F, false, prime_frob, trans_gens[i])) {
                printf("FAIL INVALID bad_trans_gen\n");
                return 2;
            }
        }
        stab_gens.resize(n_stab);
        for (int i = 0; i < n_stab; ++i) {
            if (!read_mono_aut(n, F, false, prime_frob, stab_gens[i])) {
                printf("FAIL INVALID bad_stab_gen\n");
                return 2;
            }
        }
    }
    std::vector<MonoAut> h_gens(n_h);
    for (int i = 0; i < n_h; ++i) {
        if (!read_mono_aut(n, F, false, prime_frob, h_gens[i])) {
            printf("FAIL INVALID bad_h_gen\n");
            return 2;
        }
    }
    std::vector<MonoAut> extra_aut_gens(n_aut);
    if (is_v2) {
        for (int i = 0; i < n_aut; ++i) {
            if (!read_mono_aut(n, F, true, prime_frob, extra_aut_gens[i])) {
                printf("FAIL INVALID bad_aut_gen\n");
                return 2;
            }
        }
        std::string extra_tok;
        if (std::cin >> extra_tok) {
            printf("FAIL INVALID extra_stdin_tokens\n");
            return 2;
        }
    }

    // 1. Verify rank(H) == k and exact Hermitian self-orthogonality H * H^dagger == 0
    std::vector<int> id_ord(n);
    for (int c = 0; c < n; ++c) id_ord[c] = c;
    Mat H_rref = H;
    std::vector<int> H_pivs;
    if (rref_ordered(F, H_rref, k, n, id_ord, H_pivs) != k) {
        printf("FAIL INVALID rank_H_deficient\n");
        return 2;
    }
    for (int a = 0; a < k; ++a) {
        for (int b = a; b < k; ++b) {
            uint8_t acc = 0;
            for (int c = 0; c < n; ++c) {
                if (H[a][c] && H[b][c]) {
                    acc = F.add[acc][F.mul[H[a][c]][F.conj[H[b][c]]]];
                }
            }
            if (acc != 0) {
                printf("FAIL INVALID not_hermitian_so row=%d,%d\n", a, b);
                return 2;
            }
        }
    }

    // 2. Verify full rank on both I0 and I1, and build systematic G0 (and G1 if !has_swap)
    std::vector<int> ord0;
    ord0.reserve(n);
    for (int c : I0) ord0.push_back(c);
    for (int c : I1) ord0.push_back(c);
    Mat G0 = H;
    std::vector<int> piv0;
    if (rref_ordered(F, G0, k, n, ord0, piv0) != k) {
        printf("FAIL INVALID I0_rank_fail\n");
        return 2;
    }
    for (int i = 0; i < k; ++i) {
        if (piv0[i] != I0[i]) {
            printf("FAIL INVALID I0_not_full_rank\n");
            return 2;
        }
    }

    std::vector<int> ord1;
    ord1.reserve(n);
    for (int c : I1) ord1.push_back(c);
    for (int c : I0) ord1.push_back(c);
    Mat G1 = H;
    std::vector<int> piv1;
    if (rref_ordered(F, G1, k, n, ord1, piv1) != k) {
        printf("FAIL INVALID I1_rank_fail\n");
        return 2;
    }
    for (int i = 0; i < k; ++i) {
        if (piv1[i] != I1[i]) {
            printf("FAIL INVALID I1_not_full_rank\n");
            return 2;
        }
    }

    // 3. If 2-transitive mode, independently verify 2-transitivity of G = <trans_gens, stab_gens> <= Aut(C)
    if (is_2trans) {
        std::vector<std::vector<int>> all_trans_perms;
        for (const auto& g : trans_gens) {
            if (!preserves_code(F, H, H_rref, H_pivs, n, g)) {
                printf("FAIL INVALID trans_gen_not_preserving_C\n");
                return 2;
            }
            all_trans_perms.push_back(g.perm);
        }
        std::vector<std::vector<int>> stab_perms;
        for (const auto& g : stab_gens) {
            if (g.perm[stab_pt] != stab_pt) {
                printf("FAIL INVALID stab_gen_moves_stab_pt\n");
                return 2;
            }
            if (!preserves_code(F, H, H_rref, H_pivs, n, g)) {
                printf("FAIL INVALID stab_gen_not_preserving_C\n");
                return 2;
            }
            stab_perms.push_back(g.perm);
            all_trans_perms.push_back(g.perm);
        }
        std::vector<uint8_t> all_pts(n, 1);
        if (!is_transitive_on(n, all_trans_perms, all_pts, stab_pt)) {
            printf("FAIL INVALID G_not_transitive\n");
            return 2;
        }
        std::vector<uint8_t> non_stab(n, 1);
        non_stab[stab_pt] = 0;
        int first_other = (stab_pt == 0) ? 1 : 0;
        if (!is_transitive_on(n, stab_perms, non_stab, first_other)) {
            printf("FAIL INVALID G_stab_not_transitive\n");
            return 2;
        }
    }

    // 4. Verify swap_aut if provided
    if (has_swap) {
        for (int c : I0) {
            if (in_I0[swap_aut.perm[c]]) {
                printf("FAIL INVALID swap_aut_does_not_swap_I0_I1\n");
                return 2;
            }
        }
        if (!preserves_code(F, H, H_rref, H_pivs, n, swap_aut)) {
            printf("FAIL INVALID swap_aut_not_preserving_C\n");
            return 2;
        }
    }

    // 5. Verify h_gens stabilize I0 (hence also I1) and preserve C, then close H_perm0 and H_perm1
    std::vector<int> pos_in_I0(n, -1);
    for (int i = 0; i < k; ++i) pos_in_I0[I0[i]] = i;
    std::vector<int> pos_in_I1(n, -1);
    for (int i = 0; i < k; ++i) pos_in_I1[I1[i]] = i;
    std::vector<std::vector<int>> h_local_gens_0;
    std::vector<std::vector<int>> h_local_gens_1;
    for (const auto& g : h_gens) {
        if (!preserves_code(F, H, H_rref, H_pivs, n, g)) {
            printf("FAIL INVALID h_gen_not_preserving_C\n");
            return 2;
        }
        std::vector<int> lp0(k);
        for (int i = 0; i < k; ++i) {
            int dest = g.perm[I0[i]];
            if (pos_in_I0[dest] < 0) {
                printf("FAIL INVALID h_gen_does_not_stabilize_I0\n");
                return 2;
            }
            lp0[i] = pos_in_I0[dest];
        }
        h_local_gens_0.push_back(std::move(lp0));
        std::vector<int> lp1(k);
        for (int i = 0; i < k; ++i) {
            int dest = g.perm[I1[i]];
            if (pos_in_I1[dest] < 0) {
                printf("FAIL INVALID h_gen_does_not_stabilize_I1\n");
                return 2;
            }
            lp1[i] = pos_in_I1[dest];
        }
        h_local_gens_1.push_back(std::move(lp1));
    }
    PermGroup H_perm0, H_perm1;
    bool group_timed_out = false;
    if (is_v2 && n_aut > 0) {
        std::vector<std::vector<int>> all_aut_perms;
        for (const auto& g : h_gens) all_aut_perms.push_back(g.perm);
        for (const auto& g : extra_aut_gens) {
            if (deadline_expired(opts)) {
                double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                printf("FAIL TIMEOUT sec=%.4f ops=0 algo=%s\n", sec, algo_tag);
                return 3;
            }
            if (!preserves_hermitian_norm(F, n, g)) {
                printf("FAIL INVALID aut_gen_not_hermitian_isometry\n");
                return 2;
            }
            if (!preserves_code(F, H, H_rref, H_pivs, n, g)) {
                printf("FAIL INVALID aut_gen_not_preserving_C\n");
                return 2;
            }
            all_aut_perms.push_back(g.perm);
        }
        PermGroup G_extra;
        if (!G_extra.build_strict(n, all_aut_perms, kMaxAutGroupV2, &opts, &group_timed_out)) {
            if (group_timed_out) {
                double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                printf("FAIL TIMEOUT sec=%.4f ops=0 algo=%s\n", sec, algo_tag);
                return 3;
            }
            printf("FAIL INVALID aut_group_too_large\n");
            return 2;
        }
        std::vector<std::vector<int>> extra_h0, extra_h1;
        for (const auto& gp : G_extra.elems) {
            if (deadline_expired(opts)) {
                double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                printf("FAIL TIMEOUT sec=%.4f ops=0 algo=%s\n", sec, algo_tag);
                return 3;
            }
            bool stab0 = true;
            bool swaps01 = true;
            for (int c : I0) {
                if (pos_in_I0[gp[c]] < 0) stab0 = false;
                if (pos_in_I1[gp[c]] < 0) swaps01 = false;
            }
            if (swaps01) has_swap = 1;
            if (stab0) {
                std::vector<int> lp0(k), lp1(k);
                for (int i = 0; i < k; ++i) {
                    lp0[i] = pos_in_I0[gp[I0[i]]];
                    lp1[i] = pos_in_I1[gp[I1[i]]];
                }
                extra_h0.push_back(std::move(lp0));
                extra_h1.push_back(std::move(lp1));
            }
        }
        if (!extend_subgroup_capped(H_perm0, k, h_local_gens_0, extra_h0, kMaxHGroup, &opts, &group_timed_out) ||
            !extend_subgroup_capped(H_perm1, k, h_local_gens_1, extra_h1, kMaxHGroup, &opts, &group_timed_out)) {
            double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
            printf("FAIL TIMEOUT sec=%.4f ops=0 algo=%s\n", sec, algo_tag);
            return 3;
        }
    } else {
        if (!H_perm0.build(k, h_local_gens_0, kMaxHGroup, &opts, &group_timed_out) ||
            !H_perm1.build(k, h_local_gens_1, kMaxHGroup, &opts, &group_timed_out)) {
            double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
            printf("FAIL TIMEOUT sec=%.4f ops=0 algo=%s\n", sec, algo_tag);
            return 3;
        }
    }

    if (deadline_expired(opts)) {
        double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        printf("FAIL TIMEOUT sec=%.4f ops=0 algo=%s\n", sec, algo_tag);
        return 3;
    }

    const int div = (F.q == 2) ? 2 : 1;
    const int w_var = is_2trans ? compute_w_var_exact(n, d_target, div)
                                : compute_w_pigeonhole_exact(d_target, div);
    if (w_var <= 0) {
        if (deadline_expired(opts)) {
            double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
            printf("FAIL TIMEOUT sec=%.4f ops=0 algo=%s\n", sec, algo_tag);
            return 3;
        }
        double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        if (is_2trans) {
            printf("%s %s d=%d pure_to=%d w_var=0 h_ord=%zu ops=0 sec=%.4f\n", opts.receipt().c_str(),
                   mode_tag, d_target, d_target, H_perm0.elems.size(), sec);
        } else {
            printf("%s %s d=%d pure_to=%d w_max=0 h0_ord=%zu h1_ord=%zu swap=%d ops=0 sec=%.4f\n", opts.receipt().c_str(),
                   mode_tag, d_target, d_target, H_perm0.elems.size(), H_perm1.elems.size(), has_swap, sec);
        }
        return 0;
    }

    std::atomic<uint64_t> global_ops{0};
    std::atomic<uint64_t> gpu_ops{0};
    std::atomic<int> fail_status{0};  // 1 = LOW_WEIGHT, 2 = METAL_ERROR, 3 = TIMEOUT, 4 = OP_LIMIT
    std::atomic<int> fail_wt{d_target};
    std::atomic<bool> stop_flag{false};

    check_systematic_block(
        F, G0, I1, H_perm0, k, k, w_var, d_target, opts,
        global_ops, fail_status, fail_wt, stop_flag, 0, &gpu_ops
    );
    if (!has_swap && !stop_flag.load(std::memory_order_relaxed)) {
        check_systematic_block(
            F, G1, I0, H_perm1, k, k, w_var, d_target, opts,
            global_ops, fail_status, fail_wt, stop_flag, 0, &gpu_ops
        );
    }

    int st = fail_status.load(std::memory_order_relaxed);
    if (st == 2) {
        printf("FAIL INVALID metal_exec_error\n");
        return 2;
    }
    if (st == 1) {
        printf("FAIL LOW_WEIGHT wt=%d algo=%s\n", fail_wt.load(std::memory_order_relaxed), algo_tag);
        return 1;
    }
    if (st == 3 || deadline_expired(opts)) {
        double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        printf("FAIL TIMEOUT sec=%.4f ops=%llu algo=%s\n",
               sec, static_cast<unsigned long long>(global_ops.load()), algo_tag);
        return 3;
    }
    if (st == 4 || global_ops.load(std::memory_order_relaxed) > opts.max_ops) {
        printf("FAIL OP_LIMIT ops=%llu limit=%llu algo=%s\n",
               static_cast<unsigned long long>(global_ops.load()), static_cast<unsigned long long>(opts.max_ops), algo_tag);
        return 4;
    }
    double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    char gpu_sfx[64]{};
    if (opts.use_gpu) {
        std::snprintf(gpu_sfx, sizeof(gpu_sfx), " gpu_ops=%llu", static_cast<unsigned long long>(gpu_ops.load()));
    }
    if (is_2trans) {
        printf("%s %s d=%d pure_to=%d w_var=%d h_ord=%zu swap=%d ops=%llu sec=%.4f%s\n", opts.receipt().c_str(),
               mode_tag, d_target, d_target, w_var, H_perm0.elems.size(), has_swap,
               static_cast<unsigned long long>(global_ops.load()), sec, gpu_sfx);
    } else {
        printf("%s %s d=%d pure_to=%d w_max=%d h0_ord=%zu h1_ord=%zu swap=%d ops=%llu sec=%.4f%s\n", opts.receipt().c_str(),
               mode_tag, d_target, d_target, w_var, H_perm0.elems.size(), H_perm1.elems.size(), has_swap,
               static_cast<unsigned long long>(global_ops.load()), sec, gpu_sfx);
    }
    return 0;
}

// ---------------------------------------------------------------------------
// Shared Exact Hermitian Congruence & Linear Orbit-BZ Helpers
// ---------------------------------------------------------------------------

static uint8_t hdot_vec(const GF& F, const std::vector<uint8_t>& u, const std::vector<uint8_t>& v) {
    uint8_t acc = 0;
    const size_t n = u.size();
    for (size_t c = 0; c < n; ++c) {
        if (u[c] && v[c]) {
            acc = F.add[acc][F.mul[u[c]][F.conj[v[c]]]];
        }
    }
    return acc;
}

// Construct invertible e x e matrix P over F_{q^2} such that P * G * P^dagger == target_diag * I_e,
// and independently self-verify rank(P) == e and P * G * P^dagger == target_diag * I_e.
static bool herm_congruence(const GF& F, const Mat& G, int e, uint8_t target_diag, Mat& P_out) {
    if (e < 1 || static_cast<int>(G.size()) != e) return false;
    if (target_diag == 0 || F.conj[target_diag] != target_diag) return false;
    for (int i = 0; i < e; ++i) {
        if (static_cast<int>(G[i].size()) != e) return false;
        for (int j = 0; j < e; ++j) {
            if (G[i][j] != F.conj[G[j][i]]) return false;
        }
    }
    std::vector<int> id_ord(e);
    for (int i = 0; i < e; ++i) id_ord[i] = i;
    Mat G_tmp = G;
    std::vector<int> pivs;
    if (rref_ordered(F, G_tmp, e, e, id_ord, pivs) != e) return false;

    uint8_t norm_root[kMaxQ]{};
    for (int x = 1; x < F.Q; ++x) {
        uint8_t nu = F.mul[x][F.conj[x]];
        if (norm_root[nu] == 0) norm_root[nu] = static_cast<uint8_t>(x);
    }
    if (norm_root[target_diag] == 0) return false;

    auto form_val = [&](const std::vector<uint8_t>& u, const std::vector<uint8_t>& v) -> uint8_t {
        uint8_t acc2 = 0;
        for (int i = 0; i < e; ++i) {
            if (!u[i]) continue;
            uint8_t gvi = 0;
            for (int j = 0; j < e; ++j) {
                if (G[i][j] && v[j]) {
                    gvi = F.add[gvi][F.mul[G[i][j]][F.conj[v[j]]]];
                }
            }
            if (gvi) acc2 = F.add[acc2][F.mul[u[i]][gvi]];
        }
        return acc2;
    };

    auto scale_to_target = [&](const std::vector<uint8_t>& vec, uint8_t cur_val, std::vector<uint8_t>& out) -> bool {
        if (cur_val == 0) return false;
        uint8_t ratio = F.mul[target_diag][F.inv[cur_val]];
        uint8_t alpha = norm_root[ratio];
        if (alpha == 0) return false;
        out.resize(e);
        for (int t = 0; t < e; ++t) out[t] = F.mul[alpha][vec[t]];
        return true;
    };

    Mat rem(e, std::vector<uint8_t>(e, 0));
    for (int i = 0; i < e; ++i) rem[i][i] = 1;
    P_out.clear();
    P_out.reserve(e);
    const uint8_t inv_tgt = F.inv[target_diag];

    for (int step = 0; step < e; ++step) {
        const int m_rem = static_cast<int>(rem.size());
        std::vector<uint8_t> chosen;
        int drop_idx = -1;
        for (int i = 0; i < m_rem; ++i) {
            uint8_t fv = form_val(rem[i], rem[i]);
            if (fv != 0) {
                if (!scale_to_target(rem[i], fv, chosen)) return false;
                drop_idx = i;
                break;
            }
        }
        if (drop_idx < 0) {
            const auto& u = rem[0];
            for (int j0 = 1; j0 < m_rem && drop_idx < 0; ++j0) {
                if (form_val(u, rem[j0]) == 0) continue;
                std::vector<uint8_t> cand(e, 0);
                for (int a = 1; a < F.Q; ++a) {
                    for (int t = 0; t < e; ++t) {
                        cand[t] = F.add[F.mul[a][u[t]]][rem[j0][t]];
                    }
                    uint8_t fc = form_val(cand, cand);
                    if (fc != 0) {
                        if (!scale_to_target(cand, fc, chosen)) return false;
                        drop_idx = j0;
                        break;
                    }
                }
            }
        }
        if (drop_idx < 0) return false;
        P_out.push_back(chosen);

        Mat new_rem;
        new_rem.reserve(m_rem - 1);
        for (int j = 0; j < m_rem; ++j) {
            if (j == drop_idx) continue;
            uint8_t coeff = F.mul[form_val(rem[j], chosen)][inv_tgt];
            std::vector<uint8_t> pv(e, 0);
            for (int t = 0; t < e; ++t) {
                pv[t] = F.sub[rem[j][t]][F.mul[coeff][chosen[t]]];
            }
            new_rem.push_back(std::move(pv));
        }
        rem = std::move(new_rem);
    }

    // Independent self-verification: rank(P) == e and P * G * P^dagger == target_diag * I_e
    if (static_cast<int>(P_out.size()) != e) return false;
    Mat P_tmp = P_out;
    if (rref_ordered(F, P_tmp, e, e, id_ord, pivs) != e) return false;
    Mat PG(e, std::vector<uint8_t>(e, 0));
    for (int i = 0; i < e; ++i) {
        for (int k = 0; k < e; ++k) {
            uint8_t acc = 0;
            for (int j = 0; j < e; ++j) {
                if (P_out[i][j] && G[j][k]) {
                    acc = F.add[acc][F.mul[P_out[i][j]][G[j][k]]];
                }
            }
            PG[i][k] = acc;
        }
    }
    for (int i = 0; i < e; ++i) {
        for (int l = 0; l < e; ++l) {
            uint8_t acc = 0;
            for (int k = 0; k < e; ++k) {
                if (PG[i][k] && P_out[l][k]) {
                    acc = F.add[acc][F.mul[PG[i][k]][F.conj[P_out[l][k]]]];
                }
            }
            uint8_t exp = (i == l) ? target_diag : 0;
            if (acc != exp) return false;
        }
    }
    return true;
}

struct LinearOrbitCert {
    int n_info = 0;
    int n_cover = 0;
    int n_aut = 0;
    std::vector<MonoAut> cover_gens;
    std::vector<MonoAut> aut_gens;
    std::vector<std::vector<int>> info_sets;
    std::vector<std::vector<int>> free_cols;
    std::vector<std::vector<int>> other_sets;
    std::vector<std::vector<MonoAut>> stab_gens;
};

static bool read_linear_orbit_cert(
    int n, int k_dual, int r_H, const GF& F, int n_info, int n_cover, bool is_v2, bool prime_frob,
    LinearOrbitCert& cert, const char*& err_tag
) {
    if (n_info < 1 || n_info > 16 || n_cover < 0 || n_cover > 64) {
        err_tag = "orbit_counts";
        return false;
    }
    cert.n_info = n_info;
    cert.n_cover = n_cover;
    cert.n_aut = 0;
    cert.cover_gens.assign(n_cover, MonoAut{});
    for (int i = 0; i < n_cover; ++i) {
        if (!read_mono_aut(n, F, true, prime_frob, cert.cover_gens[i])) {
            err_tag = "bad_cover_gen";
            return false;
        }
    }
    cert.aut_gens.clear();
    if (is_v2) {
        int n_aut = 0;
        if (!(std::cin >> n_aut) || n_aut < 0 || n_aut > 64) {
            err_tag = "bad_aut_count";
            return false;
        }
        cert.n_aut = n_aut;
        cert.aut_gens.assign(n_aut, MonoAut{});
        for (int i = 0; i < n_aut; ++i) {
            if (!read_mono_aut(n, F, true, prime_frob, cert.aut_gens[i])) {
                err_tag = "bad_aut_gen";
                return false;
            }
        }
    }
    cert.info_sets.assign(n_info, std::vector<int>(k_dual, 0));
    cert.free_cols.assign(n_info, std::vector<int>{});
    cert.other_sets.assign(n_info, std::vector<int>{});
    cert.stab_gens.assign(n_info, std::vector<MonoAut>{});
    for (int t = 0; t < n_info; ++t) {
        std::vector<uint8_t> in_It(n, 0);
        for (int i = 0; i < k_dual; ++i) {
            int col = 0;
            if (!(std::cin >> col) || col < 0 || col >= n || in_It[col]) {
                err_tag = "bad_info_set";
                return false;
            }
            cert.info_sets[t][i] = col;
            in_It[col] = 1;
        }
        cert.other_sets[t].reserve(r_H);
        for (int c = 0; c < n; ++c) {
            if (!in_It[c]) cert.other_sets[t].push_back(c);
        }
        if (is_v2) {
            int n_fr = 0;
            if (!(std::cin >> n_fr) || n_fr < 0 || n_fr > 2 || n_fr >= k_dual) {
                err_tag = "bad_free_count";
                return false;
            }
            cert.free_cols[t].resize(n_fr);
            std::vector<uint8_t> seen_fr(n, 0);
            for (int fi = 0; fi < n_fr; ++fi) {
                int fcol = 0;
                if (!(std::cin >> fcol) || fcol < 0 || fcol >= n || !in_It[fcol] || seen_fr[fcol]) {
                    err_tag = "bad_free_col";
                    return false;
                }
                seen_fr[fcol] = 1;
                cert.free_cols[t][fi] = fcol;
            }
        }
        int n_st = 0;
        if (!(std::cin >> n_st) || n_st < 0 || n_st > 64) {
            err_tag = "bad_stab_count";
            return false;
        }
        cert.stab_gens[t].resize(n_st);
        for (int si = 0; si < n_st; ++si) {
            if (!read_mono_aut(n, F, true, prime_frob, cert.stab_gens[t][si])) {
                err_tag = "bad_stab_gen";
                return false;
            }
        }
    }
    return true;
}

struct LinearOrbitResult {
    int status = 0;  // 0=PASS, 1=LOW_WEIGHT, 2=INVALID, 3=TIMEOUT, 4=OP_LIMIT
    int w_max = 0;
    uint64_t m_max = 0;
    size_t a_ord = 1;
    int fail_wt = 0;
    const char* err_tag = "";
    uint64_t gpu_ops = 0;
};

static LinearOrbitResult verify_linear_orbit_bz(
    const GF& F,
    int n,
    const Mat& H,
    int d_target,
    const LinearOrbitCert& cert,
    int div,
    bool require_herm_isometry,
    bool require_herm_so_code,
    const RunOpts& opts,
    std::atomic<uint64_t>& global_ops
) {
    LinearOrbitResult res;
    const int r_H = static_cast<int>(H.size());
    if (n < 1 || n > kMaxN || r_H < 0 || r_H >= n || d_target < 1 || d_target > r_H + 1 || div < 1) {
        res.status = 2;
        res.err_tag = "linear_bounds";
        return res;
    }
    const int k_dual = n - r_H;
    std::vector<int> id_ord(n);
    for (int c = 0; c < n; ++c) id_ord[c] = c;

    // 1. Construct exact dual basis G_dual (k_dual x n) of D = ker(H^*)
    Mat G_dual(k_dual, std::vector<uint8_t>(n, 0));
    Mat H_rref;
    std::vector<int> H_pivs;
    Mat H_conj;
    if (r_H == 0) {
        for (int i = 0; i < n; ++i) G_dual[i][i] = 1;
    } else {
        H_rref = H;
        if (rref_ordered(F, H_rref, r_H, n, id_ord, H_pivs) != r_H) {
            res.status = 2;
            res.err_tag = "rank_H_deficient";
            return res;
        }
        H_conj.assign(r_H, std::vector<uint8_t>(n, 0));
        for (int r = 0; r < r_H; ++r) {
            for (int c = 0; c < n; ++c) H_conj[r][c] = F.conj[H[r][c]];
        }
        Mat Hc_rref = H_conj;
        std::vector<int> Hc_pivs;
        if (rref_ordered(F, Hc_rref, r_H, n, id_ord, Hc_pivs) != r_H) {
            res.status = 2;
            res.err_tag = "rank_Hconj_deficient";
            return res;
        }
        std::vector<uint8_t> is_hc_piv(n, 0);
        for (int pc : Hc_pivs) is_hc_piv[pc] = 1;
        std::vector<int> free_c;
        free_c.reserve(k_dual);
        for (int c = 0; c < n; ++c) {
            if (!is_hc_piv[c]) free_c.push_back(c);
        }
        for (int i = 0; i < k_dual; ++i) {
            int fc = free_c[i];
            G_dual[i][fc] = 1;
            for (int r = 0; r < r_H; ++r) {
                G_dual[i][Hc_pivs[r]] = F.neg[Hc_rref[r][fc]];
            }
        }
        for (int a = 0; a < r_H; ++a) {
            for (int b = 0; b < k_dual; ++b) {
                uint8_t acc = 0;
                for (int c = 0; c < n; ++c) {
                    if (H_conj[a][c] && G_dual[b][c]) {
                        acc = F.add[acc][F.mul[H_conj[a][c]][G_dual[b][c]]];
                    }
                }
                if (acc != 0) {
                    res.status = 2;
                    res.err_tag = "dual_basis_orth_fail";
                    return res;
                }
            }
        }
    }
    Mat Gd_rref = G_dual;
    std::vector<int> Gd_pivs;
    if (rref_ordered(F, Gd_rref, k_dual, n, id_ord, Gd_pivs) != k_dual) {
        res.status = 2;
        res.err_tag = "dual_basis_rank_fail";
        return res;
    }

    // 2. Verify cover_gens and aut_gens preserve D (and Hermitian isometry / C for aut_gens) and strictly close A_perm <= Sym(n)
    std::vector<std::vector<int>> cover_perms;
    cover_perms.reserve(static_cast<size_t>(cert.n_cover + cert.n_aut));
    for (const auto& g : cert.cover_gens) {
        if (!preserves_code(F, G_dual, Gd_rref, Gd_pivs, n, g)) {
            res.status = 2;
            res.err_tag = "cover_gen_not_preserving_D";
            return res;
        }
        cover_perms.push_back(g.perm);
    }
    for (const auto& g : cert.aut_gens) {
        if (require_herm_isometry && !preserves_hermitian_norm(F, n, g)) {
            res.status = 2;
            res.err_tag = "aut_gen_not_hermitian_isometry";
            return res;
        }
        if (!preserves_dual_nullspace(F, H_conj, G_dual, n, g) ||
            !preserves_code(F, G_dual, Gd_rref, Gd_pivs, n, g)) {
            res.status = 2;
            res.err_tag = "aut_gen_not_preserving_D";
            return res;
        }
        if (require_herm_so_code && r_H > 0 && !preserves_code(F, H, H_rref, H_pivs, n, g)) {
            res.status = 2;
            res.err_tag = "aut_gen_not_preserving_C";
            return res;
        }
        cover_perms.push_back(g.perm);
    }
    PermGroup A_perm;
    const int aut_cap = cert.aut_gens.empty() ? kMaxAutGroup : kMaxAutGroupV2;
    bool a_timed_out = false;
    if (!A_perm.build_strict(n, cover_perms, aut_cap, &opts, &a_timed_out)) {
        if (a_timed_out) {
            res.status = 3;
            return res;
        }
        res.status = 2;
        res.err_tag = "cover_group_too_large";
        return res;
    }

    // 3. Verify each I_t = U_t u F_t has full rank k_dual on D, build systematic G_t ordered [U_t | F_t | other_t],
    //    and extract exact full stabilizer H_perm_t = <stab_gens[t], Stab_{A_perm}(U_t)> on U_t.
    std::vector<Mat> G_sys_list(cert.n_info);
    std::vector<std::vector<int>> U_sets(cert.n_info);
    std::vector<int> delta_list(cert.n_info, 0);
    std::vector<PermGroup> H_perm_list(cert.n_info);
    bool any_delta_free = false;
    int max_k_u = 0;

    for (int t = 0; t < cert.n_info; ++t) {
        const auto& Ft = cert.free_cols[t];
        const int delta_t = static_cast<int>(Ft.size());
        delta_list[t] = delta_t;
        if (delta_t > 0) any_delta_free = true;
        std::vector<uint8_t> in_Ft(n, 0);
        for (int fc : Ft) in_Ft[fc] = 1;
        std::vector<int> Ut;
        Ut.reserve(k_dual - delta_t);
        for (int c : cert.info_sets[t]) {
            if (!in_Ft[c]) Ut.push_back(c);
        }
        const int k_u = static_cast<int>(Ut.size());
        if (k_u != k_dual - delta_t || k_u < 1) {
            res.status = 2;
            res.err_tag = "bad_free_partition";
            return res;
        }
        if (k_u > max_k_u) max_k_u = k_u;
        U_sets[t] = Ut;

        std::vector<int> ord_t;
        ord_t.reserve(n);
        for (int c : Ut) ord_t.push_back(c);
        for (int c : Ft) ord_t.push_back(c);
        for (int c : cert.other_sets[t]) ord_t.push_back(c);
        Mat Gt = G_dual;
        std::vector<int> piv_t;
        if (rref_ordered(F, Gt, k_dual, n, ord_t, piv_t) != k_dual) {
            res.status = 2;
            res.err_tag = "info_set_rank_fail";
            return res;
        }
        for (int i = 0; i < k_dual; ++i) {
            if (piv_t[i] != ord_t[i]) {
                res.status = 2;
                res.err_tag = "info_set_not_full_rank";
                return res;
            }
        }
        G_sys_list[t] = std::move(Gt);

        std::vector<int> pos_in_Ut(n, -1);
        for (int i = 0; i < k_u; ++i) pos_in_Ut[Ut[i]] = i;
        std::vector<std::vector<int>> loc_gens;
        loc_gens.reserve(cert.stab_gens[t].size());
        for (const auto& g : cert.stab_gens[t]) {
            if (!preserves_code(F, G_dual, Gd_rref, Gd_pivs, n, g)) {
                res.status = 2;
                res.err_tag = "stab_gen_not_preserving_D";
                return res;
            }
            std::vector<int> lp(k_u);
            for (int i = 0; i < k_u; ++i) {
                int dest = g.perm[Ut[i]];
                if (pos_in_Ut[dest] < 0) {
                    res.status = 2;
                    res.err_tag = "stab_gen_does_not_stabilize_It";
                    return res;
                }
                lp[i] = pos_in_Ut[dest];
            }
            loc_gens.push_back(std::move(lp));
        }
        // Automatically extract every verified element of A_perm that stabilizes U_t setwise
        std::vector<std::vector<int>> extra_stab;
        if (!cert.aut_gens.empty()) {
            for (size_t ai = 1; ai < A_perm.elems.size(); ++ai) {
                const auto& ap = A_perm.elems[ai];
                bool stabilizes = true;
                for (int i = 0; i < k_u; ++i) {
                    if (pos_in_Ut[ap[Ut[i]]] < 0) {
                        stabilizes = false;
                        break;
                    }
                }
                if (stabilizes) {
                    std::vector<int> lp(k_u);
                    for (int i = 0; i < k_u; ++i) lp[i] = pos_in_Ut[ap[Ut[i]]];
                    extra_stab.push_back(std::move(lp));
                }
            }
        }
        bool h_timed_out = false;
        if (!extend_subgroup_capped(H_perm_list[t], k_u, loc_gens, extra_stab, kMaxHGroup, &opts, &h_timed_out)) {
            res.status = 3;
            return res;
        }
    }

    if (deadline_expired(opts)) {
        res.status = 3;
        return res;
    }

    // 4. Compute exact integer orbit-coverage pigeonhole depth w_max over {a(U_t)}
    std::vector<uint64_t> cov(n, 0);
    for (int t = 0; t < cert.n_info; ++t) {
        for (size_t ai = 0; ai < A_perm.elems.size(); ++ai) {
            if ((ai & 255ULL) == 0ULL && deadline_expired(opts)) {
                res.status = 3;
                return res;
            }
            const auto& a = A_perm.elems[ai];
            for (int col : U_sets[t]) {
                ++cov[a[col]];
            }
        }
    }
    uint64_t m_max = 0;
    for (int c = 0; c < n; ++c) {
        if (cov[c] > m_max) m_max = cov[c];
    }
    const uint64_t denom = static_cast<uint64_t>(cert.n_info) * static_cast<uint64_t>(A_perm.elems.size());
    const uint64_t t_max = static_cast<uint64_t>(((d_target - 1) / div) * div);
    int w_max = static_cast<int>((m_max * t_max) / denom);
    if (w_max > max_k_u) w_max = max_k_u;

    res.w_max = w_max;
    res.m_max = m_max;
    res.a_ord = A_perm.elems.size();

    // 5. Deduplicate A_perm-equivalent U_t blocks (sound: g(U_s) == U_t with g in A_perm <= Aut(D))
    std::vector<uint8_t> skip_block(cert.n_info, 0);
    if (cert.n_info > 1 && A_perm.elems.size() > 1) {
        std::unordered_set<std::string> covered_u;
        auto pack_sorted_u = [&](const std::vector<int>& u_vec) -> std::string {
            std::vector<int> s = u_vec;
            std::sort(s.begin(), s.end());
            std::string key(s.size(), '\0');
            for (size_t i = 0; i < s.size(); ++i) key[i] = static_cast<char>(s[i]);
            return key;
        };
        for (int t = 0; t < cert.n_info; ++t) {
            std::string kt = pack_sorted_u(U_sets[t]);
            if (covered_u.find(kt) != covered_u.end()) {
                skip_block[t] = 1;
                continue;
            }
            std::vector<int> img_u(U_sets[t].size());
            for (size_t ai = 0; ai < A_perm.elems.size(); ++ai) {
                if ((ai & 255ULL) == 0ULL && deadline_expired(opts)) {
                    res.status = 3;
                    return res;
                }
                const auto& a = A_perm.elems[ai];
                for (size_t i = 0; i < U_sets[t].size(); ++i) img_u[i] = a[U_sets[t][i]];
                covered_u.insert(pack_sorted_u(img_u));
            }
        }
    }

    if (w_max > 0 || any_delta_free) {
        if (global_ops.load(std::memory_order_relaxed) >= opts.max_ops) {
            res.status = 4;
            return res;
        }
        if (opts.has_deadline && std::chrono::steady_clock::now() >= opts.deadline_tp) {
            res.status = 3;
            return res;
        }
        std::atomic<int> fail_status{0};
        std::atomic<int> fail_wt{d_target};
        std::atomic<bool> stop_flag{false};
        std::atomic<uint64_t> gpu_ops_local{0};
        for (int t = 0; t < cert.n_info && !stop_flag.load(std::memory_order_relaxed); ++t) {
            if (skip_block[t]) continue;
            check_systematic_block(
                F, G_sys_list[t], cert.other_sets[t], H_perm_list[t],
                k_dual, r_H, w_max, d_target, opts,
                global_ops, fail_status, fail_wt, stop_flag, delta_list[t], &gpu_ops_local
            );
        }
        res.gpu_ops = gpu_ops_local.load(std::memory_order_relaxed);
        int st = fail_status.load(std::memory_order_relaxed);
        if (st == 2) {
            res.status = 2;
            res.err_tag = "metal_exec_error";
            return res;
        }
        if (st == 1) {
            res.status = 1;
            res.fail_wt = fail_wt.load(std::memory_order_relaxed);
            return res;
        }
        if (st == 3) {
            res.status = 3;
            return res;
        }
        if (st == 4 || global_ops.load(std::memory_order_relaxed) > opts.max_ops) {
            res.status = 4;
            return res;
        }
    }
    if (deadline_expired(opts)) {
        res.status = 3;
        return res;
    }
    res.status = 0;
    return res;
}

// ---------------------------------------------------------------------------
// Mode 4: HERMITIAN_ORBIT_BZ[_V2] (General k >= 0 Orbit-Covered Multi-Info-Set BZ)
// ---------------------------------------------------------------------------

static int run_hermitian_orbit_bz(
    bool is_v2,
    bool prime_frob,
    int p, int m, int n, int k_q, int d_target, int n_info, int n_cover,
    const RunOpts& opts
) {
    auto t0 = std::chrono::steady_clock::now();
    if (p < 2 || p > kMaxQ || m < 1 || m > 4 || n < 2 || n > kMaxN || k_q < 0 || k_q >= n || ((n - k_q) & 1) != 0) {
        printf("FAIL INVALID header_bounds\n");
        return 2;
    }
    const int r_H = (n - k_q) / 2;
    const int k_dual = n - r_H;
    const int d_s = r_H + 1;
    if (d_target < 1 || d_target > d_s) {
        printf("FAIL INVALID header_bounds\n");
        return 2;
    }
    if (n_info < 1 || n_info > 16 || n_cover < 0 || n_cover > 64) {
        printf("FAIL INVALID orbit_counts\n");
        return 2;
    }

    Poly mod_poly(2 * m + 1);
    for (int i = 0; i <= 2 * m; ++i) {
        if (!(std::cin >> mod_poly[i])) {
            printf("FAIL INVALID eof_mod_poly\n");
            return 2;
        }
    }
    GF F;
    if (!F.init_fq2(p, m, mod_poly)) {
        printf("FAIL INVALID field_or_reducible_poly\n");
        return 2;
    }

    Mat H(r_H, std::vector<uint8_t>(n, 0));
    for (int r = 0; r < r_H; ++r) {
        for (int c = 0; c < n; ++c) {
            int v = 0;
            if (!(std::cin >> v) || v < 0 || v >= F.Q) {
                printf("FAIL INVALID bad_H_entry\n");
                return 2;
            }
            H[r][c] = static_cast<uint8_t>(v);
        }
    }

    LinearOrbitCert cert;
    const char* err_tag = "";
    if (!read_linear_orbit_cert(n, k_dual, r_H, F, n_info, n_cover, is_v2, prime_frob, cert, err_tag)) {
        printf("FAIL INVALID %s\n", err_tag);
        return 2;
    }
    std::string extra_tok;
    if (std::cin >> extra_tok) {
        printf("FAIL INVALID extra_stdin_tokens\n");
        return 2;
    }

    // Verify rank(H) == r_H and exact Hermitian self-orthogonality H * H^dagger == 0
    std::vector<int> id_ord(n);
    for (int c = 0; c < n; ++c) id_ord[c] = c;
    Mat H_rref = H;
    std::vector<int> H_pivs;
    if (rref_ordered(F, H_rref, r_H, n, id_ord, H_pivs) != r_H) {
        printf("FAIL INVALID rank_H_deficient\n");
        return 2;
    }
    for (int a = 0; a < r_H; ++a) {
        for (int b = a; b < r_H; ++b) {
            if (hdot_vec(F, H[a], H[b]) != 0) {
                printf("FAIL INVALID not_hermitian_so row=%d,%d\n", a, b);
                return 2;
            }
        }
    }

    const int div = (F.q == 2 && k_q == 0) ? 2 : 1;
    std::atomic<uint64_t> global_ops{0};
    LinearOrbitResult lres = verify_linear_orbit_bz(F, n, H, d_target, cert, div, true, true, opts, global_ops);
    if (lres.status == 2) {
        printf("FAIL INVALID %s\n", lres.err_tag);
        return 2;
    }
    if (lres.status == 1) {
        printf("FAIL LOW_WEIGHT wt=%d algo=hermitian_orbit_bz\n", lres.fail_wt);
        return 1;
    }
    if (lres.status == 3) {
        double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        printf("FAIL TIMEOUT sec=%.4f ops=%llu algo=hermitian_orbit_bz\n",
               sec, static_cast<unsigned long long>(global_ops.load()));
        return 3;
    }
    if (lres.status == 4 || global_ops.load(std::memory_order_relaxed) > opts.max_ops) {
        printf("FAIL OP_LIMIT ops=%llu limit=%llu algo=hermitian_orbit_bz\n",
               static_cast<unsigned long long>(global_ops.load()), static_cast<unsigned long long>(opts.max_ops));
        return 4;
    }
    double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    char gpu_sfx[64]{};
    if (opts.use_gpu) {
        std::snprintf(gpu_sfx, sizeof(gpu_sfx), " gpu_ops=%llu", static_cast<unsigned long long>(lres.gpu_ops));
    }
    printf("%s HERMITIAN_ORBIT_BZ d=%d pure_to=%d k=%d w_max=%d m_max=%llu a_ord=%zu n_info=%d ops=%llu sec=%.4f%s\n", opts.receipt().c_str(),
           d_target, d_target, k_q, lres.w_max,
           static_cast<unsigned long long>(lres.m_max), lres.a_ord, n_info,
           static_cast<unsigned long long>(global_ops.load()), sec, gpu_sfx);
    return 0;
}

// ---------------------------------------------------------------------------
// Mode 5: LINEAR_ORBIT_BZ[_V2] (Arbitrary Linear Code D = ker(H^*) over F_{q^2}, div=1)
// ---------------------------------------------------------------------------

static int run_linear_orbit_bz(
    bool is_v2,
    bool prime_frob,
    int p, int m, int n, int r_H, int d_target, int n_info, int n_cover,
    const RunOpts& opts
) {
    auto t0 = std::chrono::steady_clock::now();
    if (p < 2 || p > kMaxQ || m < 1 || m > 4 || n < 1 || n > kMaxN || r_H < 0 || r_H >= n ||
        d_target < 1 || d_target > r_H + 1) {
        printf("FAIL INVALID header_bounds\n");
        return 2;
    }
    if (n_info < 1 || n_info > 16 || n_cover < 0 || n_cover > 64) {
        printf("FAIL INVALID orbit_counts\n");
        return 2;
    }
    Poly mod_poly(2 * m + 1);
    for (int i = 0; i <= 2 * m; ++i) {
        if (!(std::cin >> mod_poly[i])) {
            printf("FAIL INVALID eof_mod_poly\n");
            return 2;
        }
    }
    GF F;
    if (!F.init_fq2(p, m, mod_poly)) {
        printf("FAIL INVALID field_or_reducible_poly\n");
        return 2;
    }
    Mat H(r_H, std::vector<uint8_t>(n, 0));
    for (int r = 0; r < r_H; ++r) {
        for (int c = 0; c < n; ++c) {
            int v = 0;
            if (!(std::cin >> v) || v < 0 || v >= F.Q) {
                printf("FAIL INVALID bad_H_entry\n");
                return 2;
            }
            H[r][c] = static_cast<uint8_t>(v);
        }
    }
    const int k_dual = n - r_H;
    LinearOrbitCert cert;
    const char* err_tag = "";
    if (!read_linear_orbit_cert(n, k_dual, r_H, F, n_info, n_cover, is_v2, prime_frob, cert, err_tag)) {
        printf("FAIL INVALID %s\n", err_tag);
        return 2;
    }
    std::string extra_tok;
    if (std::cin >> extra_tok) {
        printf("FAIL INVALID extra_stdin_tokens\n");
        return 2;
    }
    std::atomic<uint64_t> global_ops{0};
    LinearOrbitResult lres = verify_linear_orbit_bz(F, n, H, d_target, cert, 1, false, false, opts, global_ops);
    if (lres.status == 2) {
        printf("FAIL INVALID %s\n", lres.err_tag);
        return 2;
    }
    if (lres.status == 1) {
        printf("FAIL LOW_WEIGHT wt=%d algo=linear_orbit_bz\n", lres.fail_wt);
        return 1;
    }
    if (lres.status == 3) {
        double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        printf("FAIL TIMEOUT sec=%.4f ops=%llu algo=linear_orbit_bz\n",
               sec, static_cast<unsigned long long>(global_ops.load()));
        return 3;
    }
    if (lres.status == 4 || global_ops.load(std::memory_order_relaxed) > opts.max_ops) {
        printf("FAIL OP_LIMIT ops=%llu limit=%llu algo=linear_orbit_bz\n",
               static_cast<unsigned long long>(global_ops.load()), static_cast<unsigned long long>(opts.max_ops));
        return 4;
    }
    double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    char gpu_sfx[64]{};
    if (opts.use_gpu) {
        std::snprintf(gpu_sfx, sizeof(gpu_sfx), " gpu_ops=%llu", static_cast<unsigned long long>(lres.gpu_ops));
    }
    printf("%s LINEAR_ORBIT_BZ d=%d r=%d k_dual=%d w_max=%d m_max=%llu a_ord=%zu n_info=%d ops=%llu sec=%.4f%s\n", opts.receipt().c_str(),
           d_target, r_H, k_dual, lres.w_max,
           static_cast<unsigned long long>(lres.m_max), lres.a_ord, n_info,
           static_cast<unsigned long long>(global_ops.load()), sec, gpu_sfx);
    return 0;
}

// ---------------------------------------------------------------------------
// Mode 6: HERMITIAN_CX_ORBIT_BZ[_V2] (Full Quantum Construction X over F_{q^2})
// ---------------------------------------------------------------------------

static int run_hermitian_cx_orbit_bz(
    bool is_v2,
    bool prime_frob,
    int p, int m, int n, int k_q, int d_target, int pure_to, int is_pure,
    int n_base, int r_0, int e, int d_1, int d_2, int aux_type, int n_a, int d_a,
    const RunOpts& opts
) {
    auto t0 = std::chrono::steady_clock::now();
    if (p < 2 || p > kMaxQ || m < 1 || m > 4 || n < 2 || n > kMaxN ||
        k_q < 0 || k_q >= n || ((n - k_q) & 1) != 0) {
        printf("FAIL INVALID header_bounds\n");
        return 2;
    }
    const int d_s = (n - k_q) / 2 + 1;
    if (d_target < 1 || d_target > d_s || (is_pure != 0 && is_pure != 1) ||
        (aux_type != 0 && aux_type != 1)) {
        printf("FAIL INVALID header_bounds\n");
        return 2;
    }
    if (n_base < 1 || n_base >= n || e < 1 || e > n_base ||
        r_0 < 0 || r_0 > n_base || 2 * r_0 + e > n_base ||
        k_q != n_base - 2 * r_0 - e) {
        printf("FAIL INVALID cx_base_bounds\n");
        return 2;
    }
    int m_a = 0;
    if (aux_type == 0) {
        if (n_a != e || d_a != 1 || n != n_base + e ||
            pure_to != d_target || is_pure != 1) {
            printf("FAIL INVALID cx_trivial_aux_bounds\n");
            return 2;
        }
    } else {
        if (n_a < e || n_a > kMaxN || ((n_a - e) & 1) != 0 || n != n_base + n_a) {
            printf("FAIL INVALID cx_explicit_aux_bounds\n");
            return 2;
        }
        m_a = (n_a - e) / 2;
        if (d_a < 1 || d_a > m_a + 1) {
            printf("FAIL INVALID cx_explicit_da_bounds\n");
            return 2;
        }
        const int max_pt = std::min(d_target, d_a);
        if (pure_to < 1 || pure_to > max_pt) {
            printf("FAIL INVALID cx_pure_to_bounds\n");
            return 2;
        }
        if (k_q == 0) {
            if (pure_to != d_target || is_pure != 1) {
                printf("FAIL INVALID cx_k0_must_be_pure\n");
                return 2;
            }
        } else {
            const int exp_pure = (pure_to == d_target) ? 1 : 0;
            if (is_pure != exp_pure) {
                printf("FAIL INVALID cx_mode_mismatch\n");
                return 2;
            }
        }
    }
    if (d_1 < 1 || d_1 > r_0 + 1 || d_2 < d_1 || d_2 > r_0 + e + 1) {
        printf("FAIL INVALID cx_component_d_bounds\n");
        return 2;
    }
    if (d_target > std::min(d_2, d_1 + d_a)) {
        printf("FAIL INVALID cx_d_exceeds_theorem_bound\n");
        return 2;
    }

    Poly mod_poly(2 * m + 1);
    for (int i = 0; i <= 2 * m; ++i) {
        if (!(std::cin >> mod_poly[i])) {
            printf("FAIL INVALID eof_mod_poly\n");
            return 2;
        }
    }
    GF F;
    if (!F.init_fq2(p, m, mod_poly)) {
        printf("FAIL INVALID field_or_reducible_poly\n");
        return 2;
    }

    auto read_mat = [&](int rows, int cols, Mat& out, const char* tag) -> bool {
        out.assign(rows, std::vector<uint8_t>(cols, 0));
        for (int r = 0; r < rows; ++r) {
            for (int c = 0; c < cols; ++c) {
                int v = 0;
                if (!(std::cin >> v) || v < 0 || v >= F.Q) {
                    printf("FAIL INVALID %s\n", tag);
                    return false;
                }
                out[r][c] = static_cast<uint8_t>(v);
            }
        }
        return true;
    };

    Mat H_0, U;
    if (!read_mat(r_0, n_base, H_0, "bad_H0_entry")) return 2;
    if (!read_mat(e, n_base, U, "bad_U_entry")) return 2;

    LinearOrbitCert cert_1, cert_2, cert_a;
    const char* err_tag = "";
    const bool need_c1 = (d_1 >= 2);
    const bool need_c2 = (d_2 >= 2 && (r_0 + e) < n_base);
    const bool need_ca = (aux_type == 1 && d_a >= 2);

    if (need_c1) {
        int ni = 0, nc = 0;
        if (!(std::cin >> ni >> nc) ||
            !read_linear_orbit_cert(n_base, n_base - r_0, r_0, F, ni, nc, is_v2, prime_frob, cert_1, err_tag)) {
            printf("FAIL INVALID c1_%s\n", (*err_tag ? err_tag : "cert_header"));
            return 2;
        }
    }
    if (need_c2) {
        int ni = 0, nc = 0;
        if (!(std::cin >> ni >> nc) ||
            !read_linear_orbit_cert(n_base, n_base - r_0 - e, r_0 + e, F, ni, nc, is_v2, prime_frob, cert_2, err_tag)) {
            printf("FAIL INVALID c2_%s\n", (*err_tag ? err_tag : "cert_header"));
            return 2;
        }
    }

    Mat S_a, L_a;
    if (aux_type == 1) {
        if (!read_mat(m_a, n_a, S_a, "bad_Sa_entry")) return 2;
        if (!read_mat(e, n_a, L_a, "bad_La_entry")) return 2;
        if (need_ca) {
            int ni = 0, nc = 0;
            if (!(std::cin >> ni >> nc) ||
                !read_linear_orbit_cert(n_a, n_a - m_a, m_a, F, ni, nc, is_v2, prime_frob, cert_a, err_tag)) {
                printf("FAIL INVALID aux_%s\n", (*err_tag ? err_tag : "cert_header"));
                return 2;
            }
        }
    }

    std::string extra_tok;
    if (std::cin >> extra_tok) {
        printf("FAIL INVALID extra_stdin_tokens\n");
        return 2;
    }

    // 1. Verify base matrices (H_0, U): ranks, Hermitian orthogonality, and P_U G_U P_U^dagger == -I_e
    std::vector<int> id_base(n_base);
    for (int c = 0; c < n_base; ++c) id_base[c] = c;
    if (r_0 > 0) {
        Mat H0_tmp = H_0;
        std::vector<int> piv0;
        if (rref_ordered(F, H0_tmp, r_0, n_base, id_base, piv0) != r_0) {
            printf("FAIL INVALID rank_H0_deficient\n");
            return 2;
        }
        for (int a = 0; a < r_0; ++a) {
            for (int b = a; b < r_0; ++b) {
                if (hdot_vec(F, H_0[a], H_0[b]) != 0) {
                    printf("FAIL INVALID H0_not_hermitian_so row=%d,%d\n", a, b);
                    return 2;
                }
            }
        }
    }
    Mat H_all;
    H_all.reserve(r_0 + e);
    for (const auto& row : H_0) H_all.push_back(row);
    for (const auto& row : U) H_all.push_back(row);
    {
        Mat Hall_tmp = H_all;
        std::vector<int> piva;
        if (rref_ordered(F, Hall_tmp, r_0 + e, n_base, id_base, piva) != r_0 + e) {
            printf("FAIL INVALID rank_H0_U_deficient\n");
            return 2;
        }
    }
    for (int a = 0; a < e; ++a) {
        for (int b = 0; b < r_0; ++b) {
            if (hdot_vec(F, U[a], H_0[b]) != 0) {
                printf("FAIL INVALID U_not_orthogonal_to_H0 row=%d,%d\n", a, b);
                return 2;
            }
        }
    }
    Mat G_U(e, std::vector<uint8_t>(e, 0));
    for (int i = 0; i < e; ++i) {
        for (int j = 0; j < e; ++j) G_U[i][j] = hdot_vec(F, U[i], U[j]);
    }
    Mat P_U;
    if (!herm_congruence(F, G_U, e, F.neg[1], P_U)) {
        printf("FAIL INVALID GU_congruence_failed\n");
        return 2;
    }

    // 2. Verify explicit auxiliary matrices (S_a, L_a): ranks, orthogonality, and P_L G_L P_L^dagger == +I_e
    if (aux_type == 1) {
        std::vector<int> id_aux(n_a);
        for (int c = 0; c < n_a; ++c) id_aux[c] = c;
        if (m_a > 0) {
            Mat Sa_tmp = S_a;
            std::vector<int> pivs;
            if (rref_ordered(F, Sa_tmp, m_a, n_a, id_aux, pivs) != m_a) {
                printf("FAIL INVALID rank_Sa_deficient\n");
                return 2;
            }
            for (int a = 0; a < m_a; ++a) {
                for (int b = a; b < m_a; ++b) {
                    if (hdot_vec(F, S_a[a], S_a[b]) != 0) {
                        printf("FAIL INVALID Sa_not_hermitian_so row=%d,%d\n", a, b);
                        return 2;
                    }
                }
            }
        }
        Mat SL_a;
        SL_a.reserve(m_a + e);
        for (const auto& row : S_a) SL_a.push_back(row);
        for (const auto& row : L_a) SL_a.push_back(row);
        {
            Mat SLa_tmp = SL_a;
            std::vector<int> pivsl;
            if (rref_ordered(F, SLa_tmp, m_a + e, n_a, id_aux, pivsl) != m_a + e) {
                printf("FAIL INVALID rank_Sa_La_deficient\n");
                return 2;
            }
        }
        for (int a = 0; a < e; ++a) {
            for (int b = 0; b < m_a; ++b) {
                if (hdot_vec(F, L_a[a], S_a[b]) != 0) {
                    printf("FAIL INVALID La_not_orthogonal_to_Sa row=%d,%d\n", a, b);
                    return 2;
                }
            }
        }
        Mat G_L(e, std::vector<uint8_t>(e, 0));
        for (int i = 0; i < e; ++i) {
            for (int j = 0; j < e; ++j) G_L[i][j] = hdot_vec(F, L_a[i], L_a[j]);
        }
        Mat P_L;
        if (!herm_congruence(F, G_L, e, 1, P_L)) {
            printf("FAIL INVALID GL_congruence_failed\n");
            return 2;
        }
    }

    // 3. Exact distance checks via LINEAR_ORBIT_BZ (div = 1 ALWAYS) under shared max_ops budget
    std::atomic<uint64_t> global_ops{0};
    uint64_t cx_gpu_ops = 0;
    int w1 = 0, w2 = 0, wa = 0;

    if (need_c1) {
        LinearOrbitResult r1 = verify_linear_orbit_bz(F, n_base, H_0, d_1, cert_1, 1, true, (r_0 > 0), opts, global_ops);
        if (r1.status == 2) {
            printf("FAIL INVALID c1_%s\n", r1.err_tag);
            return 2;
        }
        if (r1.status == 1) {
            printf("FAIL LOW_WEIGHT wt=%d algo=hermitian_cx_orbit_bz_c1\n", r1.fail_wt);
            return 1;
        }
        if (r1.status == 3) {
            double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
            printf("FAIL TIMEOUT sec=%.4f ops=%llu algo=hermitian_cx_orbit_bz_c1\n",
                   sec, static_cast<unsigned long long>(global_ops.load()));
            return 3;
        }
        if (r1.status == 4 || global_ops.load(std::memory_order_relaxed) > opts.max_ops) {
            printf("FAIL OP_LIMIT ops=%llu limit=%llu algo=hermitian_cx_orbit_bz_c1\n",
                   static_cast<unsigned long long>(global_ops.load()), static_cast<unsigned long long>(opts.max_ops));
            return 4;
        }
        w1 = r1.w_max;
        cx_gpu_ops += r1.gpu_ops;
    }

    if (need_c2) {
        LinearOrbitResult r2 = verify_linear_orbit_bz(F, n_base, H_all, d_2, cert_2, 1, true, false, opts, global_ops);
        if (r2.status == 2) {
            printf("FAIL INVALID c2_%s\n", r2.err_tag);
            return 2;
        }
        if (r2.status == 1) {
            printf("FAIL LOW_WEIGHT wt=%d algo=hermitian_cx_orbit_bz_c2\n", r2.fail_wt);
            return 1;
        }
        if (r2.status == 3) {
            double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
            printf("FAIL TIMEOUT sec=%.4f ops=%llu algo=hermitian_cx_orbit_bz_c2\n",
                   sec, static_cast<unsigned long long>(global_ops.load()));
            return 3;
        }
        if (r2.status == 4 || global_ops.load(std::memory_order_relaxed) > opts.max_ops) {
            printf("FAIL OP_LIMIT ops=%llu limit=%llu algo=hermitian_cx_orbit_bz_c2\n",
                   static_cast<unsigned long long>(global_ops.load()), static_cast<unsigned long long>(opts.max_ops));
            return 4;
        }
        w2 = r2.w_max;
        cx_gpu_ops += r2.gpu_ops;
    }

    if (need_ca) {
        LinearOrbitResult ra = verify_linear_orbit_bz(F, n_a, S_a, d_a, cert_a, 1, true, (m_a > 0), opts, global_ops);
        if (ra.status == 2) {
            printf("FAIL INVALID aux_%s\n", ra.err_tag);
            return 2;
        }
        if (ra.status == 1) {
            printf("FAIL LOW_WEIGHT wt=%d algo=hermitian_cx_orbit_bz_aux\n", ra.fail_wt);
            return 1;
        }
        if (ra.status == 3) {
            double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
            printf("FAIL TIMEOUT sec=%.4f ops=%llu algo=hermitian_cx_orbit_bz_aux\n",
                   sec, static_cast<unsigned long long>(global_ops.load()));
            return 3;
        }
        if (ra.status == 4 || global_ops.load(std::memory_order_relaxed) > opts.max_ops) {
            printf("FAIL OP_LIMIT ops=%llu limit=%llu algo=hermitian_cx_orbit_bz_aux\n",
                   static_cast<unsigned long long>(global_ops.load()), static_cast<unsigned long long>(opts.max_ops));
            return 4;
        }
        wa = ra.w_max;
        cx_gpu_ops += ra.gpu_ops;
    }

    if (deadline_expired(opts)) {
        double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        printf("FAIL TIMEOUT sec=%.4f ops=%llu algo=hermitian_cx_orbit_bz\n",
               sec, static_cast<unsigned long long>(global_ops.load()));
        return 3;
    }

    double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    char gpu_sfx[64]{};
    if (opts.use_gpu) {
        std::snprintf(gpu_sfx, sizeof(gpu_sfx), " gpu_ops=%llu", static_cast<unsigned long long>(cx_gpu_ops));
    }
    printf("%s HERMITIAN_CX_ORBIT_BZ d=%d pure_to=%d k=%d d1=%d d2=%d da=%d w1=%d w2=%d wa=%d ops=%llu sec=%.4f%s\n", opts.receipt().c_str(),
           d_target, pure_to, k_q, d_1, d_2, d_a, w1, w2, wa,
           static_cast<unsigned long long>(global_ops.load()), sec, gpu_sfx);
    return 0;
}

// ---------------------------------------------------------------------------
// Mode 7: HERMITIAN_PLOTKIN_DOUBLE (Universal Hermitian (u | omega*u + v) Doubling, n = 2*n_base <= 256)
// ---------------------------------------------------------------------------

static int run_hermitian_plotkin_double(
    int p, int m, int n, int d_target, int n_base, int r_H, int omega, int d_dual, int d_stab,
    const RunOpts& opts
) {
    auto t0 = std::chrono::steady_clock::now();
    if (p < 2 || p > kMaxQ || m < 1 || m > 4 || (n & 1) != 0 || n < 4 || n > 2 * kMaxN ||
        n_base != n / 2 || n_base < 2 || n_base > kMaxN || r_H < 1 || r_H > n_base / 2) {
        printf("FAIL INVALID plotkin_header_bounds\n");
        return 2;
    }
    const int d_s = n_base + 1;
    if (d_target < 1 || d_target > d_s ||
        d_dual < 1 || d_dual > r_H + 1 ||
        d_stab < 1 || d_stab > n_base - r_H + 1 ||
        d_target > std::min(2 * d_dual, d_stab)) {
        printf("FAIL INVALID plotkin_distance_bounds\n");
        return 2;
    }

    Poly mod_poly(2 * m + 1);
    for (int i = 0; i <= 2 * m; ++i) {
        if (!(std::cin >> mod_poly[i])) {
            printf("FAIL INVALID eof_mod_poly\n");
            return 2;
        }
    }
    GF F;
    if (!F.init_fq2(p, m, mod_poly)) {
        printf("FAIL INVALID field_or_reducible_poly\n");
        return 2;
    }
    if (omega <= 0 || omega >= F.Q || F.mul[omega][F.conj[omega]] != F.neg[1]) {
        printf("FAIL INVALID plotkin_bad_omega\n");
        return 2;
    }

    Mat H(r_H, std::vector<uint8_t>(n_base, 0));
    for (int r = 0; r < r_H; ++r) {
        for (int c = 0; c < n_base; ++c) {
            int v = 0;
            if (!(std::cin >> v) || v < 0 || v >= F.Q) {
                printf("FAIL INVALID bad_H_entry\n");
                return 2;
            }
            H[r][c] = static_cast<uint8_t>(v);
        }
    }

    const int k_dual = n_base - r_H;
    LinearOrbitCert cert_d, cert_s;
    const char* err_tag = "";
    const bool need_dual = (d_dual >= 2);
    const bool need_stab = (d_stab >= 2);
    if (need_dual) {
        int ni = 0, nc = 0;
        if (!(std::cin >> ni >> nc) ||
            !read_linear_orbit_cert(n_base, k_dual, r_H, F, ni, nc, /*is_v2=*/true, /*prime_frob=*/true, cert_d, err_tag)) {
            printf("FAIL INVALID dual_%s\n", (*err_tag ? err_tag : "cert_header"));
            return 2;
        }
    }
    if (need_stab) {
        int ni = 0, nc = 0;
        if (!(std::cin >> ni >> nc) ||
            !read_linear_orbit_cert(n_base, r_H, k_dual, F, ni, nc, /*is_v2=*/true, /*prime_frob=*/true, cert_s, err_tag)) {
            printf("FAIL INVALID stab_%s\n", (*err_tag ? err_tag : "cert_header"));
            return 2;
        }
    }
    std::string extra_tok;
    if (std::cin >> extra_tok) {
        printf("FAIL INVALID extra_stdin_tokens\n");
        return 2;
    }

    // 1. Independently verify rank(H) == r_H and Hermitian self-orthogonality H * H^dagger == 0
    std::vector<int> id_base(n_base);
    for (int c = 0; c < n_base; ++c) id_base[c] = c;
    {
        Mat H_tmp = H;
        std::vector<int> piv_h;
        if (rref_ordered(F, H_tmp, r_H, n_base, id_base, piv_h) != r_H) {
            printf("FAIL INVALID rank_H_deficient\n");
            return 2;
        }
    }
    for (int a = 0; a < r_H; ++a) {
        for (int b = a; b < r_H; ++b) {
            if (hdot_vec(F, H[a], H[b]) != 0) {
                printf("FAIL INVALID H_not_hermitian_so row=%d,%d\n", a, b);
                return 2;
            }
        }
    }

    // 2. Independently construct full-rank basis G_dual (k_dual x n_base) of S^{perp_H} = ker(H^*)
    //    so that ker(G_dual^*) = (S^{perp_H})^{perp_H} = S = rowspace(H).
    Mat H_conj(r_H, std::vector<uint8_t>(n_base, 0));
    for (int r = 0; r < r_H; ++r) {
        for (int c = 0; c < n_base; ++c) H_conj[r][c] = F.conj[H[r][c]];
    }
    Mat Hc_rref = H_conj;
    std::vector<int> Hc_pivs;
    if (rref_ordered(F, Hc_rref, r_H, n_base, id_base, Hc_pivs) != r_H) {
        printf("FAIL INVALID rank_Hconj_deficient\n");
        return 2;
    }
    std::vector<uint8_t> is_hc_piv(n_base, 0);
    for (int pc : Hc_pivs) is_hc_piv[pc] = 1;
    std::vector<int> free_c;
    free_c.reserve(k_dual);
    for (int c = 0; c < n_base; ++c) {
        if (!is_hc_piv[c]) free_c.push_back(c);
    }
    Mat G_dual(k_dual, std::vector<uint8_t>(n_base, 0));
    for (int i = 0; i < k_dual; ++i) {
        int fc = free_c[i];
        G_dual[i][fc] = 1;
        for (int r = 0; r < r_H; ++r) {
            G_dual[i][Hc_pivs[r]] = F.neg[Hc_rref[r][fc]];
        }
    }
    for (int a = 0; a < r_H; ++a) {
        for (int b = 0; b < k_dual; ++b) {
            if (hdot_vec(F, G_dual[b], H[a]) != 0) {
                printf("FAIL INVALID plotkin_dual_basis_orth_fail\n");
                return 2;
            }
        }
    }

    // 3. Exact distance checks:
    //    (a) d(S^{perp_H}) = d(ker(H^*)) >= d_dual  (div = 1)
    //    (b) d(S)          = d(ker(G_dual^*)) >= d_stab  (div = 2 if q == 2 since S <= S^{perp_H} over F_4, else 1)
    std::atomic<uint64_t> global_ops{0};
    uint64_t plotkin_gpu_ops = 0;
    int w_d = 0, w_s = 0;

    if (need_dual) {
        LinearOrbitResult rd = verify_linear_orbit_bz(
            F, n_base, H, d_dual, cert_d, /*div=*/1,
            /*require_herm_isometry=*/true, /*require_herm_so_code=*/true,
            opts, global_ops
        );
        if (rd.status == 2) {
            printf("FAIL INVALID dual_%s\n", rd.err_tag);
            return 2;
        }
        if (rd.status == 1) {
            printf("FAIL LOW_WEIGHT wt=%d algo=hermitian_plotkin_double_dual\n", rd.fail_wt);
            return 1;
        }
        if (rd.status == 3) {
            double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
            printf("FAIL TIMEOUT sec=%.4f ops=%llu algo=hermitian_plotkin_double_dual\n",
                   sec, static_cast<unsigned long long>(global_ops.load()));
            return 3;
        }
        if (rd.status == 4 || global_ops.load(std::memory_order_relaxed) > opts.max_ops) {
            printf("FAIL OP_LIMIT ops=%llu limit=%llu algo=hermitian_plotkin_double_dual\n",
                   static_cast<unsigned long long>(global_ops.load()), static_cast<unsigned long long>(opts.max_ops));
            return 4;
        }
        w_d = rd.w_max;
        plotkin_gpu_ops += rd.gpu_ops;
    }

    if (need_stab) {
        const int div_stab = (F.q == 2) ? 2 : 1;
        LinearOrbitResult rs = verify_linear_orbit_bz(
            F, n_base, G_dual, d_stab, cert_s, /*div=*/div_stab,
            /*require_herm_isometry=*/true, /*require_herm_so_code=*/false,
            opts, global_ops
        );
        if (rs.status == 2) {
            printf("FAIL INVALID stab_%s\n", rs.err_tag);
            return 2;
        }
        if (rs.status == 1) {
            printf("FAIL LOW_WEIGHT wt=%d algo=hermitian_plotkin_double_stab\n", rs.fail_wt);
            return 1;
        }
        if (rs.status == 3) {
            double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
            printf("FAIL TIMEOUT sec=%.4f ops=%llu algo=hermitian_plotkin_double_stab\n",
                   sec, static_cast<unsigned long long>(global_ops.load()));
            return 3;
        }
        if (rs.status == 4 || global_ops.load(std::memory_order_relaxed) > opts.max_ops) {
            printf("FAIL OP_LIMIT ops=%llu limit=%llu algo=hermitian_plotkin_double_stab\n",
                   static_cast<unsigned long long>(global_ops.load()), static_cast<unsigned long long>(opts.max_ops));
            return 4;
        }
        w_s = rs.w_max;
        plotkin_gpu_ops += rs.gpu_ops;
    }

    if (deadline_expired(opts)) {
        double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        printf("FAIL TIMEOUT sec=%.4f ops=%llu algo=hermitian_plotkin_double\n",
               sec, static_cast<unsigned long long>(global_ops.load()));
        return 3;
    }

    double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    char gpu_sfx[64]{};
    if (opts.use_gpu) {
        std::snprintf(gpu_sfx, sizeof(gpu_sfx), " gpu_ops=%llu", static_cast<unsigned long long>(plotkin_gpu_ops));
    }
    printf("%s HERMITIAN_PLOTKIN_DOUBLE d=%d n=%d n_base=%d r=%d d_dual=%d d_stab=%d w_d=%d w_s=%d ops=%llu sec=%.4f%s\n", opts.receipt().c_str(),
           d_target, n, n_base, r_H, d_dual, d_stab, w_d, w_s,
           static_cast<unsigned long long>(global_ops.load()), sec, gpu_sfx);
    return 0;
}

// ---------------------------------------------------------------------------
// Mode 8: HERMITIAN_PLOTKIN_CX (Universal K=0 Hermitian Plotkin + trivial_I_e CX, n = 2*n_base + 2*e <= 256)
// ---------------------------------------------------------------------------

static bool build_hermitian_dual_basis(
    const GF& F, const Mat& M, int r_M, int n_base, Mat& out_dual, const char*& err_tag
) {
    const int k_dual = n_base - r_M;
    std::vector<int> id_base(n_base);
    for (int c = 0; c < n_base; ++c) id_base[c] = c;
    Mat M_conj(r_M, std::vector<uint8_t>(n_base, 0));
    for (int r = 0; r < r_M; ++r) {
        for (int c = 0; c < n_base; ++c) M_conj[r][c] = F.conj[M[r][c]];
    }
    Mat Mc_rref = M_conj;
    std::vector<int> Mc_pivs;
    if (rref_ordered(F, Mc_rref, r_M, n_base, id_base, Mc_pivs) != r_M) {
        err_tag = "rank_conj_deficient";
        return false;
    }
    std::vector<uint8_t> is_piv(n_base, 0);
    for (int pc : Mc_pivs) is_piv[pc] = 1;
    std::vector<int> free_c;
    free_c.reserve(k_dual);
    for (int c = 0; c < n_base; ++c) {
        if (!is_piv[c]) free_c.push_back(c);
    }
    out_dual.assign(k_dual, std::vector<uint8_t>(n_base, 0));
    for (int i = 0; i < k_dual; ++i) {
        int fc = free_c[i];
        out_dual[i][fc] = 1;
        for (int r = 0; r < r_M; ++r) {
            out_dual[i][Mc_pivs[r]] = F.neg[Mc_rref[r][fc]];
        }
    }
    for (int a = 0; a < r_M; ++a) {
        for (int b = 0; b < k_dual; ++b) {
            if (hdot_vec(F, out_dual[b], M[a]) != 0) {
                err_tag = "dual_basis_orth_fail";
                return false;
            }
        }
    }
    return true;
}

static int run_hermitian_plotkin_cx(
    int p, int m, int n, int d_target, int n_base, int r_A, int r_ext, int omega,
    int d_HB, int d_HA, int d_SB, int d_SA,
    const RunOpts& opts
) {
    auto t0 = std::chrono::steady_clock::now();
    if (p < 2 || p > kMaxQ || m < 1 || m > 4 || (n & 1) != 0 || n < 6 || n > 2 * kMaxN ||
        n_base < 2 || n_base > kMaxN || r_A < 1 || r_ext < 0 || r_A > n_base || r_ext > n_base - r_A) {
        printf("FAIL INVALID plotkin_cx_header_bounds\n");
        return 2;
    }
    const int r_B = r_A + r_ext;
    if (r_A + r_B >= n_base) {
        printf("FAIL INVALID plotkin_cx_e_nonpositive\n");
        return 2;
    }
    const int e = n_base - (r_A + r_B);
    if (n != 2 * n_base + 2 * e) {
        printf("FAIL INVALID plotkin_cx_length_mismatch\n");
        return 2;
    }
    const int d_s = n / 2 + 1;
    const int d_bound = std::min(std::min(2 * d_HB, d_HA), std::min(2 * d_SB + 1, d_SA + 1));
    if (d_target < 1 || d_target > d_s ||
        d_HB < 1 || d_HB > n_base - r_B + 1 ||
        d_HA < 1 || d_HA > n_base - r_A + 1 ||
        d_SB < 1 || d_SB > r_A + 1 ||
        d_SA < 1 || d_SA > r_B + 1 ||
        d_target > d_bound) {
        printf("FAIL INVALID plotkin_cx_distance_bounds\n");
        return 2;
    }

    Poly mod_poly(2 * m + 1);
    for (int i = 0; i <= 2 * m; ++i) {
        if (!(std::cin >> mod_poly[i])) {
            printf("FAIL INVALID eof_mod_poly\n");
            return 2;
        }
    }
    GF F;
    if (!F.init_fq2(p, m, mod_poly)) {
        printf("FAIL INVALID field_or_reducible_poly\n");
        return 2;
    }
    if (omega <= 0 || omega >= F.Q || F.mul[omega][F.conj[omega]] != F.neg[1]) {
        printf("FAIL INVALID plotkin_cx_bad_omega\n");
        return 2;
    }

    Mat H_A(r_A, std::vector<uint8_t>(n_base, 0));
    for (int r = 0; r < r_A; ++r) {
        for (int c = 0; c < n_base; ++c) {
            int v = 0;
            if (!(std::cin >> v) || v < 0 || v >= F.Q) {
                printf("FAIL INVALID bad_HA_entry\n");
                return 2;
            }
            H_A[r][c] = static_cast<uint8_t>(v);
        }
    }
    Mat H_B(r_B, std::vector<uint8_t>(n_base, 0));
    for (int r = 0; r < r_A; ++r) H_B[r] = H_A[r];
    for (int r = 0; r < r_ext; ++r) {
        for (int c = 0; c < n_base; ++c) {
            int v = 0;
            if (!(std::cin >> v) || v < 0 || v >= F.Q) {
                printf("FAIL INVALID bad_HB_ext_entry\n");
                return 2;
            }
            H_B[r_A + r][c] = static_cast<uint8_t>(v);
        }
    }

    LinearOrbitCert cert_HB, cert_HA, cert_SB, cert_SA;
    const char* err_tag = "";
    const bool need_HB = (d_HB >= 2);
    const bool need_HA = (d_HA >= 2);
    const bool need_SB = (d_SB >= 2);
    const bool need_SA = (d_SA >= 2);

    if (need_HB) {
        int ni = 0, nc = 0;
        if (!(std::cin >> ni >> nc) ||
            !read_linear_orbit_cert(n_base, r_B, n_base - r_B, F, ni, nc, /*is_v2=*/true, /*prime_frob=*/true, cert_HB, err_tag)) {
            printf("FAIL INVALID HB_%s\n", (*err_tag ? err_tag : "cert_header"));
            return 2;
        }
    }
    if (need_HA) {
        int ni = 0, nc = 0;
        if (!(std::cin >> ni >> nc) ||
            !read_linear_orbit_cert(n_base, r_A, n_base - r_A, F, ni, nc, /*is_v2=*/true, /*prime_frob=*/true, cert_HA, err_tag)) {
            printf("FAIL INVALID HA_%s\n", (*err_tag ? err_tag : "cert_header"));
            return 2;
        }
    }
    if (need_SB) {
        int ni = 0, nc = 0;
        if (!(std::cin >> ni >> nc) ||
            !read_linear_orbit_cert(n_base, n_base - r_A, r_A, F, ni, nc, /*is_v2=*/true, /*prime_frob=*/true, cert_SB, err_tag)) {
            printf("FAIL INVALID SB_%s\n", (*err_tag ? err_tag : "cert_header"));
            return 2;
        }
    }
    if (need_SA) {
        int ni = 0, nc = 0;
        if (!(std::cin >> ni >> nc) ||
            !read_linear_orbit_cert(n_base, n_base - r_B, r_B, F, ni, nc, /*is_v2=*/true, /*prime_frob=*/true, cert_SA, err_tag)) {
            printf("FAIL INVALID SA_%s\n", (*err_tag ? err_tag : "cert_header"));
            return 2;
        }
    }
    std::string extra_tok;
    if (std::cin >> extra_tok) {
        printf("FAIL INVALID extra_stdin_tokens\n");
        return 2;
    }

    // 1. Verify rank(H_A) == r_A, rank(H_B) == r_B, and H_A * H_B^dagger == 0
    //    (proving H_A <= H_B <= H_A^{perp_H}, hence H_0 = Phi_omega(H_B x H_A) is Hermitian SO
    //    with H_0^{perp_H} = Phi_omega(S_B x S_A) and hull codim 2*e = 2*(n_base - r_A - r_B)).
    std::vector<int> id_base(n_base);
    for (int c = 0; c < n_base; ++c) id_base[c] = c;
    {
        Mat tmp = H_A;
        std::vector<int> piv;
        if (rref_ordered(F, tmp, r_A, n_base, id_base, piv) != r_A) {
            printf("FAIL INVALID rank_HA_deficient\n");
            return 2;
        }
    }
    {
        Mat tmp = H_B;
        std::vector<int> piv;
        if (rref_ordered(F, tmp, r_B, n_base, id_base, piv) != r_B) {
            printf("FAIL INVALID rank_HB_deficient\n");
            return 2;
        }
    }
    for (int a = 0; a < r_A; ++a) {
        for (int b = 0; b < r_B; ++b) {
            if (hdot_vec(F, H_A[a], H_B[b]) != 0) {
                printf("FAIL INVALID HA_HB_not_hermitian_orth row=%d,%d\n", a, b);
                return 2;
            }
        }
    }

    // 2. Construct full-rank dual bases S_B = H_A^{perp_H} = ker(H_A^*) and S_A = H_B^{perp_H} = ker(H_B^*)
    Mat S_B, S_A;
    if (!build_hermitian_dual_basis(F, H_A, r_A, n_base, S_B, err_tag)) {
        printf("FAIL INVALID SB_%s\n", err_tag);
        return 2;
    }
    if (!build_hermitian_dual_basis(F, H_B, r_B, n_base, S_A, err_tag)) {
        printf("FAIL INVALID SA_%s\n", err_tag);
        return 2;
    }

    // 3. Exact distance checks on all 4 length-n_base codes sharing one op-budget & deadline:
    //    (1) d(H_B) = d(ker(S_A^*)) >= d_HB  (div=1)
    //    (2) d(H_A) = d(ker(S_B^*)) >= d_HA  (div=2 if q==2 since H_A <= H_A^{perp_H} over F_4, else 1)
    //    (3) d(S_B) = d(ker(H_A^*)) >= d_SB  (div=1)
    //    (4) d(S_A) = d(ker(H_B^*)) >= d_SA  (div=1)
    std::atomic<uint64_t> global_ops{0};
    uint64_t total_gpu_ops = 0;
    int w_HB = 0, w_HA = 0, w_SB = 0, w_SA = 0;

    auto run_sub = [&](const char* tag, const Mat& parity_H, int dt, const LinearOrbitCert& cert, int div, int& w_out) -> int {
        LinearOrbitResult r = verify_linear_orbit_bz(
            F, n_base, parity_H, dt, cert, div,
            /*require_herm_isometry=*/false, /*require_herm_so_code=*/false,
            opts, global_ops
        );
        if (r.status == 2) {
            printf("FAIL INVALID %s_%s\n", tag, r.err_tag);
            return 2;
        }
        if (r.status == 1) {
            printf("FAIL LOW_WEIGHT wt=%d algo=hermitian_plotkin_cx_%s\n", r.fail_wt, tag);
            return 1;
        }
        if (r.status == 3) {
            double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
            printf("FAIL TIMEOUT sec=%.4f ops=%llu algo=hermitian_plotkin_cx_%s\n",
                   sec, static_cast<unsigned long long>(global_ops.load()), tag);
            return 3;
        }
        if (r.status == 4 || global_ops.load(std::memory_order_relaxed) > opts.max_ops) {
            printf("FAIL OP_LIMIT ops=%llu limit=%llu algo=hermitian_plotkin_cx_%s\n",
                   static_cast<unsigned long long>(global_ops.load()), static_cast<unsigned long long>(opts.max_ops), tag);
            return 4;
        }
        w_out = r.w_max;
        total_gpu_ops += r.gpu_ops;
        return 0;
    };

    if (need_HB) {
        int rc = run_sub("HB", S_A, d_HB, cert_HB, 1, w_HB);
        if (rc != 0) return rc;
    }
    if (need_HA) {
        int rc = run_sub("HA", S_B, d_HA, cert_HA, (F.q == 2) ? 2 : 1, w_HA);
        if (rc != 0) return rc;
    }
    if (need_SB) {
        int rc = run_sub("SB", H_A, d_SB, cert_SB, 1, w_SB);
        if (rc != 0) return rc;
    }
    if (need_SA) {
        int rc = run_sub("SA", H_B, d_SA, cert_SA, 1, w_SA);
        if (rc != 0) return rc;
    }

    if (deadline_expired(opts)) {
        double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        printf("FAIL TIMEOUT sec=%.4f ops=%llu algo=hermitian_plotkin_cx\n",
               sec, static_cast<unsigned long long>(global_ops.load()));
        return 3;
    }

    double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    char gpu_sfx[64]{};
    if (opts.use_gpu) {
        std::snprintf(gpu_sfx, sizeof(gpu_sfx), " gpu_ops=%llu", static_cast<unsigned long long>(total_gpu_ops));
    }
    printf("%s HERMITIAN_PLOTKIN_CX d=%d n=%d n_base=%d r_A=%d r_B=%d e=%d d_HB=%d d_HA=%d d_SB=%d d_SA=%d w_HB=%d w_HA=%d w_SB=%d w_SA=%d ops=%llu sec=%.4f%s\n", opts.receipt().c_str(),
           d_target, n, n_base, r_A, r_B, e, d_HB, d_HA, d_SB, d_SA, w_HB, w_HA, w_SB, w_SA,
           static_cast<unsigned long long>(global_ops.load()), sec, gpu_sfx);
    return 0;
}

// ---------------------------------------------------------------------------
// Mode 2: PALEY_3PROJ (Self-Dual Binary Graph State S = [I_n | A], n <= 128)
// ---------------------------------------------------------------------------

struct Bits128 {
    uint64_t lo = 0;
    uint64_t hi = 0;
    inline void set(int b) {
        if (b < 64) lo |= (1ULL << b);
        else hi |= (1ULL << (b - 64));
    }
    inline bool get(int b) const {
        return (b < 64) ? (((lo >> b) & 1ULL) != 0) : (((hi >> (b - 64)) & 1ULL) != 0);
    }
    inline Bits128 operator^(const Bits128& o) const { return {lo ^ o.lo, hi ^ o.hi}; }
    inline Bits128 operator|(const Bits128& o) const { return {lo | o.lo, hi | o.hi}; }
    inline bool is_zero() const { return (lo | hi) == 0ULL; }
    inline int popcount() const { return __builtin_popcountll(lo) + __builtin_popcountll(hi); }
};

struct LinearMapF2 {
    int n = 0;
    int rk = 0;
    int ker_dim = 0;
    // Maps z in im(M) -> particular preimage x_p = z * B_inv (so x_p * M == z),
    // and check_im[c] are parity checks (dot with z == 0 iff z in im(M)).
    // Plus ker_vecs are ALL 2^{ker_dim} kernel vectors u with u * M == 0.
    std::vector<Bits128> B_rows;    // n rows: z -> xor_{j: z_j=1} B_rows[j]
    std::vector<Bits128> im_checks; // (n - rk) parity check masks on z
    std::vector<Bits128> ker_all;   // 2^{ker_dim} kernel vectors (u, u*A)
    std::vector<Bits128> ker_A;     // u * A for each u in ker_all
};

static bool analyze_binary_map(const std::vector<Bits128>& M_rows, const std::vector<Bits128>& A_rows, int n, LinearMapF2& out) {
    out.n = n;
    // Row-reduce [M | I_n] to find kernel of left-multiplication x*M=0 AND right-inverse on rowspace(M)!
    std::vector<Bits128> R = M_rows;
    std::vector<Bits128> T(n);
    for (int i = 0; i < n; ++i) T[i].set(i);
    std::vector<int> piv_col;
    int r = 0;
    for (int c = 0; c < n && r < n; ++c) {
        int piv = -1;
        for (int i = r; i < n; ++i) {
            if (R[i].get(c)) { piv = i; break; }
        }
        if (piv < 0) continue;
        std::swap(R[r], R[piv]);
        std::swap(T[r], T[piv]);
        for (int i = 0; i < n; ++i) {
            if (i != r && R[i].get(c)) {
                R[i] = R[i] ^ R[r];
                T[i] = T[i] ^ T[r];
            }
        }
        piv_col.push_back(c);
        ++r;
    }
    out.rk = r;
    out.ker_dim = n - r;
    if (out.ker_dim > 8) return false;

    // For z in rowspace(M): z = sum_{i=0..r-1} z[piv_col[i]] * R[i], and T[i] * M == R[i]!
    // Therefore particular preimage x_p = sum_{i: z[piv_col[i]] == 1} T[i]!
    out.B_rows.assign(n, Bits128{});
    for (int i = 0; i < r; ++i) {
        out.B_rows[piv_col[i]] = T[i];
    }

    // Parity checks for z in rowspace(M): for each non-pivot column fc,
    // z[fc] must equal sum_{i=0..r-1} R[i][fc] * z[piv_col[i]]!
    std::vector<uint8_t> is_piv(n, 0);
    for (int pc : piv_col) is_piv[pc] = 1;
    out.im_checks.clear();
    for (int fc = 0; fc < n; ++fc) {
        if (is_piv[fc]) continue;
        Bits128 chk{};
        chk.set(fc);
        for (int i = 0; i < r; ++i) {
            if (R[i].get(fc)) chk.set(piv_col[i]);
        }
        out.im_checks.push_back(chk);
    }

    // Kernel basis vectors are T[r .. n-1] (since R[r .. n-1] == 0!)
    out.ker_all.clear();
    out.ker_all.push_back(Bits128{});
    for (int i = r; i < n; ++i) {
        size_t cur_sz = out.ker_all.size();
        for (size_t j = 0; j < cur_sz; ++j) {
            out.ker_all.push_back(out.ker_all[j] ^ T[i]);
        }
    }
    out.ker_A.assign(out.ker_all.size(), Bits128{});
    for (size_t idx = 0; idx < out.ker_all.size(); ++idx) {
        Bits128 xA{};
        for (int j = 0; j < n; ++j) {
            if (out.ker_all[idx].get(j)) xA = xA ^ A_rows[j];
        }
        out.ker_A[idx] = xA;
    }
    return true;
}

struct AnchorTask2 {
    int a1 = -1;
    int a2 = -1;
    std::vector<int> pool;
};

static int run_paley_3proj(int n, int d_target, int n_auts, const RunOpts& opts) {
    const int threads = opts.threads;
    const uint64_t max_ops = opts.max_ops;
    auto t0 = std::chrono::steady_clock::now();
    if (n < 2 || n > kMaxN || d_target < 1 || d_target > n || n_auts < 0 || n_auts > 64) {
        printf("FAIL INVALID paley_header\n");
        return 2;
    }
    std::vector<Bits128> A(n);
    std::vector<std::vector<uint8_t>> Amat(n, std::vector<uint8_t>(n, 0));
    for (int i = 0; i < n; ++i) {
        for (int j = 0; j < n; ++j) {
            int v = 0;
            if (!(std::cin >> v) || (v != 0 && v != 1)) {
                printf("FAIL INVALID bad_A_entry\n");
                return 2;
            }
            Amat[i][j] = static_cast<uint8_t>(v);
            if (v) A[i].set(j);
        }
    }
    for (int i = 0; i < n; ++i) {
        if (Amat[i][i] != 0) {
            printf("FAIL INVALID nonzero_diag\n");
            return 2;
        }
        for (int j = i + 1; j < n; ++j) {
            if (Amat[i][j] != Amat[j][i]) {
                printf("FAIL INVALID asymmetric_A\n");
                return 2;
            }
        }
    }

    std::vector<std::vector<int>> aut_gens;
    for (int a = 0; a < n_auts; ++a) {
        std::vector<int> perm(n);
        std::vector<uint8_t> seen(n, 0);
        for (int j = 0; j < n; ++j) {
            if (!(std::cin >> perm[j]) || perm[j] < 0 || perm[j] >= n || seen[perm[j]]) {
                printf("FAIL INVALID bad_aut_perm\n");
                return 2;
            }
            seen[perm[j]] = 1;
        }
        for (int i = 0; i < n; ++i) {
            for (int j = 0; j < n; ++j) {
                if (Amat[perm[i]][perm[j]] != Amat[i][j]) {
                    printf("FAIL INVALID aut_%d_not_preserving_A\n", a);
                    return 2;
                }
            }
        }
        aut_gens.push_back(std::move(perm));
    }

    PermGroup G;
    bool g_timed_out = false;
    if (!G.build(n, aut_gens, kMaxAutGroup, &opts, &g_timed_out)) {
        double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        printf("FAIL TIMEOUT sec=%.4f ops=0 algo=paley_3proj\n", sec);
        return 3;
    }

    // Prepare the 3 binary linear maps: M0 = I, M1 = A, M2 = I ^ A
    std::vector<Bits128> IA(n);
    for (int i = 0; i < n; ++i) {
        IA[i] = A[i];
        IA[i].set(i);
    }
    LinearMapF2 mapA, mapIA;
    if (!analyze_binary_map(A, A, n, mapA) || !analyze_binary_map(IA, A, n, mapIA)) {
        printf("FAIL INVALID large_kernel_dim\n");
        return 2;
    }

    std::atomic<uint64_t> global_ops{0};
    std::atomic<int> fail_status{0};
    std::atomic<int> fail_wt{d_target};
    std::atomic<bool> stop_flag{false};
    const uint64_t flush_thresh = std::min<uint64_t>(4096ULL, max_ops);

    auto record_op_limit = [&]() {
        int expected = 0;
        fail_status.compare_exchange_strong(expected, 4, std::memory_order_relaxed);
        stop_flag.store(true, std::memory_order_relaxed);
    };
    auto record_timeout = [&]() {
        int expected = 0;
        fail_status.compare_exchange_strong(expected, 3, std::memory_order_relaxed);
        stop_flag.store(true, std::memory_order_relaxed);
    };

    auto charge_ops = [&](uint64_t delta) -> bool {
        uint64_t tot = global_ops.fetch_add(delta, std::memory_order_relaxed) + delta;
        if (tot > max_ops) {
            record_op_limit();
            return false;
        }
        return true;
    };

    // Immediately verify all nonzero kernel elements of A and I^A (these correspond to z=0 or y=0!)
    for (size_t idx = 1; idx < mapA.ker_all.size(); ++idx) {
        if ((idx & 255ULL) == 0ULL && deadline_expired(opts)) {
            double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
            printf("FAIL TIMEOUT sec=%.4f ops=%llu algo=paley_3proj_kerA\n",
                   sec, static_cast<unsigned long long>(global_ops.load()));
            return 3;
        }
        if (!charge_ops(1)) {
            printf("FAIL OP_LIMIT ops=%llu limit=%llu algo=paley_3proj_kerA\n",
                   static_cast<unsigned long long>(global_ops.load()), static_cast<unsigned long long>(max_ops));
            return 4;
        }
        int wt = (mapA.ker_all[idx] | mapA.ker_A[idx]).popcount();
        if (wt < d_target) {
            printf("FAIL LOW_WEIGHT wt=%d algo=paley_3proj_kerA\n", wt);
            return 1;
        }
    }
    for (size_t idx = 1; idx < mapIA.ker_all.size(); ++idx) {
        if ((idx & 255ULL) == 0ULL && deadline_expired(opts)) {
            double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
            printf("FAIL TIMEOUT sec=%.4f ops=%llu algo=paley_3proj_kerIA\n",
                   sec, static_cast<unsigned long long>(global_ops.load()));
            return 3;
        }
        if (!charge_ops(1)) {
            printf("FAIL OP_LIMIT ops=%llu limit=%llu algo=paley_3proj_kerIA\n",
                   static_cast<unsigned long long>(global_ops.load()), static_cast<unsigned long long>(max_ops));
            return 4;
        }
        int wt = (mapIA.ker_all[idx] | mapIA.ker_A[idx]).popcount();
        if (wt < d_target) {
            printf("FAIL LOW_WEIGHT wt=%d algo=paley_3proj_kerIA\n", wt);
            return 1;
        }
    }

    const int w_max = (2 * (d_target - 1)) / 3;
    if (w_max <= 0) {
        if (deadline_expired(opts)) {
            double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
            printf("FAIL TIMEOUT sec=%.4f ops=%llu algo=paley_3proj\n",
                   sec, static_cast<unsigned long long>(global_ops.load()));
            return 3;
        }
        if (global_ops.load(std::memory_order_relaxed) > max_ops) {
            printf("FAIL OP_LIMIT ops=%llu limit=%llu algo=paley_3proj\n",
                   static_cast<unsigned long long>(global_ops.load()), static_cast<unsigned long long>(max_ops));
            return 4;
        }
        double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        printf("%s PALEY_3PROJ d=%d pure_to=%d w_max=0 aut_ord=%zu ops=%llu sec=%.4f\n", opts.receipt().c_str(),
               d_target, d_target, G.elems.size(), static_cast<unsigned long long>(global_ops.load()), sec);
        return 0;
    }

    // Build exact 2-anchor orbit tasks for unordered subsets of size 2..w_max under G!
    // Assign every unordered pair {u, v} (u != v) its canonical G-orbit id pair_oid[u][v].
    // Each pair-orbit representative (a1, a2) with orbit id pid ONLY allows pool elements j != a1, a2
    // such that pair_oid[a1][j] >= pid AND pair_oid[a2][j] >= pid (sound: any subset S of size >= 2
    // has a pair {u, v} achieving min_{u<v in S} pair_oid[u][v] = pid; mapping {u, v} -> {a1, a2}
    // via G guarantees every other element j in g(S) satisfies pair_oid[a1][j] >= pid and pair_oid[a2][j] >= pid!).
    std::vector<std::vector<int>> pair_oid(n, std::vector<int>(n, -1));
    std::vector<std::pair<int, int>> pair_reps;
    for (int u = 0; u < n; ++u) {
        for (int v = u + 1; v < n; ++v) {
            if (pair_oid[u][v] != -1) continue;
            int pid = static_cast<int>(pair_reps.size());
            pair_reps.emplace_back(u, v);
            for (const auto& pi : G.elems) {
                int pu = pi[u], pv = pi[v];
                pair_oid[pu][pv] = pid;
                pair_oid[pv][pu] = pid;
            }
        }
    }
    std::vector<AnchorTask2> tasks;
    tasks.reserve(pair_reps.size());
    for (size_t pid = 0; pid < pair_reps.size(); ++pid) {
        int a1 = pair_reps[pid].first;
        int a2 = pair_reps[pid].second;
        std::vector<int> pool;
        for (int j = 0; j < n; ++j) {
            if (j == a1 || j == a2) continue;
            if (pair_oid[a1][j] >= static_cast<int>(pid) && pair_oid[a2][j] >= static_cast<int>(pid)) {
                pool.push_back(j);
            }
        }
        tasks.push_back(AnchorTask2{a1, a2, std::move(pool)});
    }

    // Precompute single-point orbit representatives for w == 1
    std::vector<int> pt_oid(n, -1);
    std::vector<int> pt_reps;
    for (int i = 0; i < n; ++i) {
        if (pt_oid[i] != -1) continue;
        int oid = static_cast<int>(pt_reps.size());
        pt_reps.push_back(i);
        for (const auto& pi : G.elems) pt_oid[pi[i]] = oid;
    }

    // Precompute A_of_B[j] = (B_rows[j]) * A for mapA and mapIA so incremental XOR updates both x_p and x_p*A in O(1)!
    auto precompute_B_A = [&](const LinearMapF2& lm) -> std::vector<Bits128> {
        std::vector<Bits128> ba(n);
        for (int j = 0; j < n; ++j) {
            Bits128 res{};
            for (int c = 0; c < n; ++c) {
                if (lm.B_rows[j].get(c)) res = res ^ A[c];
            }
            ba[j] = res;
        }
        return ba;
    };
    const auto mapA_BA = precompute_B_A(mapA);
    const auto mapIA_BA = precompute_B_A(mapIA);

    // Precompute check-masks per coordinate j (so maintaining image-membership bitmask is a SINGLE XOR per step!)
    auto precompute_chk_masks = [&](const LinearMapF2& lm) -> std::vector<uint32_t> {
        std::vector<uint32_t> cm(n, 0);
        for (int j = 0; j < n; ++j) {
            uint32_t mask = 0;
            for (size_t ci = 0; ci < lm.im_checks.size(); ++ci) {
                if (lm.im_checks[ci].get(j)) mask |= (1U << ci);
            }
            cm[j] = mask;
        }
        return cm;
    };
    const auto mapA_chk = precompute_chk_masks(mapA);
    const auto mapIA_chk = precompute_chk_masks(mapIA);

    // Helper: check weight-1 representatives across all 3 branches
    for (int r0 : pt_reps) {
        if (deadline_expired(opts)) {
            double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
            printf("FAIL TIMEOUT sec=%.4f ops=%llu algo=paley_3proj\n",
                   sec, static_cast<unsigned long long>(global_ops.load()));
            return 3;
        }
        // Branch 0 (x): wt(e_r0 | A[r0])
        if (!charge_ops(1)) {
            printf("FAIL OP_LIMIT ops=%llu limit=%llu algo=paley_3proj_b0\n",
                   static_cast<unsigned long long>(global_ops.load()), static_cast<unsigned long long>(max_ops));
            return 4;
        }
        Bits128 e0{};
        e0.set(r0);
        int wt0 = (e0 | A[r0]).popcount();
        if (wt0 < d_target) {
            printf("FAIL LOW_WEIGHT wt=%d algo=paley_3proj_b0\n", wt0);
            return 1;
        }
        // Branch 1 (z = e_r0)
        if (!charge_ops(1)) {
            printf("FAIL OP_LIMIT ops=%llu limit=%llu algo=paley_3proj_b1\n",
                   static_cast<unsigned long long>(global_ops.load()), static_cast<unsigned long long>(max_ops));
            return 4;
        }
        if (mapA_chk[r0] == 0U) {
            Bits128 xp = mapA.B_rows[r0], xA = mapA_BA[r0];
            for (size_t ki = 0; ki < mapA.ker_all.size(); ++ki) {
                int wt = ((xp ^ mapA.ker_all[ki]) | (xA ^ mapA.ker_A[ki])).popcount();
                if (wt < d_target) {
                    printf("FAIL LOW_WEIGHT wt=%d algo=paley_3proj_b1\n", wt);
                    return 1;
                }
            }
        }
        // Branch 2 (y = e_r0)
        if (!charge_ops(1)) {
            printf("FAIL OP_LIMIT ops=%llu limit=%llu algo=paley_3proj_b2\n",
                   static_cast<unsigned long long>(global_ops.load()), static_cast<unsigned long long>(max_ops));
            return 4;
        }
        if (mapIA_chk[r0] == 0U) {
            Bits128 xp = mapIA.B_rows[r0], xA = mapIA_BA[r0];
            for (size_t ki = 0; ki < mapIA.ker_all.size(); ++ki) {
                int wt = ((xp ^ mapIA.ker_all[ki]) | (xA ^ mapIA.ker_A[ki])).popcount();
                if (wt < d_target) {
                    printf("FAIL LOW_WEIGHT wt=%d algo=paley_3proj_b2\n", wt);
                    return 1;
                }
            }
        }
    }

    // Check weights 2..w_max across all 3 branches using 2-anchor tasks
    auto run_branch = [&](
        int branch_id,
        const std::vector<Bits128>& X_col,
        const std::vector<Bits128>& Z_col,
        const std::vector<uint32_t>* chk_ptr,
        const std::vector<Bits128>* kerX_ptr,
        const std::vector<Bits128>* kerZ_ptr
    ) {
        const size_t n_ker = kerX_ptr ? kerX_ptr->size() : 1;
        for (const auto& task : tasks) {
            if (stop_flag.load(std::memory_order_relaxed)) return;
            if (deadline_expired(opts)) {
                record_timeout();
                return;
            }
            const Bits128 baseX = X_col[task.a1] ^ X_col[task.a2];
            const Bits128 baseZ = Z_col[task.a1] ^ Z_col[task.a2];
            const uint32_t baseChk = chk_ptr ? ((*chk_ptr)[task.a1] ^ (*chk_ptr)[task.a2]) : 0U;

            auto eval_state = [&](const Bits128& cx, const Bits128& cz, uint32_t cchk) -> bool {
                if (cchk != 0U) return true;
                if (n_ker == 1) {
                    int wt = (cx | cz).popcount();
                    if (wt < d_target) {
                        fail_wt.store(wt, std::memory_order_relaxed);
                        fail_status.store(1, std::memory_order_relaxed);
                        stop_flag.store(true, std::memory_order_relaxed);
                        return false;
                    }
                    return true;
                }
                for (size_t ki = 0; ki < n_ker; ++ki) {
                    int wt = ((cx ^ (*kerX_ptr)[ki]) | (cz ^ (*kerZ_ptr)[ki])).popcount();
                    if (wt < d_target) {
                        fail_wt.store(wt, std::memory_order_relaxed);
                        fail_status.store(1, std::memory_order_relaxed);
                        stop_flag.store(true, std::memory_order_relaxed);
                        return false;
                    }
                }
                return true;
            };

            // Weight 2 (0 extra elements from pool)
            if (!charge_ops(1)) return;
            if (!eval_state(baseX, baseZ, baseChk)) return;
            if (w_max <= 2 || task.pool.empty()) continue;

            const int P = static_cast<int>(task.pool.size());
            const int max_extra = std::min(w_max - 2, P);
            std::vector<Bits128> pX(P), pZ(P);
            std::vector<uint32_t> pChk(P, 0);
            for (int i = 0; i < P; ++i) {
                int j = task.pool[i];
                pX[i] = X_col[j];
                pZ[i] = Z_col[j];
                if (chk_ptr) pChk[i] = (*chk_ptr)[j];
            }

            // Parallelize over first chosen pool index i0 in [0..P-1]
            std::atomic<int> next_i0{0};
            const int n_workers = (P < 4) ? 1 : std::max(1, std::min(threads, P));

            auto worker = [&]() {
                uint64_t l_ops = 0;
                auto flush_ops = [&]() -> bool {
                    if (l_ops > 0) {
                        uint64_t tot = global_ops.fetch_add(l_ops, std::memory_order_relaxed) + l_ops;
                        l_ops = 0;
                        if (tot > max_ops) {
                            record_op_limit();
                            return false;
                        }
                    }
                    if (opts.has_deadline && std::chrono::steady_clock::now() >= opts.deadline_tp) {
                        record_timeout();
                        return false;
                    }
                    return !stop_flag.load(std::memory_order_relaxed);
                };

                auto dfs = [&](auto& self, int depth, int start, Bits128 cx, Bits128 cz, uint32_t cchk) -> void {
                    if (stop_flag.load(std::memory_order_relaxed)) return;
                    if (depth == max_extra) {
                        for (int idx = start; idx < P; ++idx) {
                            ++l_ops;
                            uint32_t nc = cchk ^ pChk[idx];
                            if (nc == 0U) {
                                Bits128 nx = cx ^ pX[idx];
                                Bits128 nz = cz ^ pZ[idx];
                                if (!eval_state(nx, nz, 0U)) return;
                            }
                            if (l_ops >= flush_thresh && !flush_ops()) return;
                        }
                        return;
                    }
                    for (int idx = start; idx < P; ++idx) {
                        Bits128 nx = cx ^ pX[idx];
                        Bits128 nz = cz ^ pZ[idx];
                        uint32_t nc = cchk ^ pChk[idx];
                        ++l_ops;
                        if (nc == 0U && !eval_state(nx, nz, 0U)) return;
                        if (l_ops >= flush_thresh && !flush_ops()) return;
                        if (idx + 1 < P) {
                            self(self, depth + 1, idx + 1, nx, nz, nc);
                            if (stop_flag.load(std::memory_order_relaxed)) return;
                        }
                    }
                };

                while (!stop_flag.load(std::memory_order_relaxed)) {
                    int i0 = next_i0.fetch_add(1, std::memory_order_relaxed);
                    if (i0 >= P) break;
                    Bits128 nx = baseX ^ pX[i0];
                    Bits128 nz = baseZ ^ pZ[i0];
                    uint32_t nc = baseChk ^ pChk[i0];
                    ++l_ops;
                    if (nc == 0U && !eval_state(nx, nz, 0U)) break;
                    if (l_ops >= flush_thresh && !flush_ops()) break;
                    if (max_extra >= 2 && i0 + 1 < P) {
                        dfs(dfs, 2, i0 + 1, nx, nz, nc);
                    }
                }
                if (l_ops > 0) {
                    uint64_t tot = global_ops.fetch_add(l_ops, std::memory_order_relaxed) + l_ops;
                    if (tot > max_ops) record_op_limit();
                }
                if (deadline_expired(opts)) {
                    record_timeout();
                }
            };

            if (n_workers == 1) {
                worker();
            } else {
                std::vector<std::thread> ths;
                ths.reserve(n_workers);
                for (int tw = 0; tw < n_workers; ++tw) ths.emplace_back(worker);
                for (auto& th : ths) th.join();
            }
        }
        (void)branch_id;
    };

    if (w_max >= 2) {
        std::vector<Bits128> I_rows(n);
        for (int i = 0; i < n; ++i) I_rows[i].set(i);

        run_branch(0, I_rows, A, nullptr, nullptr, nullptr);
        if (!stop_flag.load(std::memory_order_relaxed)) {
            run_branch(1, mapA.B_rows, mapA_BA, &mapA_chk, &mapA.ker_all, &mapA.ker_A);
        }
        if (!stop_flag.load(std::memory_order_relaxed)) {
            run_branch(2, mapIA.B_rows, mapIA_BA, &mapIA_chk, &mapIA.ker_all, &mapIA.ker_A);
        }
    }

    int st = fail_status.load(std::memory_order_relaxed);
    if (st == 1) {
        printf("FAIL LOW_WEIGHT wt=%d algo=paley_3proj\n", fail_wt.load(std::memory_order_relaxed));
        return 1;
    }
    if (st == 3 || deadline_expired(opts)) {
        double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        printf("FAIL TIMEOUT sec=%.4f ops=%llu algo=paley_3proj\n",
               sec, static_cast<unsigned long long>(global_ops.load()));
        return 3;
    }
    if (st == 4 || global_ops.load(std::memory_order_relaxed) > max_ops) {
        printf("FAIL OP_LIMIT ops=%llu limit=%llu algo=paley_3proj\n",
               static_cast<unsigned long long>(global_ops.load()), static_cast<unsigned long long>(max_ops));
        return 4;
    }
    double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    printf("%s PALEY_3PROJ d=%d pure_to=%d w_max=%d aut_ord=%zu tasks=%zu ops=%llu sec=%.4f\n", opts.receipt().c_str(),
           d_target, d_target, w_max, G.elems.size(), tasks.size(),
           static_cast<unsigned long long>(global_ops.load()), sec);
    return 0;
}

}  // namespace

static int run(int argc, char** argv, RunOpts& opts) {
    int timeout_sec = 0;
    int timeout_ms = 0;
    bool has_timeout_sec = false;
    bool has_timeout_ms = false;
    for (int i = 1; i < argc; ++i) {
        std::string arg = argv[i];
        if (arg == "--threads" && i + 1 < argc) {
            if (!parse_int_strict(argv[++i], opts.threads) || opts.threads < 1 || opts.threads > 6) {
                printf("FAIL INVALID bad_threads\n");
                return 2;
            }
        } else if (arg == "--max-ops" && i + 1 < argc) {
            if (!parse_u64_strict(argv[++i], opts.max_ops) || opts.max_ops == 0) {
                printf("FAIL INVALID bad_max_ops\n");
                return 2;
            }
        } else if (arg == "--timeout-sec" && i + 1 < argc) {
            if (!parse_int_strict(argv[++i], timeout_sec) || timeout_sec < 0 || timeout_sec > 86400) {
                printf("FAIL INVALID bad_timeout_sec\n");
                return 2;
            }
            has_timeout_sec = true;
        } else if (arg == "--timeout-ms" && i + 1 < argc) {
            if (!parse_int_strict(argv[++i], timeout_ms) || timeout_ms < 0 || timeout_ms > 86400000) {
                printf("FAIL INVALID bad_timeout_ms\n");
                return 2;
            }
            has_timeout_ms = true;
        } else if (arg == "--part" && i + 2 < argc) {
            if (opts.parts != 1 || !parse_int_strict(argv[++i], opts.part)
                    || !parse_int_strict(argv[++i], opts.parts) || opts.parts < 2
                    || opts.parts > 256 || opts.part < 0 || opts.part >= opts.parts) {
                printf("FAIL INVALID bad_part\n");
                return 2;
            }
        } else if (arg == "--force-scalar") {
            opts.force_scalar = true;
        } else if (arg == "--force-cpu") {
            opts.force_cpu = true;
        } else if (arg == "--gpu") {
            opts.use_gpu = true;
        } else {
            printf("FAIL INVALID unknown_arg\n");
            return 2;
        }
    }
    if (opts.use_gpu && (opts.force_cpu || opts.force_scalar || opts.parts != 1)) {
        printf("FAIL INVALID conflicting_backend_flags\n");
        return 2;
    }
    if (!has_timeout_sec && !has_timeout_ms) {
        timeout_sec = kDefaultTimeoutSec;
    }
    if (timeout_ms > 0) {
        opts.has_deadline = true;
        opts.deadline_tp = std::chrono::steady_clock::now() + std::chrono::milliseconds(timeout_ms);
    } else if (timeout_sec > 0) {
        opts.has_deadline = true;
        opts.deadline_tp = std::chrono::steady_clock::now() + std::chrono::seconds(timeout_sec);
    }
    if (opts.use_gpu) {
#if W17_HAS_METAL
        if (reslock_blocks_gpu()) {
            printf("FAIL INVALID reslock_gpu_lease_required\n");
            return 2;
        }
        auto t_init = std::chrono::steady_clock::now();
        if (!w17_metal_init(argc > 0 ? argv[0] : "")) {
            printf("FAIL INVALID metal_init_failed\n");
            return 2;
        }
        if (deadline_expired(opts)) {
            double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_init).count();
            printf("FAIL TIMEOUT sec=%.4f ops=0 algo=metal_init\n", sec);
            return 3;
        }
#else
        printf("FAIL INVALID metal_not_compiled\n");
        return 2;
#endif
    }

    std::string mode;
    if (!(std::cin >> mode)) {
        printf("FAIL INVALID empty_stdin\n");
        return 2;
    }
    if (mode == "HERMITIAN_2TRANS_SYMBZ" || mode == "HERMITIAN_2TRANS_SYMBZ_V2" || mode == "HERMITIAN_2TRANS_SYMBZ_V3") {
        bool prime_frob = (mode == "HERMITIAN_2TRANS_SYMBZ_V3");
        bool is_v2 = (mode == "HERMITIAN_2TRANS_SYMBZ_V2" || prime_frob);
        int p, m, n, d_target, has_swap, n_trans, n_stab, stab_pt, n_h, n_aut = 0;
        if (!(std::cin >> p >> m >> n >> d_target >> has_swap >> n_trans >> n_stab >> stab_pt >> n_h) ||
            (is_v2 && !(std::cin >> n_aut))) {
            printf("FAIL INVALID hermitian_header\n");
            return 2;
        }
        return run_hermitian_symbz_core(
            true, is_v2, prime_frob, p, m, n, d_target, has_swap, n_trans, n_stab, stab_pt, n_h, n_aut, opts
        );
    }
    if (mode == "HERMITIAN_2INF_SYMBZ" || mode == "HERMITIAN_2INF_SYMBZ_V2" || mode == "HERMITIAN_2INF_SYMBZ_V3") {
        bool prime_frob = (mode == "HERMITIAN_2INF_SYMBZ_V3");
        bool is_v2 = (mode == "HERMITIAN_2INF_SYMBZ_V2" || prime_frob);
        int p, m, n, d_target, has_swap, n_h, n_aut = 0;
        if (!(std::cin >> p >> m >> n >> d_target >> has_swap >> n_h) ||
            (is_v2 && !(std::cin >> n_aut))) {
            printf("FAIL INVALID hermitian_2inf_header\n");
            return 2;
        }
        return run_hermitian_symbz_core(
            false, is_v2, prime_frob, p, m, n, d_target, has_swap, 0, 0, 0, n_h, n_aut, opts
        );
    }
    if (mode == "HERMITIAN_ORBIT_BZ" || mode == "HERMITIAN_ORBIT_BZ_V2" || mode == "HERMITIAN_ORBIT_BZ_V3") {
        bool prime_frob = (mode == "HERMITIAN_ORBIT_BZ_V3");
        bool is_v2 = (mode == "HERMITIAN_ORBIT_BZ_V2" || prime_frob);
        int p, m, n, k_q, d_target, n_info, n_cover;
        if (!(std::cin >> p >> m >> n >> k_q >> d_target >> n_info >> n_cover)) {
            printf("FAIL INVALID hermitian_orbit_header\n");
            return 2;
        }
        return run_hermitian_orbit_bz(is_v2, prime_frob, p, m, n, k_q, d_target, n_info, n_cover, opts);
    }
    if (mode == "LINEAR_ORBIT_BZ" || mode == "LINEAR_ORBIT_BZ_V2" || mode == "LINEAR_ORBIT_BZ_V3") {
        bool prime_frob = (mode == "LINEAR_ORBIT_BZ_V3");
        bool is_v2 = (mode == "LINEAR_ORBIT_BZ_V2" || prime_frob);
        int p, m, n, r_H, d_target, n_info, n_cover;
        if (!(std::cin >> p >> m >> n >> r_H >> d_target >> n_info >> n_cover)) {
            printf("FAIL INVALID linear_orbit_header\n");
            return 2;
        }
        return run_linear_orbit_bz(is_v2, prime_frob, p, m, n, r_H, d_target, n_info, n_cover, opts);
    }
    if (mode == "HERMITIAN_CX_ORBIT_BZ" || mode == "HERMITIAN_CX_ORBIT_BZ_V2" || mode == "HERMITIAN_CX_ORBIT_BZ_V3") {
        bool prime_frob = (mode == "HERMITIAN_CX_ORBIT_BZ_V3");
        bool is_v2 = (mode == "HERMITIAN_CX_ORBIT_BZ_V2" || prime_frob);
        int p, m, n, k_q, d_target, pure_to, is_pure, n_base, r_0, e, d_1, d_2, aux_type, n_a, d_a;
        if (!(std::cin >> p >> m >> n >> k_q >> d_target >> pure_to >> is_pure
                       >> n_base >> r_0 >> e >> d_1 >> d_2 >> aux_type >> n_a >> d_a)) {
            printf("FAIL INVALID hermitian_cx_header\n");
            return 2;
        }
        return run_hermitian_cx_orbit_bz(
            is_v2, prime_frob, p, m, n, k_q, d_target, pure_to, is_pure,
            n_base, r_0, e, d_1, d_2, aux_type, n_a, d_a,
            opts
        );
    }
    if (mode == "HERMITIAN_PLOTKIN_DOUBLE") {
        int p, m, n, d_target, n_base, r_H, omega, d_dual, d_stab;
        if (!(std::cin >> p >> m >> n >> d_target >> n_base >> r_H >> omega >> d_dual >> d_stab)) {
            printf("FAIL INVALID hermitian_plotkin_header\n");
            return 2;
        }
        return run_hermitian_plotkin_double(p, m, n, d_target, n_base, r_H, omega, d_dual, d_stab, opts);
    }
    if (mode == "HERMITIAN_PLOTKIN_CX") {
        int p, m, n, d_target, n_base, r_A, r_ext, omega, d_HB, d_HA, d_SB, d_SA;
        if (!(std::cin >> p >> m >> n >> d_target >> n_base >> r_A >> r_ext >> omega >> d_HB >> d_HA >> d_SB >> d_SA)) {
            printf("FAIL INVALID hermitian_plotkin_cx_header\n");
            return 2;
        }
        return run_hermitian_plotkin_cx(p, m, n, d_target, n_base, r_A, r_ext, omega, d_HB, d_HA, d_SB, d_SA, opts);
    }
    if (mode == "PALEY_3PROJ") {
        int n, d_target, n_auts;
        if (!(std::cin >> n >> d_target >> n_auts)) {
            printf("FAIL INVALID paley_header\n");
            return 2;
        }
        return run_paley_3proj(n, d_target, n_auts, opts);
    }
    printf("FAIL INVALID unknown_mode\n");
    return 2;
}

int main(int argc, char** argv) {
    RunOpts opts;
    const int status = run(argc, argv, opts);
    // A partial run must never satisfy the full command or a legacy checker.
    return (status == 0 && opts.parts > 1) ? 6 : status;
}
