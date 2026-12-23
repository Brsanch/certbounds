// Standalone raw F_p-symplectic stabilizer distance verifier.
//
// Input protocol (batch mode on stdin):
//   BLOCK_SYMP <id> <p> <m> <n> <k> <d_target> <timeout_sec>
//   <r rows, each with 2*m*n integers in [0, p), r = m*(n - k)>
//
// Row format is explicit block form H = [H_X | H_Z] over F_p, where qudit i
// (0 <= i < n) occupies columns [i*m, (i+1)*m) of H_X and columns [i*m, (i+1)*m)
// of H_Z. Exact checks performed from raw H only:
//   1. p prime (2 <= p <= 251), q = p^m, 1 <= n <= 256, 2*m*n <= 1024,
//      0 <= k <= n, 1 <= d_target <= n + 1, entries strictly in [0, p).
//   2. Full F_p row rank: rank(H) == r = m*(n - k).
//   3. Symplectic isotropy: H_X * H_Z^T - H_Z * H_X^T == 0 (mod p).
//   4. Exact minimum distance >= d_target and exact purity flag (is_pure = 1
//      iff no nonzero stabilizer element has qudit Hamming weight < d_target):
//        - Mode A (gray):    projective enumeration of N(S) (bit-packed for p=2)
//        - Mode B (bz):      site-block Brouwer-Zimmermann on N(S) (bit-packed p=2)
//        - Mode C (subsets): incremental C(n, d_target - 1) site-block rank-duality DFS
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
#include <string>
#include <type_traits>
#include <vector>

namespace {

constexpr int MAX_N = 256;
constexpr int MAX_P = 251;
constexpr int MAX_FP_COLS = 1024;
constexpr int MAX_FP_WORDS = (MAX_FP_COLS + 63) / 64;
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

    bool init(int prime) {
        if (prime < 2 || prime > MAX_P || !is_prime_int(prime)) return false;
        p = prime;
        inv.assign(static_cast<size_t>(p), 0);
        neg.assign(static_cast<size_t>(p), 0);
        add.assign(static_cast<size_t>(p), std::vector<uint16_t>(static_cast<size_t>(p), 0));
        sub.assign(static_cast<size_t>(p), std::vector<uint16_t>(static_cast<size_t>(p), 0));
        mul.assign(static_cast<size_t>(p), std::vector<uint16_t>(static_cast<size_t>(p), 0));
        for (int a = 0; a < p; ++a) {
            neg[a] = static_cast<uint16_t>((p - a) % p);
            for (int b = 0; b < p; ++b) {
                add[a][b] = static_cast<uint16_t>((a + b) % p);
                sub[a][b] = static_cast<uint16_t>((a - b + p) % p);
                mul[a][b] = static_cast<uint16_t>((a * b) % p);
                if (a > 0 && (a * b) % p == 1) inv[a] = static_cast<uint16_t>(b);
            }
        }
        return true;
    }
};

using Mat = std::vector<std::vector<uint16_t>>;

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

// Site s occupies bits [s * 2m, (s + 1) * 2m).
static inline int qudit_wt_p2_early(const BitVec& v, int n, int two_m, int nw, int d_target) {
    if (two_m == 2) {
        int wt = 0;
        for (int i = 0; i < nw; ++i) {
            uint64_t x = v.w[i];
            x = (x | (x >> 1)) & 0x5555555555555555ULL;
            wt += __builtin_popcountll(x);
            if (wt >= d_target) return wt;
        }
        return wt;
    }
    if (two_m == 4) {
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
    if (two_m < 64) {
        uint64_t site_mask = (1ULL << two_m) - 1ULL;
        for (int s = 0; s < n; ++s) {
            int bit0 = s * two_m;
            int wi = bit0 >> 6;
            int off = bit0 & 63;
            uint64_t chunk = (v.w[wi] >> off);
            if (off + two_m > 64 && wi + 1 < nw) {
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
        int bit0 = s * two_m;
        bool nonzero = false;
        for (int o = 0; o < two_m; ++o) {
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

static void process_one(
    const std::string& id,
    int p,
    int m,
    int n,
    int k_val,
    int d_target,
    double timeout_sec,
    const Mat& H_block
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

    if (d_target <= 1) {
        std::printf("%s PASS mode=trivial is_pure=1 ops=0 sec=%.6f\n", id.c_str(), elapsed());
        return;
    }
    if (r_fp == 0) {
        std::printf("%s FAIL stage=dist mode=trivial sec=%.6f msg=wt_1\n", id.c_str(), elapsed());
        return;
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

    // Construct symplectic normalizer N(S) = {v : G Omega v^T = 0}.
    Mat H_symp(static_cast<size_t>(r_fp), std::vector<uint16_t>(static_cast<size_t>(ncols), 0));
    for (int r = 0; r < r_fp; ++r) {
        for (int j = 0; j < ncols; j += 2) {
            H_symp[r][j] = Fp_obj.neg[G[r][j + 1]];
            H_symp[r][j + 1] = G[r][j];
        }
    }
    Mat G_N = compute_nullspace(Fp_obj, H_symp, r_fp, ncols);
    int r_perp = ncols - r_fp;
    bool check_S = (k_val >= 1);
    bool is_pure = true;
    int nw = (ncols + 63) / 64;

    uint64_t est_proj = safe_proj_count(p, r_perp);
    int w_sub = d_target - 1;
    uint64_t est_comb = safe_comb(n, w_sub);

    struct SiteBZMat {
        Mat G;
        std::vector<BitVec> B;
        int r_j = 0;
        std::vector<int> counts_desc;
    };

    auto build_site_bz = [&](bool col_major) -> std::vector<SiteBZMat> {
        std::vector<SiteBZMat> mats;
        std::vector<bool> used_site(static_cast<size_t>(n), false);
        int used_cnt = 0;
        while (used_cnt < n) {
            std::vector<int> col_order;
            col_order.reserve(static_cast<size_t>(ncols));
            if (col_major) {
                for (int o = 0; o < two_m; ++o) {
                    for (int s = 0; s < n; ++s) {
                        if (!used_site[s]) col_order.push_back(s * two_m + o);
                    }
                }
            } else {
                for (int s = 0; s < n; ++s) {
                    if (!used_site[s]) {
                        for (int o = 0; o < two_m; ++o) col_order.push_back(s * two_m + o);
                    }
                }
            }
            for (int s = 0; s < n; ++s) {
                if (used_site[s]) {
                    for (int o = 0; o < two_m; ++o) col_order.push_back(s * two_m + o);
                }
            }
            Mat Mj = G_N;
            std::vector<int> pivs;
            rref_ordered(Fp_obj, Mj, r_perp, ncols, col_order, pivs);
            int r_j = 0;
            std::vector<int> site_cnt(static_cast<size_t>(n), 0);
            for (int pc : pivs) {
                int s = pc / two_m;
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
            if (p == 2) {
                bm.B.resize(static_cast<size_t>(r_perp));
                for (int i = 0; i < r_perp; ++i) {
                    bm.B[i].clear();
                    for (int c = 0; c < ncols; ++c) {
                        if (bm.G[i][c]) bm.B[i].set(c);
                    }
                }
            }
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

    std::vector<SiteBZMat> bz1 = build_site_bz(false);
    std::vector<SiteBZMat> bz2 = build_site_bz(true);
    int w1 = 0, j1 = 0, w2 = 0, j2 = 0;
    uint64_t ops1 = INF_OPS, ops2 = INF_OPS;
    bool ok1 = plan_site_bz(bz1, w1, j1, ops1);
    bool ok2 = plan_site_bz(bz2, w2, j2, ops2);

    std::vector<SiteBZMat> best_bz;
    int w_stop = 0, j_stop = 0;
    uint64_t est_bz = INF_OPS;
    bool bz_feasible = false;
    if (ok1 && (!ok2 || ops1 <= ops2)) {
        best_bz = std::move(bz1);
        w_stop = w1;
        j_stop = j1;
        est_bz = ops1;
        bz_feasible = true;
    } else if (ok2) {
        best_bz = std::move(bz2);
        w_stop = w2;
        j_stop = j2;
        est_bz = ops2;
        bz_feasible = true;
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
    }

    double rate_proj = (p == 2) ? 3.2e8 : 4.0e7;
    double rate_bz = (p == 2) ? 3.2e8 : 4.0e7;
    double rate_comb = (p == 2)
        ? (m == 1 ? 1.6e7 : (m == 2 ? 7.0e6 : 4.0e6))
        : (m == 1 ? 3.0e6 : 1.5e6);

    double t_proj = (est_proj >= INF_OPS) ? 1e30 : static_cast<double>(est_proj) / rate_proj;
    double t_bz = (!bz_feasible || est_bz >= INF_OPS) ? 1e30 : static_cast<double>(est_bz) / rate_bz;
    double t_comb = (est_comb >= INF_OPS) ? 1e30 : static_cast<double>(est_comb) / rate_comb;

    std::string chosen = "subsets";
    if (est_proj <= GRAY_FAST_LIMIT && t_proj <= t_bz && t_proj <= t_comb) {
        chosen = "gray";
    } else if (bz_feasible && t_bz <= t_comb) {
        chosen = "bz";
    }

    std::vector<BitVec> S_bvec;
    if (p == 2 && check_S) {
        S_bvec.resize(static_cast<size_t>(r_fp));
        for (int i = 0; i < r_fp; ++i) {
            S_bvec[i].clear();
            for (int c = 0; c < ncols; ++c) {
                if (S_rref[i][c]) S_bvec[i].set(c);
            }
        }
    }

    uint64_t ops = 0;
    bool timed_out = false;
    bool failed = false;
    int fail_wt = -1;
    bool fail_self_dual = false;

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
                    timed_out = true;
                    break;
                }
                int bit = __builtin_ctzll(step);
                for (int w = 0; w < nw; ++w) cur.w[w] ^= gn_b[bit].w[w];
                ++ops;
                int wt = qudit_wt_p2_early(cur, n, two_m, nw, d_target);
                if (wt < d_target) {
                    if (!check_S || !in_rowspace_p2(cur, S_bvec, S_pivs, nw)) {
                        failed = true;
                        fail_wt = wt;
                        break;
                    }
                    is_pure = false;
                }
            }
        } else {
            uint16_t buf[MAX_FP_COLS]{};
            auto qudit_wt_fp = [&](const uint16_t* v) -> int {
                int wt = 0;
                for (int s = 0; s < n; ++s) {
                    const uint16_t* blk = v + s * two_m;
                    for (int o = 0; o < two_m; ++o) {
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
                if (failed || timed_out) return;
                if (idx < 0) {
                    ++ops;
                    if ((ops & 0x3FFFFULL) == 0 && std::chrono::steady_clock::now() >= deadline) {
                        timed_out = true;
                        return;
                    }
                    int wt = qudit_wt_fp(buf);
                    if (wt < d_target) {
                        if (!check_S || !in_rowspace_rref(Fp_obj, S_rref, S_pivs, ncols, buf)) {
                            failed = true;
                            fail_wt = wt;
                            return;
                        }
                        is_pure = false;
                    }
                    return;
                }
                uint16_t saved[MAX_FP_COLS];
                std::memcpy(saved, buf, sizeof(uint16_t) * static_cast<size_t>(ncols));
                self(self, idx - 1);
                if (failed || timed_out) return;
                const auto& grow = G_N[idx];
                for (int val = 1; val < p; ++val) {
                    const auto& mv = Fp_obj.mul[val];
                    for (int c = 0; c < ncols; ++c) {
                        buf[c] = Fp_obj.add[saved[c]][mv[grow[c]]];
                    }
                    self(self, idx - 1);
                    if (failed || timed_out) return;
                }
                std::memcpy(buf, saved, sizeof(uint16_t) * static_cast<size_t>(ncols));
            };
            for (int msb = 0; msb < r_perp && !failed && !timed_out; ++msb) {
                std::memcpy(buf, G_N[msb].data(), sizeof(uint16_t) * static_cast<size_t>(ncols));
                dfs_enum(dfs_enum, msb - 1);
            }
        }
    } else if (chosen == "bz") {
        int L = static_cast<int>(best_bz.size());
        for (int w = 1; w <= w_stop && !failed && !timed_out; ++w) {
            int j_lim = (w == w_stop) ? (j_stop + 1) : L;
            for (int j = 0; j < j_lim && !failed && !timed_out; ++j) {
                const SiteBZMat& bm = best_bz[j];
                if (p == 2) {
                    auto dfs_q2 = [&](auto& self, int depth, int start, const BitVec& cur) -> void {
                        if (failed || timed_out) return;
                        int end = r_perp - (w - depth);
                        if (depth + 1 == w) {
                            if ((ops & 0xFFFFFULL) == 0 && std::chrono::steady_clock::now() >= deadline) {
                                timed_out = true;
                                return;
                            }
                            BitVec v;
                            for (int i = start; i <= end; ++i) {
                                xor_into(v, cur, bm.B[i], nw);
                                ++ops;
                                int wt = qudit_wt_p2_early(v, n, two_m, nw, d_target);
                                if (wt < d_target) {
                                    if (!check_S || !in_rowspace_p2(v, S_bvec, S_pivs, nw)) {
                                        failed = true;
                                        fail_wt = wt;
                                        return;
                                    }
                                    is_pure = false;
                                }
                            }
                        } else {
                            BitVec nxt;
                            for (int i = start; i <= end; ++i) {
                                xor_into(nxt, cur, bm.B[i], nw);
                                self(self, depth + 1, i + 1, nxt);
                                if (failed || timed_out) return;
                            }
                        }
                    };
                    BitVec zero{};
                    dfs_q2(dfs_q2, 0, 0, zero);
                } else {
                    uint16_t cur[MAX_FP_COLS]{};
                    auto qudit_wt_fp = [&](const uint16_t* v) -> int {
                        int wt = 0;
                        for (int s = 0; s < n; ++s) {
                            const uint16_t* blk = v + s * two_m;
                            for (int o = 0; o < two_m; ++o) {
                                if (blk[o]) {
                                    ++wt;
                                    if (wt >= d_target) return wt;
                                    break;
                                }
                            }
                        }
                        return wt;
                    };
                    auto dfs_fp = [&](auto& self, int depth, int start) -> void {
                        if (failed || timed_out) return;
                        int end = r_perp - (w - depth);
                        uint16_t saved[MAX_FP_COLS];
                        std::memcpy(saved, cur, sizeof(uint16_t) * static_cast<size_t>(ncols));
                        int val_end = (depth == 0) ? 1 : (p - 1);
                        for (int i = start; i <= end && !failed && !timed_out; ++i) {
                            const auto& grow = bm.G[i];
                            for (int val = 1; val <= val_end && !failed && !timed_out; ++val) {
                                const auto& mv = Fp_obj.mul[val];
                                for (int c = 0; c < ncols; ++c) {
                                    cur[c] = Fp_obj.add[saved[c]][mv[grow[c]]];
                                }
                                if (depth + 1 == w) {
                                    ++ops;
                                    if ((ops & 0x3FFFFULL) == 0 && std::chrono::steady_clock::now() >= deadline) {
                                        timed_out = true;
                                        return;
                                    }
                                    int wt = qudit_wt_fp(cur);
                                    if (wt < d_target) {
                                        if (!check_S || !in_rowspace_rref(Fp_obj, S_rref, S_pivs, ncols, cur)) {
                                            failed = true;
                                            fail_wt = wt;
                                            return;
                                        }
                                        is_pure = false;
                                    }
                                } else {
                                    self(self, depth + 1, i + 1);
                                }
                            }
                        }
                        std::memcpy(cur, saved, sizeof(uint16_t) * static_cast<size_t>(ncols));
                    };
                    dfs_fp(dfs_fp, 0, 0);
                }
            }
        }
    } else {
        // Mode C: C(n, d_target - 1) incremental site-block rank-duality DFS.
        // For every subset T of size t = |T| <= d_target - 1:
        //   dim(N(S)_T) = 2*m*t - rank(G_T),  dim(S_T) = 2*m*t - rank(K_T).
        //   No logical operator on T <=> rank(G_T) >= rank(K_T).
        //   For k == 0, no nonzero stabilizer on T <=> rank(K_T) == 2*m*t.
        //   Code is pure to d_target <=> rank(G_T) == 2*m*t for all |T| = d_target - 1.
        Mat K(static_cast<size_t>(r_perp), std::vector<uint16_t>(static_cast<size_t>(ncols), 0));
        for (int r = 0; r < r_perp; ++r) {
            for (int j = 0; j < ncols; j += 2) {
                K[r][j] = Fp_obj.neg[G_N[r][j + 1]];
                K[r][j + 1] = G_N[r][j];
            }
        }
        if (p == 2) {
            int words_G = (r_fp + 63) / 64;
            int words_K = (r_perp + 63) / 64;
            std::vector<std::array<uint64_t, MAX_FP_WORDS>> g_cols(static_cast<size_t>(ncols));
            std::vector<std::array<uint64_t, MAX_FP_WORDS>> k_cols(static_cast<size_t>(ncols));
            for (int c = 0; c < ncols; ++c) {
                g_cols[c].fill(0);
                k_cols[c].fill(0);
                for (int r = 0; r < r_fp; ++r) {
                    if (G[r][c]) g_cols[c][r >> 6] |= (1ULL << (r & 63));
                }
                for (int r = 0; r < r_perp; ++r) {
                    if (K[r][c]) k_cols[c][r >> 6] |= (1ULL << (r & 63));
                }
            }
            int max_b = two_m * w_sub;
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

            // Exact bit-packed Schur-complement Mode C DFS for p == 2.
            // Preallocate one row-major BitVec buffer per depth level.
            std::vector<std::vector<BitVec>> schur_p2(static_cast<size_t>(w_sub + 1));
            for (int d = 0; d <= w_sub; ++d) {
                schur_p2[static_cast<size_t>(d)].resize(static_cast<size_t>(r_fp));
            }
            for (int r = 0; r < r_fp; ++r) {
                schur_p2[0][static_cast<size_t>(r)].clear();
                for (int c = 0; c < ncols; ++c) {
                    if (G[r][c]) schur_p2[0][static_cast<size_t>(r)].set(c);
                }
            }
            std::vector<BitVec> leaf_tmp(static_cast<size_t>(r_fp));
            std::vector<std::vector<uint64_t>> col64_buf(static_cast<size_t>(w_sub + 1), std::vector<uint64_t>(static_cast<size_t>(ncols), 0ULL));
            int prefix_sites[MAX_N];

            // Compute exact rank(K_T) on demand strictly when rank(G_T) < 2*m*|T|.
            // When rank(G_T) == 2*m*|T|, exact duality forces rank(K_T) == 2*m*|T|.
            auto compute_k_rank_for_prefix = [&](int len_sites) -> int {
                int rk = 0;
                for (int si = 0; si < len_sites; ++si) {
                    int base_c = prefix_sites[si] * two_m;
                    for (int o = 0; o < two_m; ++o) {
                        bool save_now = (si + 1 < len_sites) || (o + 1 < two_m);
                        push_bitcol(k_cols[base_c + o], words_K, bas_K, piv_K_w, piv_K_m, rk, save_now);
                    }
                }
                return rk;
            };

            // Branchless column-major 64-bit Schur-complement DFS once D_G <= 64.
            // Eliminating pivot bit m_o with residual r_o = v ^ m_o applies the exact
            // invertible F_2 row transform (I + r_o e_{p_o}^T) and drops row p_o in place.
            auto dfs_p2_col64 = [&](auto& self, int depth, int start, int rk_G, const uint64_t* C) -> void {
                if (failed || timed_out) return;
                int rem = w_sub - depth;
                int end = n - rem;
                bool is_leaf = (depth + 1 == w_sub);
                int exp_cols = two_m * (depth + 1);
                if (is_leaf) {
                    bool prefix_full = (rk_G == two_m * depth);
                    uint64_t lb[16];
                    uint64_t lpm[16];
                    for (int s = start; s <= end; ++s) {
                        if (((ops & 0xFFFFULL) == 0) && std::chrono::steady_clock::now() >= deadline) {
                            timed_out = true;
                            return;
                        }
                        int base_c = s * two_m;
                        int rk = 0;
                        for (int o = 0; o < two_m; ++o) {
                            uint64_t v = C[base_c + o];
                            for (int i = 0; i < rk; ++i) {
                                v ^= lb[i] & ((v & lpm[i]) ? ~0ULL : 0ULL);
                            }
                            if (v) {
                                if (o + 1 < two_m) {
                                    lb[rk] = v;
                                    lpm[rk] = 1ULL << __builtin_ctzll(v);
                                }
                                ++rk;
                            }
                        }
                        if (prefix_full && rk == two_m) {
                            ++ops;
                            continue;
                        }
                        int n_rkG = rk_G + rk;
                        if (n_rkG < exp_cols) is_pure = false;
                        prefix_sites[depth] = s;
                        int n_rkK = compute_k_rank_for_prefix(depth + 1);
                        if (n_rkK > n_rkG) {
                            failed = true;
                            fail_wt = depth + 1;
                            fail_self_dual = (k_val == 0);
                            return;
                        }
                        if (k_val == 0 && n_rkK < exp_cols) {
                            failed = true;
                            fail_wt = depth + 1;
                            fail_self_dual = true;
                            return;
                        }
                        ++ops;
                    }
                    return;
                }

                uint64_t* nxt = col64_buf[static_cast<size_t>(depth + 1)].data();
                for (int s = start; s <= end; ++s) {
                    int base_c = s * two_m;
                    int copy_len = ncols - base_c;
                    std::memcpy(nxt + base_c, C + base_c, sizeof(uint64_t) * static_cast<size_t>(copy_len));
                    int r_s = 0;
                    for (int o = 0; o < two_m; ++o) {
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
                            failed = true;
                            fail_wt = depth + 1;
                            fail_self_dual = (k_val == 0);
                            return;
                        }
                        if (k_val == 0 && n_rkK < exp_cols) {
                            failed = true;
                            fail_wt = depth + 1;
                            fail_self_dual = true;
                            return;
                        }
                    }
                    self(self, depth + 1, s + 1, n_rkG, nxt);
                    if (failed || timed_out) return;
                }
            };

            auto elim_site_rows = [&](BitVec* rows, int D_G, int col_start, int w_start) -> int {
                int r_s = 0;
                for (int o = 0; o < two_m && r_s < D_G; ++o) {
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
                if (failed || timed_out) return;
                if (D_G <= 64 && two_m <= 16) {
                    // Transpose active columns once on entry to D_G <= 64, then stay column-major.
                    uint64_t* cbuf = col64_buf[static_cast<size_t>(depth)].data();
                    int c_start = start * two_m;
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
                int exp_cols = two_m * (depth + 1);
                if (is_leaf) {
                    bool prefix_full = (rk_G == two_m * depth);
                    for (int s = start; s <= end; ++s) {
                        if (((ops & 0xFFFFULL) == 0) && std::chrono::steady_clock::now() >= deadline) {
                            timed_out = true;
                            return;
                        }
                        int base_c = s * two_m;
                        int w_start = base_c >> 6;
                        for (int r = 0; r < D_G; ++r) {
                            for (int w = w_start; w < nw; ++w) leaf_tmp[static_cast<size_t>(r)].w[w] = PG[r].w[w];
                        }
                        int r_s = elim_site_rows(leaf_tmp.data(), D_G, base_c, w_start);
                        int n_rkG = rk_G + r_s;
                        if (prefix_full && r_s == two_m) {
                            ++ops;
                            continue;
                        }
                        if (n_rkG < exp_cols) is_pure = false;
                        prefix_sites[depth] = s;
                        int n_rkK = compute_k_rank_for_prefix(depth + 1);
                        if (n_rkK > n_rkG) {
                            failed = true;
                            fail_wt = depth + 1;
                            fail_self_dual = (k_val == 0);
                            return;
                        }
                        if (k_val == 0 && n_rkK < exp_cols) {
                            failed = true;
                            fail_wt = depth + 1;
                            fail_self_dual = true;
                            return;
                        }
                        ++ops;
                    }
                    return;
                }

                BitVec* nxt = schur_p2[static_cast<size_t>(depth + 1)].data();
                (void)words_G;
                for (int s = start; s <= end; ++s) {
                    int base_c = s * two_m;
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
                            failed = true;
                            fail_wt = depth + 1;
                            fail_self_dual = (k_val == 0);
                            return;
                        }
                        if (k_val == 0 && n_rkK < exp_cols) {
                            failed = true;
                            fail_wt = depth + 1;
                            fail_self_dual = true;
                            return;
                        }
                    }
                    self(self, depth + 1, s + 1, n_rkG, D_G - r_s, nxt + r_s);
                    if (failed || timed_out) return;
                }
            };
            dfs_p2_schur(dfs_p2_schur, 0, 0, 0, r_fp, schur_p2[0].data());
        } else {
            // Exact Schur-complement Mode C DFS over F_p (p > 2):
            // At recursion depth d (prefix T_0 of d sites with rank(G_{T_0}) = rk_G),
            // P_G holds the exact (D_G x rem_cols) projection of remaining site columns
            // modulo span(G_{T_0}), with D_G = r_fp - rk_G. Eliminating one site's 2m
            // columns once per internal node reduces every pure leaf check to a local
            // (D_G x 2m) column-rank test (a 2-row cross-product scan for m == 1).
            int max_b = two_m * w_sub;
            int dimK_pad = (r_perp + 7) & ~7;
            std::vector<uint16_t> k_flat(static_cast<size_t>(ncols) * static_cast<size_t>(dimK_pad), 0);
            for (int c = 0; c < ncols; ++c) {
                for (int r = 0; r < r_perp; ++r) k_flat[static_cast<size_t>(c) * dimK_pad + r] = K[r][c];
            }
            std::vector<uint16_t> basK_flat(static_cast<size_t>(max_b) * static_cast<size_t>(dimK_pad), 0);
            std::vector<int> piv_K(static_cast<size_t>(max_b), -1);

            auto push_k = [&](int col_idx, int& rk, bool save_basis) {
                const uint16_t* col = k_flat.data() + static_cast<size_t>(col_idx) * dimK_pad;
                uint32_t v[MAX_FP_COLS + 8];
                const uint32_t up = static_cast<uint32_t>(p);
                for (int r = 0; r < r_perp; ++r) v[r] = col[r];
                for (int i = 0; i < rk; ++i) {
                    int pi = piv_K[i];
                    uint32_t fac = v[pi] % up;
                    if (!fac) continue;
                    uint32_t mf = up - fac;
                    v[pi] = 0;
                    const uint16_t* bi = basK_flat.data() + static_cast<size_t>(i) * dimK_pad;
                    for (int r = pi + 1; r < r_perp; ++r) v[r] += mf * bi[r];
                }
                int pr = -1;
                uint32_t lead = 0;
                for (int r = 0; r < r_perp; ++r) {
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
                        for (int r = pr + 1; r < r_perp; ++r) {
                            dst[r] = static_cast<uint16_t>(((v[r] % up) * ip) % up);
                        }
                        piv_K[rk] = pr;
                    }
                    ++rk;
                }
            };

            auto local_col_rank = [&](const uint16_t* mat, int rows, int stride, int c0, int ccnt) -> int {
                if (rows <= 0 || ccnt <= 0) return 0;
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

            // Preallocate one Schur-complement buffer per depth level.
            std::vector<std::vector<uint16_t>> schur_buf(static_cast<size_t>(w_sub));
            for (int d = 0; d < w_sub; ++d) {
                schur_buf[static_cast<size_t>(d)].assign(static_cast<size_t>(r_fp) * static_cast<size_t>(ncols), 0);
            }
            for (int r = 0; r < r_fp; ++r) {
                std::memcpy(schur_buf[0].data() + static_cast<size_t>(r) * ncols, G[r].data(), sizeof(uint16_t) * static_cast<size_t>(ncols));
            }
            std::vector<std::vector<uint16_t>> work_buf(static_cast<size_t>(w_sub));
            for (int d = 0; d < w_sub; ++d) {
                work_buf[static_cast<size_t>(d)].assign(static_cast<size_t>(r_fp) * static_cast<size_t>(ncols), 0);
            }

            auto dfs_schur = [&](auto& self, int depth, int start, int rk_G, int D_G, int rk_K, const uint16_t* PG, int stride) -> void {
                if (failed || timed_out) return;
                int rem = w_sub - depth;
                int end = n - rem;
                bool is_leaf = (depth + 1 == w_sub);
                int exp_cols = two_m * (depth + 1);
                if (is_leaf) {
                    bool prefix_full = (rk_G == two_m * depth);
                    for (int s = start; s <= end; ++s) {
                        if (((ops & 0xFFFFULL) == 0) && std::chrono::steady_clock::now() >= deadline) {
                            timed_out = true;
                            return;
                        }
                        int c0 = (s - start) * two_m;
                        int r_s = local_col_rank(PG, D_G, stride, c0, two_m);
                        int n_rkG = rk_G + r_s;
                        if (prefix_full && r_s == two_m) {
                            ++ops;
                            continue;
                        }
                        if (n_rkG < exp_cols) is_pure = false;
                        int n_rkK = rk_K;
                        int kbase = s * two_m;
                        for (int o = 0; o < two_m; ++o) {
                            push_k(kbase + o, n_rkK, o + 1 < two_m);
                            if (n_rkK > n_rkG) {
                                failed = true;
                                fail_wt = depth + 1;
                                fail_self_dual = (k_val == 0);
                                return;
                            }
                        }
                        if (k_val == 0 && n_rkK < exp_cols) {
                            failed = true;
                            fail_wt = depth + 1;
                            fail_self_dual = true;
                            return;
                        }
                        ++ops;
                    }
                    return;
                }

                uint16_t* wb = work_buf[static_cast<size_t>(depth)].data();
                uint16_t* nxt_base = schur_buf[static_cast<size_t>(depth + 1)].data();
                for (int s = start; s <= end; ++s) {
                    int n_rkK = rk_K;
                    int kbase = s * two_m;
                    for (int o = 0; o < two_m; ++o) push_k(kbase + o, n_rkK, true);

                    int c0 = (s - start) * two_m;
                    int c_next = (s + 1 - start) * two_m;
                    int rem_cols = (n - (s + 1)) * two_m;
                    int w_stride = two_m + rem_cols;
                    for (int r = 0; r < D_G; ++r) {
                        const uint16_t* src = PG + static_cast<size_t>(r) * stride;
                        uint16_t* dst = wb + static_cast<size_t>(r) * w_stride;
                        std::memcpy(dst, src + c0, sizeof(uint16_t) * static_cast<size_t>(two_m));
                        if (rem_cols > 0) {
                            std::memcpy(dst + two_m, src + c_next, sizeof(uint16_t) * static_cast<size_t>(rem_cols));
                        }
                    }
                    int r_s = 0;
                    for (int c = 0; c < two_m && r_s < D_G; ++c) {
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
                                rr[j] = static_cast<uint16_t>((static_cast<uint32_t>(rr[j]) + static_cast<uint32_t>(mf) * pr[j]) % static_cast<uint32_t>(p));
                            }
                        }
                        ++r_s;
                    }
                    int n_rkG = rk_G + r_s;
                    if (n_rkG < n_rkK) {
                        failed = true;
                        fail_wt = depth + 1;
                        fail_self_dual = (k_val == 0);
                        return;
                    }
                    if (k_val == 0 && n_rkK < exp_cols) {
                        failed = true;
                        fail_wt = depth + 1;
                        fail_self_dual = true;
                        return;
                    }
                    int nxt_D = D_G - r_s;
                    for (int r = 0; r < nxt_D; ++r) {
                        std::memcpy(
                            nxt_base + static_cast<size_t>(r) * rem_cols,
                            wb + static_cast<size_t>(r_s + r) * w_stride + two_m,
                            sizeof(uint16_t) * static_cast<size_t>(rem_cols)
                        );
                    }
                    self(self, depth + 1, s + 1, n_rkG, nxt_D, n_rkK, nxt_base, rem_cols);
                    if (failed || timed_out) return;
                }
            };
            dfs_schur(dfs_schur, 0, 0, 0, r_fp, 0, schur_buf[0].data(), ncols);
        }
    }

    double sec = elapsed();
    if (timed_out) {
        std::printf("%s TIMEOUT mode=%s ops=%llu sec=%.6f\n",
                    id.c_str(), chosen.c_str(), static_cast<unsigned long long>(ops), sec);
    } else if (failed) {
        std::printf("%s FAIL stage=%s mode=%s sec=%.6f msg=wt_%d\n",
                    id.c_str(), fail_self_dual ? "self_dual" : "dist",
                    chosen.c_str(), sec, fail_wt);
    } else {
        std::printf("%s PASS mode=%s is_pure=%d ops=%llu sec=%.6f\n",
                    id.c_str(), chosen.c_str(), is_pure ? 1 : 0,
                    static_cast<unsigned long long>(ops), sec);
    }
}

}  // namespace

int main() {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    std::string tag;
    while (std::cin >> tag) {
        if (tag != "BLOCK_SYMP") {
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
        process_one(id, p, m, n, k_val, d_target, timeout_sec, H_block);
        std::fflush(stdout);
    }
    return 0;
}
