// Independent Exact Two-Half Zero-Support Verifier for Binary [[n, 0, d]]_2 Graph States.
//
// Zero external dependencies (pure C++17 stdlib). Fail-closed: NEVER skips any subset
// or kernel vector. Completely independent from nauty_graph_hunter.cpp.
//
// Mathematical Proof of Soundness:
//   Let A in F_2^{n x n} be symmetric with zero diagonal, defining the self-dual
//   graph-state stabilizer S = { (x, A x) : x in F_2^n }.
//   For any disjoint partition {0,...,n-1} = T_1 |_| T_2 and non-negative integers
//   t_1, t_2 satisfying t_1 + t_2 = d - 2 (with t_a <= |T_a|):
//     Any nonzero v = (x, Ax) in S with Pauli weight wt_P(v) <= d - 1 MUST satisfy
//     wt_P(v|_{T_1}) <= t_1 OR wt_P(v|_{T_2}) <= t_2 (else wt_P(v) >= t_1+1+t_2+1 = d).
//     If wt_P(v|_{T_a}) <= t_a, then supp_P(v|_{T_a}) <= U for some U <= T_a with |U|=t_a.
//     Vanishing on R = T_a \ U forces x_i = 0 and (Ax)_i = 0 for all i in R, i.e.,
//     x|_{U |_| T_{3-a}} lies in ker(A[R, U |_| T_{3-a}]).
//     Exhausting every subset U of size t_a and every nonzero kernel vector via Gray code
//     on both halves a in {1, 2} is therefore an EXACT IFF proof of d(S) >= d.
//
// Stdin format:
//   GRAPH_K0 <n> <d_target> <max_ops>
//   <row_0_hex_or_01_string>   (n lines of n chars '0'/'1')
//   ...
//
// Stdout:
//   PASS GRAPH_K0 n=<n> d=<d> mode=<gray|two_half> ops=<ops> sec=<sec>
//   FAIL dist wt=<wt> x_hex=<hex>
//   FAIL cap ops=<ops>
//   FAIL invalid msg=<reason>

#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <sstream>
#include <string>
#include <vector>

namespace {

constexpr int MAX_N = 64;
constexpr int MAX_NULLITY = 22;  // 2^22 = 4.19M max per single subset U (fail-closed)
constexpr uint64_t INF_OPS = 1000000000000000000ULL;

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

static uint64_t mul_A(const std::array<uint64_t, MAX_N>& rows, int n, uint64_t x) {
    uint64_t az = 0ULL;
    for (int i = 0; i < n; ++i) {
        if (__builtin_parityll(rows[i] & x)) {
            az |= (1ULL << i);
        }
    }
    return az;
}

static std::string to_hex64(uint64_t x) {
    std::ostringstream oss;
    oss << std::hex << std::nouppercase << x;
    return oss.str();
}

// Compute right nullspace basis of binary matrix (nrows x ncols) where row r is a bitmask
// of width ncols (ncols <= 64). Returns basis vectors mapped into full n-bit masks using col_map.
static int binary_nullspace_mapped(
    const uint64_t* mat_rows,
    int nrows,
    int ncols,
    const int* col_map,
    uint64_t* out_basis_nbit
) {
    uint64_t R[MAX_N];
    int piv_col[MAX_N];
    int rk = 0;
    for (int i = 0; i < nrows; ++i) R[i] = mat_rows[i];

    for (int c = 0; c < ncols && rk < nrows; ++c) {
        uint64_t bit = 1ULL << c;
        int piv = -1;
        for (int i = rk; i < nrows; ++i) {
            if (R[i] & bit) {
                piv = i;
                break;
            }
        }
        if (piv < 0) continue;
        if (piv != rk) std::swap(R[rk], R[piv]);
        uint64_t pr = R[rk];
        for (int i = 0; i < nrows; ++i) {
            if (i != rk && (R[i] & bit)) R[i] ^= pr;
        }
        piv_col[rk] = c;
        ++rk;
    }

    uint64_t is_piv_mask = 0ULL;
    for (int i = 0; i < rk; ++i) is_piv_mask |= (1ULL << piv_col[i]);

    int nullity = 0;
    for (int fc = 0; fc < ncols; ++fc) {
        if (is_piv_mask & (1ULL << fc)) continue;
        uint64_t v_nbit = 1ULL << col_map[fc];
        uint64_t fc_bit = 1ULL << fc;
        for (int i = 0; i < rk; ++i) {
            if (R[i] & fc_bit) {
                v_nbit |= (1ULL << col_map[piv_col[i]]);
            }
        }
        out_basis_nbit[nullity++] = v_nbit;
    }
    return nullity;
}

// Check one half: all subsets U <= T of exact size t_lim.
// Returns: 0 = PASS, 1 = FAIL_DIST (sets fail_wt, fail_x), 2 = FAIL_CAP.
static int check_half(
    const std::array<uint64_t, MAX_N>& A_rows,
    int n,
    int d_target,
    const std::vector<int>& T,
    const std::vector<int>& Tc,
    int t_lim,
    uint64_t max_ops,
    uint64_t& total_ops,
    int& fail_wt,
    uint64_t& fail_x
) {
    const int mT = static_cast<int>(T.size());
    const int mTc = static_cast<int>(Tc.size());
    if (t_lim < 0) return 0;
    if (t_lim > mT) t_lim = mT;

    const int n_eq = mT - t_lim;
    const int n_var = t_lim + mTc;

    std::vector<int> comb(t_lim);
    std::iota(comb.begin(), comb.end(), 0);

    uint64_t mat_rows[MAX_N];
    int col_map[MAX_N];
    uint64_t bx[MAX_N];
    uint64_t baz[MAX_N];

    // Pre-fill Tc portion of col_map (indices t_lim .. t_lim + mTc - 1)
    for (int j = 0; j < mTc; ++j) col_map[t_lim + j] = Tc[j];

    // Precompute packed Tc row masks for each vertex in T to speed inner loop
    std::vector<uint64_t> tc_row_mask(mT, 0ULL);
    for (int ti = 0; ti < mT; ++ti) {
        uint64_t ar = A_rows[T[ti]];
        uint64_t msk = 0ULL;
        for (int j = 0; j < mTc; ++j) {
            if ((ar >> Tc[j]) & 1ULL) msk |= (1ULL << (t_lim + j));
        }
        tc_row_mask[ti] = msk;
    }

    auto process_subset = [&]() -> int {
        uint64_t in_U = 0ULL;
        for (int u_idx = 0; u_idx < t_lim; ++u_idx) {
            int pos = comb[u_idx];
            in_U |= (1ULL << pos);
            col_map[u_idx] = T[pos];
        }
        int r_cnt = 0;
        for (int ti = 0; ti < mT; ++ti) {
            if (in_U & (1ULL << ti)) continue;
            uint64_t ar = A_rows[T[ti]];
            uint64_t row_bits = tc_row_mask[ti];
            for (int u_idx = 0; u_idx < t_lim; ++u_idx) {
                if ((ar >> col_map[u_idx]) & 1ULL) {
                    row_bits |= (1ULL << u_idx);
                }
            }
            mat_rows[r_cnt++] = row_bits;
        }
        int nullity = binary_nullspace_mapped(mat_rows, n_eq, n_var, col_map, bx);
        if (nullity == 0) return 0;
        if (nullity > MAX_NULLITY) return 2;
        uint64_t span = (1ULL << nullity) - 1ULL;
        if (span > max_ops || total_ops > max_ops - span) return 2;

        for (int b = 0; b < nullity; ++b) {
            baz[b] = mul_A(A_rows, n, bx[b]);
        }

        uint64_t cur_x = 0ULL;
        uint64_t cur_az = 0ULL;
        for (uint64_t step = 1; step <= span; ++step) {
            int bit = __builtin_ctzll(step);
            cur_x ^= bx[bit];
            cur_az ^= baz[bit];
            int wt = __builtin_popcountll(cur_x | cur_az);
            if (wt < d_target) {
                total_ops += step;
                fail_wt = wt;
                fail_x = cur_x;
                return 1;
            }
        }
        total_ops += span;
        return 0;
    };

    if (t_lim == 0) {
        return process_subset();
    }

    while (true) {
        int rc = process_subset();
        if (rc != 0) return rc;
        // Next combination of size t_lim from 0..mT-1
        int i = t_lim - 1;
        while (i >= 0 && comb[i] == mT - t_lim + i) --i;
        if (i < 0) break;
        ++comb[i];
        for (int j = i + 1; j < t_lim; ++j) comb[j] = comb[j - 1] + 1;
    }
    return 0;
}

static int f2_rank_submatrix(
    const std::array<uint64_t, MAX_N>& A_rows,
    const std::vector<int>& R,
    const std::vector<int>& C
) {
    uint64_t M[MAX_N];
    int nr = static_cast<int>(R.size());
    int nc = static_cast<int>(C.size());
    for (int i = 0; i < nr; ++i) {
        uint64_t ar = A_rows[R[i]];
        uint64_t msk = 0ULL;
        for (int j = 0; j < nc; ++j) {
            if ((ar >> C[j]) & 1ULL) msk |= (1ULL << j);
        }
        M[i] = msk;
    }
    int rk = 0;
    for (int c = 0; c < nc && rk < nr; ++c) {
        uint64_t bit = 1ULL << c;
        int piv = -1;
        for (int i = rk; i < nr; ++i) {
            if (M[i] & bit) {
                piv = i;
                break;
            }
        }
        if (piv < 0) continue;
        if (piv != rk) std::swap(M[rk], M[piv]);
        for (int i = rk + 1; i < nr; ++i) {
            if (M[i] & bit) M[i] ^= M[rk];
        }
        ++rk;
    }
    return rk;
}

}  // namespace

int main() {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);

    std::string mode;
    int n = 0, d_target = 0;
    int64_t max_ops_signed = 500000000LL;
    if (!(std::cin >> mode >> n >> d_target >> max_ops_signed) || mode != "GRAPH_K0") {
        std::cout << "FAIL invalid msg=bad_header\n";
        return 2;
    }
    if (n < 1 || n > MAX_N || d_target < 1 || d_target > n / 2 + 1 || max_ops_signed <= 0) {
        std::cout << "FAIL invalid msg=bad_params\n";
        return 2;
    }
    const uint64_t max_ops = static_cast<uint64_t>(max_ops_signed);

    std::array<uint64_t, MAX_N> A_rows{};
    for (int i = 0; i < n; ++i) {
        std::string line;
        if (!(std::cin >> line) || static_cast<int>(line.size()) != n) {
            std::cout << "FAIL invalid msg=bad_matrix_row\n";
            return 2;
        }
        uint64_t mask = 0ULL;
        for (int j = 0; j < n; ++j) {
            if (line[j] == '1') {
                if (i == j) {
                    std::cout << "FAIL invalid msg=nonzero_diagonal\n";
                    return 2;
                }
                mask |= (1ULL << j);
            } else if (line[j] != '0') {
                std::cout << "FAIL invalid msg=nonbinary_entry\n";
                return 2;
            }
        }
        A_rows[i] = mask;
    }
    // Check strict symmetry A == A^T
    for (int i = 0; i < n; ++i) {
        for (int j = i + 1; j < n; ++j) {
            bool aij = ((A_rows[i] >> j) & 1ULL) != 0ULL;
            bool aji = ((A_rows[j] >> i) & 1ULL) != 0ULL;
            if (aij != aji) {
                std::cout << "FAIL invalid msg=asymmetric_matrix\n";
                return 2;
            }
        }
    }

    auto t0 = std::chrono::steady_clock::now();
    if (d_target == 1) {
        std::cout << "PASS GRAPH_K0 n=" << n << " d=1 mode=trivial ops=0 sec=0.0000\n";
        return 0;
    }

    // Small n <= 22: direct Gray-code exhaustion of all 2^n - 1 nonzero stabilizer elements
    if (n <= 22) {
        uint64_t total = (1ULL << n) - 1ULL;
        uint64_t cur_x = 0ULL, cur_az = 0ULL;
        for (uint64_t step = 1; step <= total; ++step) {
            int bit = __builtin_ctzll(step);
            cur_x ^= (1ULL << bit);
            cur_az ^= A_rows[bit];
            int wt = __builtin_popcountll(cur_x | cur_az);
            if (wt < d_target) {
                std::cout << "FAIL dist wt=" << wt << " x_hex=" << to_hex64(cur_x) << "\n";
                return 1;
            }
        }
        double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        std::cout << "PASS GRAPH_K0 n=" << n << " d=" << d_target
                  << " mode=gray ops=" << total << " sec=" << std::fixed << std::setprecision(4) << sec << "\n";
        return 0;
    }

    // Exact Two-Half Zero-Support Decomposition: t1 + t2 = d_target - 2
    const int t1 = (d_target - 1) / 2;   // ceil((d-2)/2)
    const int t2 = (d_target - 2) / 2;   // floor((d-2)/2)
    // Verify arithmetic invariant explicitly: t1 + t2 == d_target - 2
    if (t1 + t2 != d_target - 2) {
        std::cout << "FAIL invalid msg=split_invariant\n";
        return 2;
    }

    // Choose optimal split size n1 to minimize worst-case combined Gray-code work
    int best_n1 = (n + 1) / 2;
    uint64_t best_est = INF_OPS;
    int lo_n1 = std::max(t1 + 1, n / 2 - 4);
    int hi_n1 = std::min(n - t2 - 1, n / 2 + 4);
    for (int cand_n1 = lo_n1; cand_n1 <= hi_n1; ++cand_n1) {
        int cand_n2 = n - cand_n1;
        int null1 = std::max(0, 2 * t1 + cand_n2 - cand_n1);
        int null2 = std::max(0, 2 * t2 + cand_n1 - cand_n2);
        if (null1 > MAX_NULLITY - 2 || null2 > MAX_NULLITY - 2) continue;
        uint64_t c1 = safe_comb(cand_n1, t1);
        uint64_t c2 = safe_comb(cand_n2, t2);
        uint64_t w1 = (c1 < INF_OPS / (1ULL << null1)) ? (c1 * (1ULL << null1)) : INF_OPS;
        uint64_t w2 = (c2 < INF_OPS / (1ULL << null2)) ? (c2 * (1ULL << null2)) : INF_OPS;
        uint64_t tot = (w1 < INF_OPS - w2) ? (w1 + w2) : INF_OPS;
        if (tot < best_est) {
            best_est = tot;
            best_n1 = cand_n1;
        }
    }

    // Deterministic partition selection: try contiguous + strided partitions to maximize off-diagonal rank
    std::vector<int> best_T1, best_T2;
    int best_rk = -1;
    for (int stride : {1, 2, 3, 5, 7}) {
        if (std::gcd(stride, n) != 1 && stride != 1) continue;
        std::vector<int> T1, T2;
        T1.reserve(best_n1);
        T2.reserve(n - best_n1);
        for (int idx = 0; idx < n; ++idx) {
            int v = (idx * stride) % n;
            if (static_cast<int>(T1.size()) < best_n1) T1.push_back(v);
            else T2.push_back(v);
        }
        int rk = f2_rank_submatrix(A_rows, T1, T2);
        if (rk > best_rk) {
            best_rk = rk;
            best_T1 = std::move(T1);
            best_T2 = std::move(T2);
        }
    }

    uint64_t total_ops = 0ULL;
    int fail_wt = 0;
    uint64_t fail_x = 0ULL;

    int rc1 = check_half(A_rows, n, d_target, best_T1, best_T2, t1, max_ops, total_ops, fail_wt, fail_x);
    if (rc1 == 1) {
        std::cout << "FAIL dist wt=" << fail_wt << " x_hex=" << to_hex64(fail_x) << "\n";
        return 1;
    }
    if (rc1 == 2) {
        std::cout << "FAIL cap ops=" << total_ops << "\n";
        return 2;
    }

    int rc2 = check_half(A_rows, n, d_target, best_T2, best_T1, t2, max_ops, total_ops, fail_wt, fail_x);
    if (rc2 == 1) {
        std::cout << "FAIL dist wt=" << fail_wt << " x_hex=" << to_hex64(fail_x) << "\n";
        return 1;
    }
    if (rc2 == 2) {
        std::cout << "FAIL cap ops=" << total_ops << "\n";
        return 2;
    }

    double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::cout << "PASS GRAPH_K0 n=" << n << " d=" << d_target
              << " mode=two_half ops=" << total_ops
              << " sec=" << std::fixed << std::setprecision(4) << sec << "\n";
    return 0;
}
