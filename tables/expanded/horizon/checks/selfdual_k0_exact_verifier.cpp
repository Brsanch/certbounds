// Independent Multi-Core C++17 Exact-Distance Verifier for Wave 11 Self-Dual k=0 Codes.
//
// Zero external dependencies (pure C++17 stdlib + pthreads). Zero shared source code with
// the hunter. Fail-closed on invalid parameters, failed self-orthogonality, failed weight
// divisibility, non-invariant mult_gens, budget overflow (FAIL OP_LIMIT), or any nonzero
// codeword of weight <= max_bad (FAIL LOW_WEIGHT).
//
// Supports all 11 exact k=0 self-dual subkinds:
//   q=2: f4_herm_dc, f4_herm_bdc, f4_herm_4c, f2_type2_bdc, f2_type2_4c
//   q=3: f3_type3_bdc, f3_type3_4c, f9_herm_dc, f9_herm_bdc
//   q=4: f16_herm_dc, f16_herm_bdc
//
// CLI:
//   selfdual_k0_exact_verifier [--threads N] [--max-ops M]
//
// Stdin:
//   W11_SD <subkind> <block_len> <d> <alpha> <n_gens> <g_0> ... <g_{n_gens-1}>
//   <a_0> ... <a_{block_len-1}>
//   [<b_0> ... <b_{block_len-1}>]    (4C subkinds only)
//
// Stdout:
//   PASS W11_SD <subkind> n=<n> d=<d> ops=<ops>
//   FAIL LOW_WEIGHT wt=<wt> half=<h>
//   FAIL OP_LIMIT ops=<ops>
//   FAIL INVALID <reason>

#include <algorithm>
#include <array>
#include <atomic>
#include <cerrno>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <mutex>
#include <numeric>
#include <sstream>
#include <string>
#include <thread>
#include <vector>

namespace {

enum class Subkind {
    F4_HERM_DC,
    F4_HERM_BDC,
    F4_HERM_4C,
    F2_TYPE2_BDC,
    F2_TYPE2_4C,
    F3_TYPE3_BDC,
    F3_TYPE3_4C,
    F9_HERM_DC,
    F9_HERM_BDC,
    F16_HERM_DC,
    F16_HERM_BDC,
};

struct SubkindInfo {
    Subkind kind;
    const char* name;
    int q_eff;      // 2, 3, 4, 9, 16
    int structure;  // 0 = DC, 1 = BDC, 2 = 4C
    int d_step;     // 4 for F2 Type II, 3 for F3 Type III, 2 for F4 Herm, 1 for F9/F16 Herm
    int max_block;  // 64 DC, 63 BDC, 40 4C
};

static bool parse_subkind(const std::string& s, SubkindInfo& out) {
    static const SubkindInfo kTable[] = {
        {Subkind::F4_HERM_DC,   "f4_herm_dc",   4,  0, 2, 64},
        {Subkind::F4_HERM_BDC,  "f4_herm_bdc",  4,  1, 2, 63},
        {Subkind::F4_HERM_4C,   "f4_herm_4c",   4,  2, 2, 40},
        {Subkind::F2_TYPE2_BDC, "f2_type2_bdc", 2,  1, 4, 63},
        {Subkind::F2_TYPE2_4C,  "f2_type2_4c",  2,  2, 4, 40},
        {Subkind::F3_TYPE3_BDC, "f3_type3_bdc", 3,  1, 3, 63},
        {Subkind::F3_TYPE3_4C,  "f3_type3_4c",  3,  2, 3, 40},
        {Subkind::F9_HERM_DC,   "f9_herm_dc",   9,  0, 1, 64},
        {Subkind::F9_HERM_BDC,  "f9_herm_bdc",  9,  1, 1, 63},
        {Subkind::F16_HERM_DC,  "f16_herm_dc",  16, 0, 1, 64},
        {Subkind::F16_HERM_BDC, "f16_herm_bdc", 16, 1, 1, 63},
    };
    for (const auto& entry : kTable) {
        if (s == entry.name) {
            out = entry;
            return true;
        }
    }
    return false;
}

// ---------------------------------------------------------------------------
// Finite-Field Tables: F_2, F_3, F_4, F_9, F_16
// ---------------------------------------------------------------------------

struct FieldTables {
    int q = 2;
    int add[16][16]{};
    int mul[16][16]{};
    int neg[16]{};
    int conj[16]{};
    int norm[16]{};

    static FieldTables build(int q_eff) {
        FieldTables f;
        f.q = q_eff;
        if (q_eff == 2) {
            for (int a = 0; a < 2; ++a) {
                f.neg[a] = a;
                f.conj[a] = a;
                f.norm[a] = a;
                for (int b = 0; b < 2; ++b) {
                    f.add[a][b] = a ^ b;
                    f.mul[a][b] = a & b;
                }
            }
        } else if (q_eff == 3) {
            for (int a = 0; a < 3; ++a) {
                f.neg[a] = (3 - a) % 3;
                f.conj[a] = a;
                f.norm[a] = (a * a) % 3;
                for (int b = 0; b < 3; ++b) {
                    f.add[a][b] = (a + b) % 3;
                    f.mul[a][b] = (a * b) % 3;
                }
            }
        } else if (q_eff == 4) {
            static constexpr int kMul4[4][4] = {
                {0, 0, 0, 0},
                {0, 1, 2, 3},
                {0, 2, 3, 1},
                {0, 3, 1, 2},
            };
            static constexpr int kConj4[4] = {0, 1, 3, 2};
            for (int a = 0; a < 4; ++a) {
                f.neg[a] = a;
                f.conj[a] = kConj4[a];
                f.norm[a] = kMul4[a][kConj4[a]];
                for (int b = 0; b < 4; ++b) {
                    f.add[a][b] = a ^ b;
                    f.mul[a][b] = kMul4[a][b];
                }
            }
        } else if (q_eff == 9) {
            for (int a = 0; a < 9; ++a) {
                int ar = a % 3, ai = a / 3;
                f.neg[a] = ((3 - ar) % 3) + 3 * ((3 - ai) % 3);
                f.conj[a] = ar + 3 * ((3 - ai) % 3);
                for (int b = 0; b < 9; ++b) {
                    int br = b % 3, bi = b / 3;
                    f.add[a][b] = ((ar + br) % 3) + 3 * ((ai + bi) % 3);
                    int rr = (ar * br - ai * bi + 9) % 3;
                    int ri = (ar * bi + ai * br) % 3;
                    f.mul[a][b] = rr + 3 * ri;
                }
                f.norm[a] = f.mul[a][f.conj[a]];
            }
        } else if (q_eff == 16) {
            // F_16 = F_2[a] / (a^4 + a + 1), mod poly 0x13, conj(x) = x^4
            auto mul16 = [](int a, int b) -> int {
                int res = 0;
                for (int bit = 0; bit < 4; ++bit) {
                    if ((b >> bit) & 1) res ^= (a << bit);
                }
                for (int bit = 6; bit >= 4; --bit) {
                    if ((res >> bit) & 1) res ^= (0x13 << (bit - 4));
                }
                return res;
            };
            for (int a = 0; a < 16; ++a) {
                f.neg[a] = a;
                for (int b = 0; b < 16; ++b) {
                    f.add[a][b] = a ^ b;
                    f.mul[a][b] = mul16(a, b);
                }
                int a2 = mul16(a, a);
                f.conj[a] = mul16(a2, a2);
                f.norm[a] = mul16(a, f.conj[a]);
            }
        }
        return f;
    }
};

static inline int popcnt64(uint64_t x) {
    return __builtin_popcountll(x);
}

// ---------------------------------------------------------------------------
// Multiplier Symmetry Group H <= (Z / L Z)* & G_aff Canonicalization
// ---------------------------------------------------------------------------

struct MultGroup {
    int L = 0;
    std::vector<int> H;
    std::vector<int> min_orb;
    std::vector<int> orb_reps;         // for G_aff DC/BDC/4C-Case-B: min_orb[s]==s && min_orb[L-s]>=s
    std::vector<uint64_t> bad_diff;    // bit d set iff min_orb[d] < s1 || min_orb[L-d] < s1
    std::vector<uint64_t> eq_diff;     // bit d set iff min_orb[d] == s1
    std::vector<std::vector<int>> t_for_d;  // for d in 1..L-1: all t in H with (d*t)%L == min_orb[d]

    // For 4C Case A1 / A2 orbit reduction on {1..L-1}:
    int n_orbs_nz = 0;
    std::vector<int> orb_id_nz;        // orb_id_nz[x] in [0, n_orbs_nz) for x in 1..L-1
    std::vector<int> orb_rep_nz;       // orb_rep_nz[o] = smallest element in orbit o
    std::vector<std::vector<int>> pool_nz;  // pool_nz[o] = sorted {x in 1..L-1 : x != rep[o] && orb_id[x] >= o}

    void init(int len, const std::vector<int>& gens) {
        L = len;
        std::vector<uint8_t> in_h(L, 0);
        in_h[1 % L] = 1;
        H = {1 % L};
        bool changed = true;
        while (changed) {
            changed = false;
            size_t cur_sz = H.size();
            for (size_t i = 0; i < cur_sz; ++i) {
                for (int g : gens) {
                    int nx = (H[i] * g) % L;
                    if (!in_h[nx]) {
                        in_h[nx] = 1;
                        H.push_back(nx);
                        changed = true;
                    }
                }
            }
        }
        std::sort(H.begin(), H.end());

        min_orb.assign(L, 0);
        for (int d = 1; d < L; ++d) {
            int mn = L;
            for (int t : H) {
                int v = (d * t) % L;
                if (v < mn) mn = v;
            }
            min_orb[d] = mn;
        }

        orb_reps.clear();
        for (int s1 = 1; s1 < L; ++s1) {
            if (min_orb[s1] == s1 && min_orb[L - s1] >= s1) {
                orb_reps.push_back(s1);
            }
        }

        bad_diff.assign(L, 0ULL);
        eq_diff.assign(L, 0ULL);
        for (int s1 = 1; s1 < L; ++s1) {
            uint64_t bm = 0ULL;
            uint64_t em = 0ULL;
            for (int d = 1; d < L; ++d) {
                if (min_orb[d] < s1 || min_orb[L - d] < s1) bm |= (1ULL << d);
                if (min_orb[d] == s1) em |= (1ULL << d);
            }
            bad_diff[s1] = bm;
            eq_diff[s1] = em;
        }

        t_for_d.assign(L, {});
        for (int d = 1; d < L; ++d) {
            int target = min_orb[d];
            for (int t : H) {
                if ((d * t) % L == target) t_for_d[d].push_back(t);
            }
        }

        // Nonzero orbits on {1..L-1} for 4C Case A1 / A2
        orb_rep_nz.clear();
        orb_id_nz.assign(L, -1);
        for (int x = 1; x < L; ++x) {
            if (min_orb[x] == x) {
                int oid = static_cast<int>(orb_rep_nz.size());
                orb_rep_nz.push_back(x);
                for (int t : H) {
                    int y = (x * t) % L;
                    if (orb_id_nz[y] < 0) orb_id_nz[y] = oid;
                }
            }
        }
        n_orbs_nz = static_cast<int>(orb_rep_nz.size());
        pool_nz.assign(n_orbs_nz, {});
        for (int o = 0; o < n_orbs_nz; ++o) {
            int rep = orb_rep_nz[o];
            for (int x = 1; x < L; ++x) {
                if (x != rep && orb_id_nz[x] >= o) {
                    pool_nz[o].push_back(x);
                }
            }
        }
    }

    // Sound prefix check for G_aff = Z_L \rtimes H lex-minimal sorted supports S[0..len-1].
    bool is_canon_prefix(const int* S, int len) const {
        if (len < 2) return true;
        const int s1 = S[1];
        if (min_orb[s1] != s1 || min_orb[L - s1] < s1) return false;
        const uint64_t bm = bad_diff[s1];
        const uint64_t em = eq_diff[s1];
        const int s2 = (len > 2) ? S[2] : L;
        int img[64];

        for (int i = 0; i < len; ++i) {
            const int a = S[i];
            for (int j = 0; j < len; ++j) {
                if (j == i) continue;
                int diff = S[j] - a;
                if (diff < 0) diff += L;
                if ((bm >> diff) & 1ULL) return false;
                if (!((em >> diff) & 1ULL)) continue;
                for (int t : t_for_d[diff]) {
                    if (len > 2) {
                        int mn2 = L;
                        for (int k = 0; k < len; ++k) {
                            if (k == i || k == j) continue;
                            int d2 = S[k] - a;
                            if (d2 < 0) d2 += L;
                            int v = (d2 * t) % L;
                            if (v < mn2) mn2 = v;
                        }
                        if (mn2 < s2) return false;
                        if (mn2 > s2) continue;
                    }
                    for (int k = 0; k < len; ++k) {
                        int d2 = S[k] - a;
                        if (d2 < 0) d2 += L;
                        img[k] = (d2 * t) % L;
                    }
                    std::sort(img, img + len);
                    for (int k = 2; k < len; ++k) {
                        if (img[k] < S[k]) return false;
                        if (img[k] > S[k]) break;
                    }
                }
            }
        }
        return true;
    }
};

// ---------------------------------------------------------------------------
// Bit-Sliced Vector Arithmetic Templates (L <= 64)
// ---------------------------------------------------------------------------

struct VecF2 {
    uint64_t v = 0ULL;
    static constexpr int Q = 2;
    static VecF2 from_coeffs(const std::vector<int>& c) {
        VecF2 r;
        for (size_t i = 0; i < c.size(); ++i) {
            if (c[i]) r.v |= (1ULL << i);
        }
        return r;
    }
    static inline VecF2 add(const VecF2& a, const VecF2& b) { return {a.v ^ b.v}; }
    static inline int wt(const VecF2& a) { return popcnt64(a.v); }
    static inline int wt_add(const VecF2& a, const VecF2& b) { return popcnt64(a.v ^ b.v); }
};

struct VecF3 {
    uint64_t p1 = 0ULL;
    uint64_t p2 = 0ULL;
    uint64_t nz = 0ULL;
    static constexpr int Q = 3;
    static VecF3 from_coeffs(const std::vector<int>& c) {
        VecF3 r;
        for (size_t i = 0; i < c.size(); ++i) {
            if (c[i] == 1) r.p1 |= (1ULL << i);
            else if (c[i] == 2) r.p2 |= (1ULL << i);
        }
        r.nz = r.p1 | r.p2;
        return r;
    }
    static inline VecF3 add(const VecF3& a, const VecF3& b) {
        uint64_t a0 = ~a.nz;
        uint64_t b0 = ~b.nz;
        uint64_t r1 = (a.p1 & b0) | (a0 & b.p1) | (a.p2 & b.p2);
        uint64_t r2 = (a.p2 & b0) | (a0 & b.p2) | (a.p1 & b.p1);
        return {r1, r2, r1 | r2};
    }
    static inline int wt(const VecF3& a) { return popcnt64(a.nz); }
    static inline int wt_add(const VecF3& a, const VecF3& b) {
        uint64_t m = (a.nz | b.nz) & ~((a.p1 & b.p2) | (a.p2 & b.p1));
        return popcnt64(m);
    }
};

struct VecF4 {
    uint64_t lo = 0ULL;
    uint64_t hi = 0ULL;
    static constexpr int Q = 4;
    static VecF4 from_coeffs(const std::vector<int>& c) {
        VecF4 r;
        for (size_t i = 0; i < c.size(); ++i) {
            if (c[i] & 1) r.lo |= (1ULL << i);
            if (c[i] & 2) r.hi |= (1ULL << i);
        }
        return r;
    }
    static inline VecF4 add(const VecF4& a, const VecF4& b) { return {a.lo ^ b.lo, a.hi ^ b.hi}; }
    static inline int wt(const VecF4& a) { return popcnt64(a.lo | a.hi); }
    static inline int wt_add(const VecF4& a, const VecF4& b) {
        return popcnt64((a.lo ^ b.lo) | (a.hi ^ b.hi));
    }
};

struct VecF9 {
    uint64_t r1 = 0ULL, r2 = 0ULL, rnz = 0ULL;
    uint64_t i1 = 0ULL, i2 = 0ULL, inz = 0ULL;
    static constexpr int Q = 9;
    static VecF9 from_coeffs(const std::vector<int>& c) {
        VecF9 r;
        for (size_t k = 0; k < c.size(); ++k) {
            int re = c[k] % 3, im = c[k] / 3;
            uint64_t bit = 1ULL << k;
            if (re == 1) r.r1 |= bit;
            else if (re == 2) r.r2 |= bit;
            if (im == 1) r.i1 |= bit;
            else if (im == 2) r.i2 |= bit;
        }
        r.rnz = r.r1 | r.r2;
        r.inz = r.i1 | r.i2;
        return r;
    }
    static inline VecF9 add(const VecF9& a, const VecF9& b) {
        uint64_t ar0 = ~a.rnz, br0 = ~b.rnz;
        uint64_t nr1 = (a.r1 & br0) | (ar0 & b.r1) | (a.r2 & b.r2);
        uint64_t nr2 = (a.r2 & br0) | (ar0 & b.r2) | (a.r1 & b.r1);
        uint64_t ai0 = ~a.inz, bi0 = ~b.inz;
        uint64_t ni1 = (a.i1 & bi0) | (ai0 & b.i1) | (a.i2 & b.i2);
        uint64_t ni2 = (a.i2 & bi0) | (ai0 & b.i2) | (a.i1 & b.i1);
        return {nr1, nr2, nr1 | nr2, ni1, ni2, ni1 | ni2};
    }
    static inline int wt(const VecF9& a) { return popcnt64(a.rnz | a.inz); }
    static inline int wt_add(const VecF9& a, const VecF9& b) {
        uint64_t mr = (a.rnz | b.rnz) & ~((a.r1 & b.r2) | (a.r2 & b.r1));
        uint64_t mi = (a.inz | b.inz) & ~((a.i1 & b.i2) | (a.i2 & b.i1));
        return popcnt64(mr | mi);
    }
};

struct VecF16 {
    uint64_t b0 = 0ULL, b1 = 0ULL, b2 = 0ULL, b3 = 0ULL;
    static constexpr int Q = 16;
    static VecF16 from_coeffs(const std::vector<int>& c) {
        VecF16 r;
        for (size_t k = 0; k < c.size(); ++k) {
            int v = c[k];
            uint64_t bit = 1ULL << k;
            if (v & 1) r.b0 |= bit;
            if (v & 2) r.b1 |= bit;
            if (v & 4) r.b2 |= bit;
            if (v & 8) r.b3 |= bit;
        }
        return r;
    }
    static inline VecF16 add(const VecF16& a, const VecF16& b) {
        return {a.b0 ^ b.b0, a.b1 ^ b.b1, a.b2 ^ b.b2, a.b3 ^ b.b3};
    }
    static inline int wt(const VecF16& a) { return popcnt64(a.b0 | a.b1 | a.b2 | a.b3); }
    static inline int wt_add(const VecF16& a, const VecF16& b) {
        return popcnt64((a.b0 ^ b.b0) | (a.b1 ^ b.b1) | (a.b2 ^ b.b2) | (a.b3 ^ b.b3));
    }
};

// Build scaled circulant row table rows[pos][s - 1] for pos in 0..L-1, s in 1..Q-1.
template <typename VecT>
static std::vector<std::array<VecT, VecT::Q - 1>> build_circ_rows(
    const std::vector<int>& vec,
    const FieldTables& ft
) {
    const int L = static_cast<int>(vec.size());
    std::vector<std::array<VecT, VecT::Q - 1>> rows(L);
    std::vector<int> buf(L);
    for (int i = 0; i < L; ++i) {
        for (int s = 1; s < VecT::Q; ++s) {
            for (int j = 0; j < L; ++j) {
                int idx = j - i;
                if (idx < 0) idx += L;
                buf[j] = ft.mul[s][vec[idx]];
            }
            rows[i][s - 1] = VecT::from_coeffs(buf);
        }
    }
    return rows;
}

static std::vector<int> circ_star(const std::vector<int>& a, const FieldTables& ft) {
    const int L = static_cast<int>(a.size());
    std::vector<int> out(L, 0);
    for (int k = 0; k < L; ++k) {
        int rev = (k == 0) ? 0 : (L - k);
        out[k] = ft.conj[a[rev]];
    }
    return out;
}

static std::vector<int> vec_neg(const std::vector<int>& a, const FieldTables& ft) {
    std::vector<int> out(a.size(), 0);
    for (size_t i = 0; i < a.size(); ++i) out[i] = ft.neg[a[i]];
    return out;
}

// ---------------------------------------------------------------------------
// Independent Self-Orthogonality & Row-Weight Divisibility Validator
// ---------------------------------------------------------------------------

static int hdot_vec(const std::vector<int>& u, const std::vector<int>& v, const FieldTables& ft) {
    int acc = 0;
    for (size_t i = 0; i < u.size(); ++i) {
        acc = ft.add[acc][ft.mul[u[i]][ft.conj[v[i]]]];
    }
    return acc;
}

static std::vector<int> rot_vec(const std::vector<int>& a, int shift) {
    const int L = static_cast<int>(a.size());
    std::vector<int> out(L);
    for (int j = 0; j < L; ++j) {
        int idx = j - shift;
        if (idx < 0) idx += L;
        out[j] = a[idx];
    }
    return out;
}

static bool verify_orthogonality_and_divisibility(
    const SubkindInfo& info,
    int L,
    int alpha,
    const std::vector<int>& a,
    const std::vector<int>& b,
    const FieldTables& ft,
    std::string& err
) {
    auto wt_of = [](const std::vector<int>& v) -> int {
        int c = 0;
        for (int x : v) if (x != 0) ++c;
        return c;
    };
    const int neg_one = ft.neg[1];

    if (info.structure == 0) {  // DC: I + A A^* = 0
        if (hdot_vec(a, a, ft) != neg_one) {
            err = "dc_diag_orthogonality_failed";
            return false;
        }
        for (int s = 1; s < L; ++s) {
            if (hdot_vec(a, rot_vec(a, s), ft) != 0) {
                err = "dc_offdiag_orthogonality_failed";
                return false;
            }
        }
        int rw = 1 + wt_of(a);
        if (info.d_step > 1 && (rw % info.d_step) != 0) {
            err = "dc_row_weight_divisibility_failed";
            return false;
        }
        return true;
    }

    if (info.structure == 1) {  // BDC: M = [[alpha, 1..1], [1^T, A]], I + M M^* = 0
        int ell_mod = 0;
        for (int k = 0; k < L; ++k) ell_mod = ft.add[ell_mod][1];
        if (ft.add[ft.add[1][ft.norm[alpha]]][ell_mod] != 0) {
            err = "bdc_border_diag_failed";
            return false;
        }
        int sum_a = 0;
        for (int x : a) sum_a = ft.add[sum_a][x];
        if (ft.add[ft.conj[alpha]][sum_a] != 0) {
            err = "bdc_border_cross_failed";
            return false;
        }
        // (i+1, i+1): 1 + 1 + <a, a> = 0
        if (ft.add[ft.add[1][1]][hdot_vec(a, a, ft)] != 0) {
            err = "bdc_circ_diag_failed";
            return false;
        }
        for (int s = 1; s < L; ++s) {
            if (ft.add[1][hdot_vec(a, rot_vec(a, s), ft)] != 0) {
                err = "bdc_circ_offdiag_failed";
                return false;
            }
        }
        int rw0 = 1 + (alpha != 0 ? 1 : 0) + L;
        int rw1 = 2 + wt_of(a);
        if (info.d_step > 1 && ((rw0 % info.d_step) != 0 || (rw1 % info.d_step) != 0)) {
            err = "bdc_row_weight_divisibility_failed";
            return false;
        }
        return true;
    }

    // 4C: I + M M^* = 0 iff <a,a> + <b,b> = -1 and <a, rot(a,s)> + <b, rot(b,s)> = 0
    if (ft.add[hdot_vec(a, a, ft)][hdot_vec(b, b, ft)] != neg_one) {
        err = "4c_diag_orthogonality_failed";
        return false;
    }
    for (int s = 1; s < L; ++s) {
        int d_sum = ft.add[hdot_vec(a, rot_vec(a, s), ft)][hdot_vec(b, rot_vec(b, s), ft)];
        if (d_sum != 0) {
            err = "4c_offdiag_orthogonality_failed";
            return false;
        }
    }
    int rw = 1 + wt_of(a) + wt_of(b);
    if (info.d_step > 1 && (rw % info.d_step) != 0) {
        err = "4c_row_weight_divisibility_failed";
        return false;
    }
    return true;
}

// ---------------------------------------------------------------------------
// Shared Parallel Verification State & Fail-Closed Op Budget
// ---------------------------------------------------------------------------

struct VerifyState {
    uint64_t max_ops = 0;
    uint64_t flush_step = 4096;
    std::atomic<uint64_t> global_ops{0};
    std::atomic<int> stop_code{0};  // 0 = running, 1 = LOW_WEIGHT, 2 = OP_LIMIT
    std::mutex fail_mu;
    bool has_low = false;
    int low_wt = 0;
    int low_half = 0;

    inline bool should_stop() const {
        return stop_code.load(std::memory_order_relaxed) != 0;
    }

    inline bool add_ops(uint64_t& local_ops, uint64_t delta) {
        local_ops += delta;
        if (local_ops >= flush_step) {
            uint64_t tot = global_ops.fetch_add(local_ops, std::memory_order_relaxed) + local_ops;
            local_ops = 0;
            if (tot > max_ops) {
                int expected = 0;
                stop_code.compare_exchange_strong(expected, 2, std::memory_order_relaxed);
                return false;
            }
            return stop_code.load(std::memory_order_relaxed) == 0;
        }
        return true;
    }

    inline void flush_ops(uint64_t& local_ops) {
        if (local_ops > 0) {
            uint64_t tot = global_ops.fetch_add(local_ops, std::memory_order_relaxed) + local_ops;
            local_ops = 0;
            if (tot > max_ops) {
                int expected = 0;
                stop_code.compare_exchange_strong(expected, 2, std::memory_order_relaxed);
            }
        }
    }

    void record_low(int wt, int half) {
        std::lock_guard<std::mutex> lk(fail_mu);
        if (!has_low || wt < low_wt) {
            has_low = true;
            low_wt = wt;
            low_half = half;
        }
        stop_code.store(1, std::memory_order_relaxed);
    }
};

// ---------------------------------------------------------------------------
// Exact Multi-Threaded DC / BDC Distance Checker
// ---------------------------------------------------------------------------

struct DcBdcJob {
    int half = 0;
    int u0 = 0;
    int w = 0;
    int s1 = 0;
    int s2 = -1;  // -1 when w == 2
};

template <typename VecT>
static void run_dc_bdc_exact(
    bool is_bdc,
    int L,
    int alpha0,
    int alpha1,
    const std::vector<int>& a0,
    const std::vector<int>& a1,
    bool check_half1,
    int max_bad,
    const MultGroup& mg,
    const FieldTables& ft,
    int n_threads,
    VerifyState& st
) {
    static constexpr int Q = VecT::Q;
    const int max_w = max_bad / 2;

    std::vector<std::array<VecT, Q - 1>> rows_h[2];
    rows_h[0] = build_circ_rows<VecT>(a0, ft);
    if (check_half1) rows_h[1] = build_circ_rows<VecT>(a1, ft);

    std::array<VecT, Q> ones_scaled{};
    if (is_bdc) {
        for (int u0 = 1; u0 < Q; ++u0) {
            std::vector<int> v(L, u0);
            ones_scaled[u0] = VecT::from_coeffs(v);
        }
    }

    const int n_halves = check_half1 ? 2 : 1;
    uint64_t init_ops = 0;

    // 1. Check w_circ == 0 (BDC row_0 alone) and w_circ == 1 on every active half
    for (int h = 0; h < n_halves; ++h) {
        const int alpha = (h == 0) ? alpha0 : alpha1;
        if (is_bdc) {
            int wt0 = 1 + (alpha != 0 ? 1 : 0) + L;
            if (!st.add_ops(init_ops, 1)) break;
            if (wt0 <= max_bad) {
                st.record_low(wt0, h);
                break;
            }
            for (int u0 = 0; u0 < Q; ++u0) {
                int u_wt = 1 + (u0 != 0 ? 1 : 0);
                if (u_wt > max_w && max_w >= 1) continue;
                int v0 = ft.add[ft.mul[u0][alpha]][1];
                VecT vc = (u0 == 0) ? rows_h[h][0][0] : VecT::add(ones_scaled[u0], rows_h[h][0][0]);
                int wt = u_wt + (v0 != 0 ? 1 : 0) + VecT::wt(vc);
                if (!st.add_ops(init_ops, 1)) break;
                if (wt <= max_bad) {
                    st.record_low(wt, h);
                    break;
                }
            }
        } else {
            int wt = 1 + VecT::wt(rows_h[h][0][0]);
            if (!st.add_ops(init_ops, 1)) break;
            if (wt <= max_bad) {
                st.record_low(wt, h);
                break;
            }
        }
        if (st.should_stop()) break;
    }
    st.flush_ops(init_ops);
    if (st.should_stop() || max_w < 2) return;

    // 2. Build deterministic job queue over (half, u0, w, s1, s2)
    std::vector<DcBdcJob> jobs;
    for (int h = 0; h < n_halves; ++h) {
        const int u0_lim = is_bdc ? Q : 1;
        for (int u0 = 0; u0 < u0_lim; ++u0) {
            const int u0_wt = (is_bdc && u0 != 0) ? 1 : 0;
            for (int w = 2; w + u0_wt <= max_w; ++w) {
                for (int s1 : mg.orb_reps) {
                    if (s1 > L - (w - 1)) break;
                    if (w == 2) {
                        jobs.push_back({h, u0, 2, s1, -1});
                    } else {
                        uint64_t forb0 = mg.bad_diff[s1] | (mg.bad_diff[s1] << s1);
                        int lim2 = L - (w - 2);
                        int S3[3] = {0, s1, 0};
                        for (int s2 = s1 + 1; s2 <= lim2; ++s2) {
                            if ((forb0 >> s2) & 1ULL) continue;
                            S3[2] = s2;
                            if (mg.is_canon_prefix(S3, 3)) {
                                jobs.push_back({h, u0, w, s1, s2});
                            }
                        }
                    }
                }
            }
        }
    }

    std::atomic<size_t> next_job{0};
    const int eff_threads = std::max(1, std::min<int>(n_threads, static_cast<int>(jobs.size())));

    auto worker = [&]() {
        uint64_t local_ops = 0;
        int S[64];

        auto enum_scalars = [&](auto&& self_sc, int h, int w, int k, int cur_v0, int rem_bad_base,
                                const VecT& cur_v) -> void {
            const auto& rw = rows_h[h][S[k]];
            if (k == w - 1) {
                for (int s = 1; s < Q; ++s) {
                    int v0_wt = is_bdc ? (ft.add[cur_v0][s] != 0 ? 1 : 0) : 0;
                    int wt_c = VecT::wt_add(cur_v, rw[s - 1]);
                    if (wt_c + v0_wt <= rem_bad_base) {
                        st.record_low((max_bad - rem_bad_base) + v0_wt + wt_c, h);
                        return;
                    }
                }
                st.add_ops(local_ops, static_cast<uint64_t>(Q - 1));
                return;
            }
            for (int s = 1; s < Q; ++s) {
                int nv0 = is_bdc ? ft.add[cur_v0][s] : 0;
                self_sc(self_sc, h, w, k + 1, nv0, rem_bad_base, VecT::add(cur_v, rw[s - 1]));
                if (st.should_stop()) return;
            }
        };

        auto dfs_supp = [&](auto&& self, int h, int w, int depth, int prev, uint64_t forb,
                            int base_v0, int rem_bad_base, const VecT& base_v, uint64_t bd) -> void {
            if (st.should_stop()) return;
            if (depth == w - 1) {
                for (int pos = prev + 1; pos < L; ++pos) {
                    if ((forb >> pos) & 1ULL) continue;
                    S[depth] = pos;
                    if (!mg.is_canon_prefix(S, w)) continue;
                    enum_scalars(enum_scalars, h, w, 1, base_v0, rem_bad_base, base_v);
                    if (st.should_stop()) return;
                }
                return;
            }
            const int lim = L - (w - depth);
            for (int pos = prev + 1; pos <= lim; ++pos) {
                if ((forb >> pos) & 1ULL) continue;
                S[depth] = pos;
                if (!mg.is_canon_prefix(S, depth + 1)) continue;
                self(self, h, w, depth + 1, pos, forb | (bd << pos), base_v0, rem_bad_base, base_v, bd);
                if (st.should_stop()) return;
            }
        };

        while (!st.should_stop()) {
            size_t jidx = next_job.fetch_add(1, std::memory_order_relaxed);
            if (jidx >= jobs.size()) break;
            const DcBdcJob& jb = jobs[jidx];
            const int h = jb.half;
            const int u0 = jb.u0;
            const int w = jb.w;
            const int s1 = jb.s1;
            const int u0_wt = (is_bdc && u0 != 0) ? 1 : 0;
            const int rem_bad_base = max_bad - (w + u0_wt);
            const int alpha = (h == 0) ? alpha0 : alpha1;
            const auto& rows = rows_h[h];

            VecT base_v = (is_bdc && u0 != 0) ? VecT::add(ones_scaled[u0], rows[0][0]) : rows[0][0];
            int base_v0 = is_bdc ? ft.add[ft.mul[u0][alpha]][1] : 0;

            if (w == 2) {
                S[0] = 0;
                S[1] = s1;
                enum_scalars(enum_scalars, h, 2, 1, base_v0, rem_bad_base, base_v);
                continue;
            }

            const int s2 = jb.s2;
            const uint64_t bd = mg.bad_diff[s1];
            S[0] = 0;
            S[1] = s1;
            S[2] = s2;
            if (w == 3) {
                enum_scalars(enum_scalars, h, 3, 1, base_v0, rem_bad_base, base_v);
            } else {
                uint64_t forb2 = bd | (bd << s1) | (bd << s2);
                dfs_supp(dfs_supp, h, w, 3, s2, forb2, base_v0, rem_bad_base, base_v, bd);
            }
        }
        st.flush_ops(local_ops);
    };

    if (eff_threads <= 1) {
        worker();
    } else {
        std::vector<std::thread> threads;
        threads.reserve(eff_threads);
        for (int t = 0; t < eff_threads; ++t) threads.emplace_back(worker);
        for (auto& th : threads) th.join();
    }
}

// ---------------------------------------------------------------------------
// Exact Multi-Threaded 4C Distance Checker (Sound Case A1, A2, B on BOTH Halves)
// ---------------------------------------------------------------------------

struct FourCJob {
    int half = 0;
    int kind = 0;   // 0 = Case B (u1=0), 1 = Case A2 (wt(u1)=1), 2 = Case A1 (wt(u1)>=2)
    int w1 = 0;
    int w2 = 0;     // for A2: r2 = wt(u2 \ {0}); for A1/B: full w2
    int param0 = 0; // Case B: s1; Case A2: c0 (u2[0]); Case A1: orbit o
    int param1 = -1;// Case B: s2 (-1 if w2==2); Case A2: orbit o; Case A1: scalar c1 (1..Q-1)
};

template <typename VecT>
static void run_4c_exact(
    Subkind sk,
    int m,
    const std::vector<int>& a,
    const std::vector<int>& b,
    int max_bad,
    const MultGroup& mg,
    const FieldTables& ft,
    int n_threads,
    VerifyState& st
) {
    static constexpr int Q = VecT::Q;
    const int max_w = max_bad / 2;

    std::vector<int> a_star = circ_star(a, ft);
    std::vector<int> b_star = circ_star(b, ft);

    // Half 0: M = [[P0, Q0], [R0, S0]]
    // Half 1: eps * M^* = [[P1, Q1], [R1, S1]]
    std::vector<int> P[2], Qm[2], R[2], Sm[2];
    if (sk == Subkind::F2_TYPE2_4C || sk == Subkind::F4_HERM_4C) {
        P[0] = a;       Qm[0] = b;       R[0] = b_star; Sm[0] = a_star;
        P[1] = a_star;  Qm[1] = b;       R[1] = b_star; Sm[1] = a;
    } else {
        // F3 Type III 4C: M = [[A, B], [-B^T, A^T]], -M^T = [[-A^T, B], [-B^T, -A]]
        std::vector<int> neg_b_star = vec_neg(b_star, ft);
        P[0] = a;                       Qm[0] = b; R[0] = neg_b_star; Sm[0] = a_star;
        P[1] = vec_neg(a_star, ft);     Qm[1] = b; R[1] = neg_b_star; Sm[1] = vec_neg(a, ft);
    }

    std::vector<std::array<VecT, Q - 1>> Pr[2], Qr[2], Rr[2], Sr[2];
    for (int h = 0; h < 2; ++h) {
        Pr[h] = build_circ_rows<VecT>(P[h], ft);
        Qr[h] = build_circ_rows<VecT>(Qm[h], ft);
        Rr[h] = build_circ_rows<VecT>(R[h], ft);
        Sr[h] = build_circ_rows<VecT>(Sm[h], ft);
    }

    // Immediate base checks on BOTH halves:
    //   - (w1=1, w2=0): u1 = e_0, u2 = 0
    //   - (w1=0, w2=1): u1 = 0, u2 = e_0
    //   - (w1=1, u2={0}): u1 = e_0, u2 = c0 * e_0 for c0 in 1..Q-1 (when max_w >= 2)
    uint64_t init_ops = 0;
    for (int h = 0; h < 2 && !st.should_stop(); ++h) {
        if (max_w >= 1) {
            int wt_a = 1 + VecT::wt(Pr[h][0][0]) + VecT::wt(Qr[h][0][0]);
            if (!st.add_ops(init_ops, 1)) break;
            if (wt_a <= max_bad) { st.record_low(wt_a, h); break; }

            int wt_b = 1 + VecT::wt(Rr[h][0][0]) + VecT::wt(Sr[h][0][0]);
            if (!st.add_ops(init_ops, 1)) break;
            if (wt_b <= max_bad) { st.record_low(wt_b, h); break; }
        }
        if (max_w >= 2) {
            for (int c0 = 1; c0 < Q; ++c0) {
                VecT v1 = VecT::add(Pr[h][0][0], Rr[h][0][c0 - 1]);
                VecT v2 = VecT::add(Qr[h][0][0], Sr[h][0][c0 - 1]);
                int wt = 2 + VecT::wt(v1) + VecT::wt(v2);
                if (!st.add_ops(init_ops, 1)) break;
                if (wt <= max_bad) { st.record_low(wt, h); break; }
            }
        }
    }
    st.flush_ops(init_ops);
    if (st.should_stop() || max_w < 2) return;

    // Build deterministic job queue across BOTH halves unconditionally
    std::vector<FourCJob> jobs;
    for (int h = 0; h < 2; ++h) {
        // Case B: w1 = 0, 2 <= w2 <= max_w (G_aff canonical on u2)
        for (int w2 = 2; w2 <= max_w; ++w2) {
            for (int s1 : mg.orb_reps) {
                if (s1 > m - (w2 - 1)) break;
                if (w2 == 2) {
                    jobs.push_back({h, 0, 0, 2, s1, -1});
                } else {
                    uint64_t forb0 = mg.bad_diff[s1] | (mg.bad_diff[s1] << s1);
                    int lim2 = m - (w2 - 2);
                    int S3[3] = {0, s1, 0};
                    for (int s2 = s1 + 1; s2 <= lim2; ++s2) {
                        if ((forb0 >> s2) & 1ULL) continue;
                        S3[2] = s2;
                        if (mg.is_canon_prefix(S3, 3)) {
                            jobs.push_back({h, 0, 0, w2, s1, s2});
                        }
                    }
                }
            }
        }

        // Case A2: w1 = 1 (u1 = e_0), u2[0] = c0 in 0..Q-1, r2 = wt(u2 \ {0}) >= 1
        for (int c0 = 0; c0 < Q; ++c0) {
            int u2_0_wt = (c0 != 0) ? 1 : 0;
            for (int r2 = 1; 1 + u2_0_wt + r2 <= max_w; ++r2) {
                for (int o = 0; o < mg.n_orbs_nz; ++o) {
                    if (static_cast<int>(mg.pool_nz[o].size()) < r2 - 1) continue;
                    jobs.push_back({h, 1, 1, r2, c0, o});
                }
            }
        }

        // Case A1: 2 <= w1 <= max_w, 0 <= w2 <= max_w - w1 (u1[0]=1, u1[rep[o]]=c1, rest in pool[o], u2 unrestricted)
        for (int w1 = 2; w1 <= max_w; ++w1) {
            for (int w2 = 0; w1 + w2 <= max_w; ++w2) {
                for (int o = 0; o < mg.n_orbs_nz; ++o) {
                    if (static_cast<int>(mg.pool_nz[o].size()) < w1 - 2) continue;
                    for (int c1 = 1; c1 < Q; ++c1) {
                        jobs.push_back({h, 2, w1, w2, o, c1});
                    }
                }
            }
        }
    }

    std::atomic<size_t> next_job{0};
    const int eff_threads = std::max(1, std::min<int>(n_threads, static_cast<int>(jobs.size())));

    auto worker = [&]() {
        uint64_t local_ops = 0;
        int S[64];

        // Unrestricted u2 DFS over 0..m-1 (used by Case A1)
        auto dfs_u2_all = [&](auto&& self, int h, int start, int rem, int rem_bad,
                              const VecT& v1, const VecT& v2) -> void {
            if (st.should_stop()) return;
            if (rem == 0) {
                if (VecT::wt(v1) + VecT::wt(v2) <= rem_bad) {
                    st.record_low((max_bad - rem_bad) + VecT::wt(v1) + VecT::wt(v2), h);
                }
                st.add_ops(local_ops, 1);
                return;
            }
            const auto& Rrows = Rr[h];
            const auto& Srows = Sr[h];
            if (rem == 1) {
                for (int j = start; j < m; ++j) {
                    const auto& rr = Rrows[j];
                    const auto& sr = Srows[j];
                    for (int s = 1; s < Q; ++s) {
                        int wt1 = VecT::wt_add(v1, rr[s - 1]);
                        if (wt1 <= rem_bad) {
                            int wt2 = VecT::wt_add(v2, sr[s - 1]);
                            if (wt1 + wt2 <= rem_bad) {
                                st.record_low((max_bad - rem_bad) + wt1 + wt2, h);
                                return;
                            }
                        }
                    }
                    if (!st.add_ops(local_ops, static_cast<uint64_t>(Q - 1))) return;
                }
                return;
            }
            const int lim = m - rem;
            for (int j = start; j <= lim; ++j) {
                const auto& rr = Rrows[j];
                const auto& sr = Srows[j];
                for (int s = 1; s < Q; ++s) {
                    self(self, h, j + 1, rem - 1, rem_bad,
                         VecT::add(v1, rr[s - 1]), VecT::add(v2, sr[s - 1]));
                    if (st.should_stop()) return;
                }
            }
        };

        // Pool DFS on u2 (used by Case A2)
        auto dfs_u2_pool = [&](auto&& self, int h, const std::vector<int>& pool, int pidx,
                               int rem, int rem_bad, const VecT& v1, const VecT& v2) -> void {
            if (st.should_stop()) return;
            if (rem == 0) {
                if (VecT::wt(v1) + VecT::wt(v2) <= rem_bad) {
                    st.record_low((max_bad - rem_bad) + VecT::wt(v1) + VecT::wt(v2), h);
                }
                st.add_ops(local_ops, 1);
                return;
            }
            const int psz = static_cast<int>(pool.size());
            const auto& Rrows = Rr[h];
            const auto& Srows = Sr[h];
            if (rem == 1) {
                for (int idx = pidx; idx < psz; ++idx) {
                    int pos = pool[idx];
                    const auto& rr = Rrows[pos];
                    const auto& sr = Srows[pos];
                    for (int s = 1; s < Q; ++s) {
                        int wt1 = VecT::wt_add(v1, rr[s - 1]);
                        if (wt1 <= rem_bad) {
                            int wt2 = VecT::wt_add(v2, sr[s - 1]);
                            if (wt1 + wt2 <= rem_bad) {
                                st.record_low((max_bad - rem_bad) + wt1 + wt2, h);
                                return;
                            }
                        }
                    }
                    if (!st.add_ops(local_ops, static_cast<uint64_t>(Q - 1))) return;
                }
                return;
            }
            const int lim = psz - rem;
            for (int idx = pidx; idx <= lim; ++idx) {
                int pos = pool[idx];
                const auto& rr = Rrows[pos];
                const auto& sr = Srows[pos];
                for (int s = 1; s < Q; ++s) {
                    self(self, h, pool, idx + 1, rem - 1, rem_bad,
                         VecT::add(v1, rr[s - 1]), VecT::add(v2, sr[s - 1]));
                    if (st.should_stop()) return;
                }
            }
        };

        // Pool DFS on u1 (used by Case A1, chaining into dfs_u2_all)
        auto dfs_u1_pool = [&](auto&& self, int h, const std::vector<int>& pool, int pidx,
                               int rem1, int w2, int rem_bad, const VecT& v1, const VecT& v2) -> void {
            if (st.should_stop()) return;
            if (rem1 == 0) {
                dfs_u2_all(dfs_u2_all, h, 0, w2, rem_bad, v1, v2);
                return;
            }
            const int psz = static_cast<int>(pool.size());
            const auto& Prows = Pr[h];
            const auto& Qrows = Qr[h];
            if (rem1 == 1 && w2 == 0) {
                for (int idx = pidx; idx < psz; ++idx) {
                    int pos = pool[idx];
                    const auto& pr = Prows[pos];
                    const auto& qr = Qrows[pos];
                    for (int s = 1; s < Q; ++s) {
                        int wt1 = VecT::wt_add(v1, pr[s - 1]);
                        if (wt1 <= rem_bad) {
                            int wt2 = VecT::wt_add(v2, qr[s - 1]);
                            if (wt1 + wt2 <= rem_bad) {
                                st.record_low((max_bad - rem_bad) + wt1 + wt2, h);
                                return;
                            }
                        }
                    }
                    if (!st.add_ops(local_ops, static_cast<uint64_t>(Q - 1))) return;
                }
                return;
            }
            const int lim = psz - rem1;
            for (int idx = pidx; idx <= lim; ++idx) {
                int pos = pool[idx];
                const auto& pr = Prows[pos];
                const auto& qr = Qrows[pos];
                for (int s = 1; s < Q; ++s) {
                    self(self, h, pool, idx + 1, rem1 - 1, w2, rem_bad,
                         VecT::add(v1, pr[s - 1]), VecT::add(v2, qr[s - 1]));
                    if (st.should_stop()) return;
                }
            }
        };

        // G_aff canonical DFS on u2 (used by Case B)
        auto dfs_case_b = [&](auto&& self, int h, int w2, int depth, int prev, uint64_t forb,
                              int rem_bad, const VecT& v1, const VecT& v2, uint64_t bd) -> void {
            if (st.should_stop()) return;
            const auto& Rrows = Rr[h];
            const auto& Srows = Sr[h];
            if (depth == w2 - 1) {
                for (int pos = prev + 1; pos < m; ++pos) {
                    if ((forb >> pos) & 1ULL) continue;
                    const auto& rr = Rrows[pos];
                    const auto& sr = Srows[pos];
                    for (int s = 1; s < Q; ++s) {
                        int wt1 = VecT::wt_add(v1, rr[s - 1]);
                        if (wt1 <= rem_bad) {
                            int wt2 = VecT::wt_add(v2, sr[s - 1]);
                            if (wt1 + wt2 <= rem_bad) {
                                st.record_low((max_bad - rem_bad) + wt1 + wt2, h);
                                return;
                            }
                        }
                    }
                    if (!st.add_ops(local_ops, static_cast<uint64_t>(Q - 1))) return;
                }
                return;
            }
            const int lim = m - (w2 - depth);
            for (int pos = prev + 1; pos <= lim; ++pos) {
                if ((forb >> pos) & 1ULL) continue;
                S[depth] = pos;
                if (!mg.is_canon_prefix(S, depth + 1)) continue;
                uint64_t nforb = forb | (bd << pos);
                const auto& rr = Rrows[pos];
                const auto& sr = Srows[pos];
                for (int s = 1; s < Q; ++s) {
                    self(self, h, w2, depth + 1, pos, nforb, rem_bad,
                         VecT::add(v1, rr[s - 1]), VecT::add(v2, sr[s - 1]), bd);
                    if (st.should_stop()) return;
                }
            }
        };

        while (!st.should_stop()) {
            size_t jidx = next_job.fetch_add(1, std::memory_order_relaxed);
            if (jidx >= jobs.size()) break;
            const FourCJob& jb = jobs[jidx];
            const int h = jb.half;

            if (jb.kind == 0) {
                // Case B: u1 = 0, wt(u2) = jb.w2 >= 2
                const int w2 = jb.w2;
                const int s1 = jb.param0;
                const int rem_bad = max_bad - w2;
                const VecT& b1 = Rr[h][0][0];
                const VecT& b2 = Sr[h][0][0];
                if (w2 == 2) {
                    for (int c1 = 1; c1 < Q; ++c1) {
                        int wt1 = VecT::wt_add(b1, Rr[h][s1][c1 - 1]);
                        if (wt1 <= rem_bad) {
                            int wt2 = VecT::wt_add(b2, Sr[h][s1][c1 - 1]);
                            if (wt1 + wt2 <= rem_bad) {
                                st.record_low(w2 + wt1 + wt2, h);
                                break;
                            }
                        }
                    }
                    st.add_ops(local_ops, static_cast<uint64_t>(Q - 1));
                } else {
                    const int s2 = jb.param1;
                    const uint64_t bd = mg.bad_diff[s1];
                    S[0] = 0; S[1] = s1; S[2] = s2;
                    uint64_t forb2 = bd | (bd << s1) | (bd << s2);
                    for (int c1 = 1; c1 < Q && !st.should_stop(); ++c1) {
                        VecT v1_1 = VecT::add(b1, Rr[h][s1][c1 - 1]);
                        VecT v2_1 = VecT::add(b2, Sr[h][s1][c1 - 1]);
                        for (int c2 = 1; c2 < Q && !st.should_stop(); ++c2) {
                            VecT v1_2 = VecT::add(v1_1, Rr[h][s2][c2 - 1]);
                            VecT v2_2 = VecT::add(v2_1, Sr[h][s2][c2 - 1]);
                            if (w2 == 3) {
                                int wt = 3 + VecT::wt(v1_2) + VecT::wt(v2_2);
                                if (wt <= max_bad) { st.record_low(wt, h); break; }
                                if (!st.add_ops(local_ops, 1)) break;
                            } else {
                                dfs_case_b(dfs_case_b, h, w2, 3, s2, forb2, rem_bad, v1_2, v2_2, bd);
                            }
                        }
                    }
                }
            } else if (jb.kind == 1) {
                // Case A2: u1 = e_0, u2[0] = c0, r2 = wt(u2 \ {0}) >= 1, min-orbit = o
                const int c0 = jb.param0;
                const int o = jb.param1;
                const int r2 = jb.w2;
                const int u2_0_wt = (c0 != 0) ? 1 : 0;
                const int rem_bad = max_bad - (1 + u2_0_wt + r2);
                const int rep = mg.orb_rep_nz[o];
                VecT b1 = (c0 == 0) ? Pr[h][0][0] : VecT::add(Pr[h][0][0], Rr[h][0][c0 - 1]);
                VecT b2 = (c0 == 0) ? Qr[h][0][0] : VecT::add(Qr[h][0][0], Sr[h][0][c0 - 1]);
                for (int cs = 1; cs < Q && !st.should_stop(); ++cs) {
                    VecT v1 = VecT::add(b1, Rr[h][rep][cs - 1]);
                    VecT v2 = VecT::add(b2, Sr[h][rep][cs - 1]);
                    dfs_u2_pool(dfs_u2_pool, h, mg.pool_nz[o], 0, r2 - 1, rem_bad, v1, v2);
                }
            } else {
                // Case A1: wt(u1) = w1 >= 2, wt(u2) = w2 >= 0, u1[0]=1, u1[rep[o]]=c1
                const int w1 = jb.w1;
                const int w2 = jb.w2;
                const int o = jb.param0;
                const int c1 = jb.param1;
                const int rem_bad = max_bad - (w1 + w2);
                const int rep = mg.orb_rep_nz[o];
                VecT v1 = VecT::add(Pr[h][0][0], Pr[h][rep][c1 - 1]);
                VecT v2 = VecT::add(Qr[h][0][0], Qr[h][rep][c1 - 1]);
                dfs_u1_pool(dfs_u1_pool, h, mg.pool_nz[o], 0, w1 - 2, w2, rem_bad, v1, v2);
            }
        }
        st.flush_ops(local_ops);
    };

    if (eff_threads <= 1) {
        worker();
    } else {
        std::vector<std::thread> threads;
        threads.reserve(eff_threads);
        for (int t = 0; t < eff_threads; ++t) threads.emplace_back(worker);
        for (auto& th : threads) th.join();
    }
}

static bool parse_u64_strict(const std::string& s, uint64_t& out) {
    if (s.empty()) return false;
    for (char ch : s) if (ch < '0' || ch > '9') return false;
    errno = 0;
    char* endp = nullptr;
    unsigned long long v = std::strtoull(s.c_str(), &endp, 10);
    if (errno == ERANGE || !endp || *endp != '\0') return false;
    out = static_cast<uint64_t>(v);
    return true;
}

}  // namespace

int main(int argc, char** argv) {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);

    int n_threads = 2;
    uint64_t max_ops = 25000000000ULL;  // 25B default op cap

    for (int i = 1; i < argc; ++i) {
        std::string arg = argv[i];
        if (arg == "--threads") {
            if (i + 1 >= argc) {
                std::cout << "FAIL INVALID missing_threads_arg\n";
                return 2;
            }
            uint64_t tv = 0;
            if (!parse_u64_strict(argv[++i], tv) || tv == 0) {
                std::cout << "FAIL INVALID bad_threads_arg\n";
                return 2;
            }
            n_threads = static_cast<int>(std::min<uint64_t>(6ULL, std::max<uint64_t>(1ULL, tv)));
        } else if (arg == "--max-ops") {
            if (i + 1 >= argc) {
                std::cout << "FAIL INVALID missing_max_ops_arg\n";
                return 2;
            }
            if (!parse_u64_strict(argv[++i], max_ops) || max_ops == 0) {
                std::cout << "FAIL INVALID bad_max_ops_arg\n";
                return 2;
            }
        } else {
            std::cout << "FAIL INVALID unknown_arg\n";
            return 2;
        }
    }

    std::string magic, subkind_str;
    int L = 0, d = 0, alpha = 0, n_gens = 0;
    if (!(std::cin >> magic >> subkind_str >> L >> d >> alpha >> n_gens) || magic != "W11_SD") {
        std::cout << "FAIL INVALID bad_header\n";
        return 2;
    }

    SubkindInfo info{};
    if (!parse_subkind(subkind_str, info)) {
        std::cout << "FAIL INVALID unknown_subkind\n";
        return 2;
    }

    if (L < 2 || L > info.max_block) {
        std::cout << "FAIL INVALID block_len_out_of_range\n";
        return 2;
    }
    if (info.kind == Subkind::F2_TYPE2_BDC && (L % 4 != 3)) {
        std::cout << "FAIL INVALID f2_type2_bdc_ell_mod4\n";
        return 2;
    }
    if (info.kind == Subkind::F2_TYPE2_4C && (L % 2 != 0)) {
        std::cout << "FAIL INVALID f2_type2_4c_m_even\n";
        return 2;
    }
    if (info.kind == Subkind::F3_TYPE3_BDC && (L % 2 != 1)) {
        std::cout << "FAIL INVALID f3_type3_bdc_ell_odd\n";
        return 2;
    }

    const int n = (info.structure == 0) ? (2 * L) : ((info.structure == 1) ? (2 * L + 2) : (4 * L));
    const int d_singleton = n / 2 + 1;
    if (d < info.d_step || d > d_singleton || (d % info.d_step) != 0) {
        std::cout << "FAIL INVALID bad_distance_d\n";
        return 2;
    }
    if (info.structure == 1) {
        if (info.kind == Subkind::F2_TYPE2_BDC) {
            if (alpha != 0) {
                std::cout << "FAIL INVALID f2_type2_bdc_alpha_nonzero\n";
                return 2;
            }
        } else if (alpha < 0 || alpha >= info.q_eff) {
            std::cout << "FAIL INVALID bad_alpha\n";
            return 2;
        }
    } else if (alpha != 0) {
        std::cout << "FAIL INVALID alpha_must_be_zero\n";
        return 2;
    }

    if (n_gens < 0 || n_gens > L) {
        std::cout << "FAIL INVALID bad_n_gens\n";
        return 2;
    }
    std::vector<int> gens(n_gens);
    for (int i = 0; i < n_gens; ++i) {
        if (!(std::cin >> gens[i])) {
            std::cout << "FAIL INVALID missing_mult_gen\n";
            return 2;
        }
        if (gens[i] < 1 || gens[i] >= L || std::gcd(gens[i], L) != 1) {
            std::cout << "FAIL INVALID invalid_mult_gen\n";
            return 2;
        }
    }

    std::vector<int> a(L);
    for (int i = 0; i < L; ++i) {
        if (!(std::cin >> a[i]) || a[i] < 0 || a[i] >= info.q_eff) {
            std::cout << "FAIL INVALID bad_a_coeff\n";
            return 2;
        }
    }
    std::vector<int> b;
    if (info.structure == 2) {
        b.resize(L);
        for (int i = 0; i < L; ++i) {
            if (!(std::cin >> b[i]) || b[i] < 0 || b[i] >= info.q_eff) {
                std::cout << "FAIL INVALID bad_b_coeff\n";
                return 2;
            }
        }
    }
    std::string extra_tok;
    if (std::cin >> extra_tok) {
        std::cout << "FAIL INVALID trailing_tokens\n";
        return 2;
    }

    // Re-validate exact multiplier invariance on a (and b for 4C) inside C++!
    for (int g : gens) {
        for (int k = 0; k < L; ++k) {
            int gk = (g * k) % L;
            if (a[gk] != a[k]) {
                std::cout << "FAIL INVALID mult_gen_not_invariant_a\n";
                return 2;
            }
            if (info.structure == 2 && b[gk] != b[k]) {
                std::cout << "FAIL INVALID mult_gen_not_invariant_b\n";
                return 2;
            }
        }
    }

    const FieldTables ft = FieldTables::build(info.q_eff);
    std::string orth_err;
    if (!verify_orthogonality_and_divisibility(info, L, alpha, a, b, ft, orth_err)) {
        std::cout << "FAIL INVALID " << orth_err << "\n";
        return 2;
    }

    const int max_bad = d - info.d_step;
    if (max_bad <= 1) {
        // Since I + M M^* = 0 implies M is invertible, every nonzero codeword has wt >= 2
        // (and divisible by d_step, hence >= d).
        std::cout << "PASS W11_SD " << info.name << " n=" << n << " d=" << d << " ops=0\n";
        return 0;
    }

    MultGroup mg;
    mg.init(L, gens);

    VerifyState st;
    st.max_ops = max_ops;
    st.flush_step = std::min<uint64_t>(4096ULL, std::max<uint64_t>(1ULL, max_ops / 4ULL));

    if (info.structure == 0 || info.structure == 1) {
        const bool is_bdc = (info.structure == 1);
        const std::vector<int> a_star = circ_star(a, ft);
        const int alpha1 = is_bdc ? ft.conj[alpha] : 0;
        const bool check_half1 = (a_star != a) || (is_bdc && alpha1 != alpha);
        if (info.q_eff == 2) {
            run_dc_bdc_exact<VecF2>(is_bdc, L, alpha, alpha1, a, a_star, check_half1, max_bad, mg, ft, n_threads, st);
        } else if (info.q_eff == 3) {
            run_dc_bdc_exact<VecF3>(is_bdc, L, alpha, alpha1, a, a_star, check_half1, max_bad, mg, ft, n_threads, st);
        } else if (info.q_eff == 4) {
            run_dc_bdc_exact<VecF4>(is_bdc, L, alpha, alpha1, a, a_star, check_half1, max_bad, mg, ft, n_threads, st);
        } else if (info.q_eff == 9) {
            run_dc_bdc_exact<VecF9>(is_bdc, L, alpha, alpha1, a, a_star, check_half1, max_bad, mg, ft, n_threads, st);
        } else {
            run_dc_bdc_exact<VecF16>(is_bdc, L, alpha, alpha1, a, a_star, check_half1, max_bad, mg, ft, n_threads, st);
        }
    } else {
        if (info.q_eff == 2) {
            run_4c_exact<VecF2>(info.kind, L, a, b, max_bad, mg, ft, n_threads, st);
        } else if (info.q_eff == 3) {
            run_4c_exact<VecF3>(info.kind, L, a, b, max_bad, mg, ft, n_threads, st);
        } else {
            run_4c_exact<VecF4>(info.kind, L, a, b, max_bad, mg, ft, n_threads, st);
        }
    }

    const uint64_t final_ops = st.global_ops.load(std::memory_order_relaxed);
    if (st.has_low) {
        std::cout << "FAIL LOW_WEIGHT wt=" << st.low_wt << " half=" << st.low_half << "\n";
        return 1;
    }
    if (st.stop_code.load(std::memory_order_relaxed) == 2 || final_ops > max_ops) {
        std::cout << "FAIL OP_LIMIT ops=" << final_ops << "\n";
        return 3;
    }
    std::cout << "PASS W11_SD " << info.name << " n=" << n << " d=" << d << " ops=" << final_ops << "\n";
    return 0;
}
