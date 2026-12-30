// Independent Multi-Core C++17 Exact-Distance Verifier for exact_stabilizer_v1.
//
// Zero external dependencies (pure C++17 stdlib + pthreads). Zero shared source
// code with exact_core/cpp/exact_search_kernel.cpp. Fail-closed on invalid
// parameters, reducible mod_poly (Rabin test), rank/orthogonality failure,
// invalid monomial automorphisms, table-limit overflow (exit 3), op-limit
// overflow (exit 4), purity violations (exit 1), or any non-stabilizer logical
// operator / k=0 stabilizer element of weight <= d_target - 1 (exit 1).
//
// Supported query protocols on stdin (strict integer tokens):
//   1. LINEAR <p> <deg> <n> <r_H> <r_S> <k_val> <d_target> <pure_to> <n_auts>
//      <mod_poly[0..deg]>
//      <r_H rows of H, each n ints in 0..p^deg-1>
//      <r_S rows of S, each n ints in 0..p^deg-1>
//      <n_auts automorphism lines: perm[0..n-1] scale[0..n-1]>
//      Verifies:
//        - rank(H) == r_H, rank(S) == r_S, S subset ker(H) (if k_val >= 1)
//        - Every automorphism preserves ker(H) (and S if k_val >= 1)
//        - If k_val == 0: min nonzero weight in ker(H) >= d_target (pure_to == d_target)
//        - If k_val >= 1: min weight in ker(H) \ S >= d_target, and min nonzero
//          weight in S >= pure_to
//
//   2. SYMPLECTIC <p> <m> <n> <r_fp> <k_val> <d_target> <pure_to> <n_auts>
//      <r_fp rows of S in canonical split_xz [X | Z], each 2*m*n ints in 0..p-1>
//      <n_auts site-permutation lines: perm[0..n-1]>  (checked to preserve S)
//      Verifies:
//        - rank_{F_p}(S) == r_fp == m*(n - k_val)
//        - X Z^T - Z X^T == 0 (mod p)
//        - If k_val == 0: min nonzero site-weight in S >= d_target
//        - If k_val >= 1: min site-weight in N(S) \ S >= d_target, and min nonzero
//          site-weight in S >= pure_to
//
// CLI:
//   exact_stabilizer_verifier [--threads T] [--max-ops M] [--max-table K]
//
// Exit codes:
//   0: PASS <MODE> algo=<...> d=<d> pure_to=<pt> min_stab_wt=<w> ops=<ops>
//   1: FAIL LOW_WEIGHT wt=<w> ...  OR  FAIL PURITY stab_wt=<w> required=<pt>
//   2: FAIL INVALID <reason>
//   3: FAIL TABLE_LIMIT needed=<n> limit=<l>
//   4: FAIL OP_LIMIT ops=<o> limit=<l>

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
#include <sstream>
#include <string>
#include <thread>
#include <vector>

namespace {

constexpr int kMaxN = 256;
constexpr int kMaxQ = 256;
constexpr int kMaxFpCols = 1024;
constexpr int kMaxAutGroup = 4096;
constexpr uint64_t kDefaultMaxOps = 20000000000ULL;
constexpr uint64_t kDefaultMaxTable = 80000000ULL;
constexpr uint64_t kGrayLimit = 10000000ULL;
constexpr uint64_t kInfOps = 1000000000000000000ULL;

static inline uint64_t sat_add(uint64_t a, uint64_t b) {
    return (a > kInfOps - b) ? kInfOps : (a + b);
}

static inline uint64_t sat_mul(uint64_t a, uint64_t b) {
    if (a == 0 || b == 0) return 0;
    if (a > kInfOps / b) return kInfOps;
    return a * b;
}

static uint64_t safe_comb(int n, int k) {
    if (k < 0 || k > n) return 0;
    if (k == 0 || k == n) return 1;
    if (k > n - k) k = n - k;
    __uint128_t res = 1;
    for (int i = 1; i <= k; ++i) {
        res = (res * static_cast<uint64_t>(n - k + i)) / static_cast<uint64_t>(i);
        if (res >= kInfOps) return kInfOps;
    }
    return static_cast<uint64_t>(res);
}

static uint64_t safe_pow_u64(uint64_t base, int exp) {
    uint64_t r = 1;
    uint64_t b = base;
    int e = exp;
    while (e > 0) {
        if (e & 1) r = sat_mul(r, b);
        e >>= 1;
        if (e > 0) b = sat_mul(b, b);
    }
    return r;
}

static uint64_t safe_proj_count(int q, int dim) {
    if (dim <= 0) return 0;
    if (q == 2) {
        if (dim >= 60) return kInfOps;
        return (1ULL << dim) - 1ULL;
    }
    uint64_t total = 0;
    uint64_t pwr = 1;
    for (int i = 0; i < dim; ++i) {
        total = sat_add(total, pwr);
        if (total >= kInfOps) return kInfOps;
        pwr = sat_mul(pwr, static_cast<uint64_t>(q));
    }
    return total;
}

static uint64_t count_combos_weighted(int pool_sz, int max_w, uint64_t nz_choices) {
    if (max_w <= 0 || pool_sz <= 0) return 0;
    if (max_w > pool_sz) max_w = pool_sz;
    uint64_t total = 0;
    uint64_t c = 1;
    uint64_t pwr = 1;
    for (int s = 1; s <= max_w; ++s) {
        uint64_t num = static_cast<uint64_t>(pool_sz - s + 1);
        uint64_t den = static_cast<uint64_t>(s);
        uint64_t g = std::gcd(c, den);
        c /= g;
        den /= g;
        num /= den;
        c = sat_mul(c, num);
        pwr = sat_mul(pwr, nz_choices);
        total = sat_add(total, sat_mul(c, pwr));
        if (total >= kInfOps) return kInfOps;
    }
    return total;
}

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

static int bits_for_alphabet(int Q) {
    int b = 1;
    while ((1 << b) < Q) ++b;
    return b;
}

// ---------------------------------------------------------------------------
// Rabin Irreducibility & Exact Finite Field F_{p^deg} (Q <= 256)
// ---------------------------------------------------------------------------

static bool check_poly_irreducible(int p, int deg, const std::vector<int>& mod_poly) {
    if (!is_prime_int(p) || deg < 1 || static_cast<int>(mod_poly.size()) != deg + 1) return false;
    if (mod_poly[deg] != 1) return false;
    for (int c : mod_poly) {
        if (c < 0 || c >= p) return false;
    }
    if (deg == 1) return true;
    if (mod_poly[0] == 0) return false;

    auto trim = [](std::vector<int>& a) {
        while (a.size() > 1 && a.back() == 0) a.pop_back();
    };
    auto inv_fp = [&](int a) -> int {
        int res = 1, b = ((a % p) + p) % p, e = p - 2;
        while (e > 0) {
            if (e & 1) res = (res * b) % p;
            b = (b * b) % p;
            e >>= 1;
        }
        return res;
    };
    auto poly_mod = [&](std::vector<int> a, const std::vector<int>& m) {
        trim(a);
        int dm = static_cast<int>(m.size()) - 1;
        int inv_lead = inv_fp(m[dm]);
        while (static_cast<int>(a.size()) - 1 >= dm && !(a.size() == 1 && a[0] == 0)) {
            int sh = static_cast<int>(a.size()) - 1 - dm;
            int fac = (a.back() * inv_lead) % p;
            for (int j = 0; j <= dm; ++j) {
                a[sh + j] = ((a[sh + j] - fac * m[j]) % p + p) % p;
            }
            trim(a);
        }
        return a;
    };
    auto poly_mul_mod = [&](const std::vector<int>& a, const std::vector<int>& b) {
        std::vector<int> prod(a.size() + b.size() - 1, 0);
        for (size_t i = 0; i < a.size(); ++i) {
            if (!a[i]) continue;
            for (size_t j = 0; j < b.size(); ++j) {
                if (b[j]) prod[i + j] = (prod[i + j] + a[i] * b[j]) % p;
            }
        }
        return poly_mod(std::move(prod), mod_poly);
    };
    auto poly_pow_mod = [&](std::vector<int> base, uint64_t exp) {
        std::vector<int> res = {1};
        base = poly_mod(std::move(base), mod_poly);
        while (exp > 0) {
            if (exp & 1ULL) res = poly_mul_mod(res, base);
            exp >>= 1ULL;
            if (exp > 0) base = poly_mul_mod(base, base);
        }
        return res;
    };
    auto poly_gcd = [&](std::vector<int> a, std::vector<int> b) {
        trim(a);
        trim(b);
        while (!(b.size() == 1 && b[0] == 0)) {
            std::vector<int> r = poly_mod(std::move(a), b);
            a = std::move(b);
            b = std::move(r);
        }
        return a;
    };

    // Rabin: x^{p^deg} == x (mod f) and gcd(f, x^{p^{deg/ell}} - x) == 1 for prime ell | deg.
    std::vector<int> prime_divs;
    int tmp = deg;
    for (int d = 2; d * d <= tmp; ++d) {
        if (tmp % d == 0) {
            prime_divs.push_back(d);
            while (tmp % d == 0) tmp /= d;
        }
    }
    if (tmp > 1) prime_divs.push_back(tmp);

    std::vector<int> h = {0, 1};
    for (int k = 1; k <= deg; ++k) {
        h = poly_pow_mod(h, static_cast<uint64_t>(p));
        for (int ell : prime_divs) {
            if (k == deg / ell) {
                std::vector<int> diff = h;
                if (diff.size() < 2) diff.resize(2, 0);
                diff[1] = (diff[1] - 1 + p) % p;
                trim(diff);
                std::vector<int> g = poly_gcd(mod_poly, diff);
                if (g.size() > 1) return false;
            }
        }
    }
    return (h.size() == 2 && h[0] == 0 && h[1] == 1);
}

struct GF {
    int p = 2;
    int deg = 1;
    int Q = 2;
    int bits = 1;
    uint16_t add[kMaxQ][kMaxQ]{};
    uint16_t sub[kMaxQ][kMaxQ]{};
    uint16_t mul[kMaxQ][kMaxQ]{};
    uint16_t inv[kMaxQ]{};
    uint16_t neg[kMaxQ]{};

    bool init(int prime, int d, const std::vector<int>& poly) {
        if (!is_prime_int(prime) || d < 1 || d > 8) return false;
        long long qchk = 1;
        for (int i = 0; i < d; ++i) {
            qchk *= prime;
            if (qchk > kMaxQ) return false;
        }
        if (!check_poly_irreducible(prime, d, poly)) return false;
        p = prime;
        deg = d;
        Q = static_cast<int>(qchk);
        bits = bits_for_alphabet(Q);

        if (deg == 1) {
            for (int a = 0; a < Q; ++a) {
                for (int b = 0; b < Q; ++b) {
                    add[a][b] = static_cast<uint16_t>((a + b) % p);
                    sub[a][b] = static_cast<uint16_t>((a - b + p) % p);
                    mul[a][b] = static_cast<uint16_t>((a * b) % p);
                }
                neg[a] = static_cast<uint16_t>((p - a) % p);
            }
        } else {
            std::vector<int> pw(deg + 1, 1);
            for (int i = 1; i <= deg; ++i) pw[i] = pw[i - 1] * p;
            std::vector<int> da(deg), db(deg), ds(deg), dd(deg), pr(2 * deg);
            auto dec = [&](int u, std::vector<int>& digs) {
                for (int i = 0; i < deg; ++i) digs[i] = (u / pw[i]) % p;
            };
            auto enc = [&](const std::vector<int>& digs) -> uint16_t {
                int s = 0;
                for (int i = 0; i < deg; ++i) s += ((digs[i] % p + p) % p) * pw[i];
                return static_cast<uint16_t>(s);
            };
            for (int a = 0; a < Q; ++a) {
                dec(a, da);
                for (int b = 0; b < Q; ++b) {
                    dec(b, db);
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
        }
        inv[0] = 0;
        for (int a = 1; a < Q; ++a) {
            for (int b = 1; b < Q; ++b) {
                if (mul[a][b] == 1) {
                    inv[a] = static_cast<uint16_t>(b);
                    break;
                }
            }
            if (inv[a] == 0) return false;
        }
        return true;
    }
};

using Mat = std::vector<std::vector<uint16_t>>;

static int rref_ordered(
    const GF& F,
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
            const uint16_t* mp = F.mul[ip];
            for (int j = 0; j < cols; ++j) M[r][j] = mp[M[r][j]];
        }
        for (int i = 0; i < rows; ++i) {
            if (i != r && M[i][c] != 0) {
                uint16_t fac = M[i][c];
                const uint16_t* mf = F.mul[fac];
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

static Mat compute_nullspace(const GF& F, const Mat& M, int rows, int cols) {
    Mat R = M;
    std::vector<int> order(cols);
    for (int c = 0; c < cols; ++c) order[c] = c;
    std::vector<int> pivs;
    int rk = rref_ordered(F, R, rows, cols, order, pivs);
    std::vector<uint8_t> is_piv(cols, 0);
    for (int pc : pivs) is_piv[pc] = 1;
    Mat ns;
    ns.reserve(cols - rk);
    for (int fc = 0; fc < cols; ++fc) {
        if (is_piv[fc]) continue;
        std::vector<uint16_t> vec(cols, 0);
        vec[fc] = 1;
        for (int r = 0; r < rk; ++r) {
            uint16_t val = R[r][fc];
            if (val) vec[pivs[r]] = F.neg[val];
        }
        ns.push_back(std::move(vec));
    }
    return ns;
}

static bool in_rowspace_rref(
    const GF& F,
    const Mat& R,
    const std::vector<int>& pivs,
    int cols,
    const uint16_t* v
) {
    uint16_t tmp[kMaxFpCols];
    std::memcpy(tmp, v, sizeof(uint16_t) * static_cast<size_t>(cols));
    for (size_t i = 0; i < pivs.size(); ++i) {
        uint16_t fac = tmp[pivs[i]];
        if (!fac) continue;
        const uint16_t* mf = F.mul[fac];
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

// ---------------------------------------------------------------------------
// Open-Addressed Lossless Hash Sets (Key64, Key128, Key256; 0 = Empty Sentinel)
// ---------------------------------------------------------------------------

static inline uint64_t splitmix64(uint64_t x) {
    x += 0x9e3779b97f4a7c15ULL;
    x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
    x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL;
    return x ^ (x >> 31);
}

static size_t choose_table_cap(uint64_t expected_entries) {
    uint64_t min_slots = sat_add(sat_mul(expected_entries, 100ULL) / 68ULL, 32ULL);
    size_t cap = 64;
    while (static_cast<uint64_t>(cap) < min_slots) {
        if (cap > (std::numeric_limits<size_t>::max() >> 1)) break;
        cap <<= 1;
    }
    return cap;
}

struct Key256 {
    uint64_t w[4] = {0, 0, 0, 0};
    inline bool is_zero() const { return (w[0] | w[1] | w[2] | w[3]) == 0ULL; }
    inline bool operator==(const Key256& o) const {
        return w[0] == o.w[0] && w[1] == o.w[1] && w[2] == o.w[2] && w[3] == o.w[3];
    }
    inline Key256 operator^(const Key256& o) const {
        return Key256{{w[0] ^ o.w[0], w[1] ^ o.w[1], w[2] ^ o.w[2], w[3] ^ o.w[3]}};
    }
};

struct HashSet64 {
    std::vector<uint64_t> slots;
    size_t mask = 0;
    void init(uint64_t expected) {
        size_t cap = choose_table_cap(expected);
        slots.assign(cap, 0ULL);
        mask = cap - 1;
    }
    inline void insert(uint64_t key) {
        size_t idx = static_cast<size_t>(splitmix64(key)) & mask;
        while (true) {
            uint64_t cur = slots[idx];
            if (cur == 0ULL) {
                slots[idx] = key;
                return;
            }
            if (cur == key) return;
            idx = (idx + 1) & mask;
        }
    }
    inline bool contains(uint64_t key) const {
        size_t idx = static_cast<size_t>(splitmix64(key)) & mask;
        while (true) {
            uint64_t cur = slots[idx];
            if (cur == 0ULL) return false;
            if (cur == key) return true;
            idx = (idx + 1) & mask;
        }
    }
};

struct HashSet128 {
    struct Entry { uint64_t a, b; };
    std::vector<Entry> slots;
    size_t mask = 0;
    static inline size_t hash_key(uint64_t a, uint64_t b) {
        return static_cast<size_t>(splitmix64(a ^ splitmix64(b + 0x517cc1b727220a95ULL)));
    }
    void init(uint64_t expected) {
        size_t cap = choose_table_cap(expected);
        slots.assign(cap, Entry{0ULL, 0ULL});
        mask = cap - 1;
    }
    inline void insert(uint64_t a, uint64_t b) {
        size_t idx = hash_key(a, b) & mask;
        while (true) {
            const Entry& cur = slots[idx];
            if ((cur.a | cur.b) == 0ULL) {
                slots[idx] = Entry{a, b};
                return;
            }
            if (cur.a == a && cur.b == b) return;
            idx = (idx + 1) & mask;
        }
    }
    inline bool contains(uint64_t a, uint64_t b) const {
        size_t idx = hash_key(a, b) & mask;
        while (true) {
            const Entry& cur = slots[idx];
            if ((cur.a | cur.b) == 0ULL) return false;
            if (cur.a == a && cur.b == b) return true;
            idx = (idx + 1) & mask;
        }
    }
};

struct HashSet256 {
    std::vector<Key256> slots;
    size_t mask = 0;
    static inline size_t hash_key(const Key256& k) {
        uint64_t h = splitmix64(k.w[0]);
        h = splitmix64(h ^ (k.w[1] + 0x9e3779b97f4a7c15ULL));
        h = splitmix64(h ^ (k.w[2] + 0x517cc1b727220a95ULL));
        h = splitmix64(h ^ (k.w[3] + 0x94d049bb133111ebULL));
        return static_cast<size_t>(h);
    }
    void init(uint64_t expected) {
        size_t cap = choose_table_cap(expected);
        slots.assign(cap, Key256{});
        mask = cap - 1;
    }
    inline void insert(const Key256& key) {
        size_t idx = hash_key(key) & mask;
        while (true) {
            const Key256& cur = slots[idx];
            if (cur.is_zero()) {
                slots[idx] = key;
                return;
            }
            if (cur == key) return;
            idx = (idx + 1) & mask;
        }
    }
    inline bool contains(const Key256& key) const {
        size_t idx = hash_key(key) & mask;
        while (true) {
            const Key256& cur = slots[idx];
            if (cur.is_zero()) return false;
            if (cur == key) return true;
            idx = (idx + 1) & mask;
        }
    }
};

// ---------------------------------------------------------------------------
// Verified Monomial Automorphism Group & 2-Anchor Orbit Reduction
// ---------------------------------------------------------------------------

struct PermGroup {
    int n = 0;
    std::vector<std::vector<int>> elems;  // includes identity; size <= kMaxAutGroup

    void build(int n_sites, const std::vector<std::vector<int>>& gens) {
        n = n_sites;
        std::vector<int> id(n);
        for (int i = 0; i < n; ++i) id[i] = i;
        elems.clear();
        elems.push_back(id);
        if (gens.empty()) return;

        // BFS closure up to kMaxAutGroup (taking a valid subgroup if larger).
        auto has_perm = [&](const std::vector<int>& p) -> bool {
            for (const auto& e : elems) {
                if (e == p) return true;
            }
            return false;
        };
        for (size_t idx = 0; idx < elems.size() && elems.size() < kMaxAutGroup; ++idx) {
            for (const auto& g : gens) {
                std::vector<int> prod(n);
                for (int i = 0; i < n; ++i) prod[i] = g[elems[idx][i]];
                if (!has_perm(prod)) {
                    elems.push_back(std::move(prod));
                    if (elems.size() >= kMaxAutGroup) break;
                }
            }
        }
        // If closure hit cap, fall back to trivial {id} so we never assume a non-subgroup is closed!
        if (elems.size() >= kMaxAutGroup) {
            // Check closure of current set under generators? Safer: try single-generator subgroups or {id}.
            bool closed = true;
            for (size_t idx = 0; idx < elems.size() && closed; ++idx) {
                for (const auto& g : gens) {
                    std::vector<int> prod(n);
                    for (int i = 0; i < n; ++i) prod[i] = g[elems[idx][i]];
                    if (!has_perm(prod)) {
                        closed = false;
                        break;
                    }
                }
            }
            if (!closed) {
                // Keep largest closed cyclic subgroup generated by a single generator (always closed if order < kMaxAutGroup).
                elems.clear();
                elems.push_back(id);
                for (const auto& g : gens) {
                    std::vector<std::vector<int>> cyc;
                    cyc.push_back(id);
                    std::vector<int> cur = g;
                    while (cur != id && cyc.size() < kMaxAutGroup) {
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
    }
};

struct MitmAnchorTask {
    int anchor1 = -1;
    int anchor2 = -1;  // -1 if 1-anchor task
    std::vector<int> pool;
};

static std::vector<MitmAnchorTask> build_mitm_tasks(int n, const PermGroup& G, int d_target) {
    std::vector<MitmAnchorTask> tasks;
    // Step 1: Partition {0..n-1} into G-orbits.
    std::vector<int> orb_id(n, -1);
    std::vector<int> orb_rep;
    for (int i = 0; i < n; ++i) {
        if (orb_id[i] != -1) continue;
        int oid = static_cast<int>(orb_rep.size());
        orb_rep.push_back(i);
        for (const auto& pi : G.elems) {
            orb_id[pi[i]] = oid;
        }
    }

    const bool use_two_anchor = (d_target >= 4 && G.elems.size() > 1);
    for (size_t o = 0; o < orb_rep.size(); ++o) {
        int r_o = orb_rep[o];
        std::vector<int> p1;
        for (int j = 0; j < n; ++j) {
            if (j != r_o && orb_id[j] >= static_cast<int>(o)) p1.push_back(j);
        }
        if (!use_two_anchor) {
            tasks.push_back(MitmAnchorTask{r_o, -1, std::move(p1)});
            continue;
        }
        // Compute stabilizer G_o = { pi in G : pi(r_o) == r_o }
        std::vector<const std::vector<int>*> stab;
        for (const auto& pi : G.elems) {
            if (pi[r_o] == r_o) stab.push_back(&pi);
        }
        if (stab.size() <= 1) {
            tasks.push_back(MitmAnchorTask{r_o, -1, std::move(p1)});
            continue;
        }
        // Partition p1 into G_o-orbits
        std::vector<int> sub_oid(n, -1);
        std::vector<int> sub_rep;
        for (int j : p1) {
            if (sub_oid[j] != -1) continue;
            int sid = static_cast<int>(sub_rep.size());
            sub_rep.push_back(j);
            for (const auto* pi : stab) {
                sub_oid[(*pi)[j]] = sid;
            }
        }
        for (size_t si = 0; si < sub_rep.size(); ++si) {
            int q_i = sub_rep[si];
            std::vector<int> p2;
            for (int j : p1) {
                if (j != q_i && sub_oid[j] >= static_cast<int>(si)) p2.push_back(j);
            }
            tasks.push_back(MitmAnchorTask{r_o, q_i, std::move(p2)});
        }
    }
    return tasks;
}

// ---------------------------------------------------------------------------
// Exact Syndrome-MITM Engine for LINEAR ker(H) (Pure / k==0)
// ---------------------------------------------------------------------------

static Key256 pack_syndrome(const uint16_t* syn, int r_H, int bits) {
    Key256 out;
    int bit_pos = 0;
    for (int i = 0; i < r_H; ++i) {
        uint64_t val = static_cast<uint64_t>(syn[i]);
        int word = bit_pos >> 6;
        int off = bit_pos & 63;
        out.w[word] |= (val << off);
        if (off + bits > 64) {
            out.w[word + 1] |= (val >> (64 - off));
        }
        bit_pos += bits;
    }
    return out;
}

struct MitmPlan {
    bool feasible = false;
    bool hit_table_limit = false;
    uint64_t needed_table = 0;
    uint64_t est_ops = kInfOps;
    std::vector<int> task_lmax;
    std::vector<int> task_rmax;
};

static MitmPlan plan_linear_mitm(
    const GF& F,
    int r_H,
    int d_target,
    const std::vector<MitmAnchorTask>& tasks,
    uint64_t max_ops,
    uint64_t max_table
) {
    MitmPlan plan;
    if (r_H * F.bits > 256) return plan;
    const uint64_t nz = static_cast<uint64_t>(F.Q - 1);
    uint64_t total_ops = 0;
    uint64_t max_need_tbl = 0;
    plan.task_lmax.resize(tasks.size(), 0);
    plan.task_rmax.resize(tasks.size(), 0);

    for (size_t ti = 0; ti < tasks.size(); ++ti) {
        const auto& t = tasks[ti];
        const int n_anch = (t.anchor2 >= 0) ? 2 : 1;
        const int w_rem = std::max(0, d_target - 1 - n_anch);
        const int P = static_cast<int>(t.pool.size());
        const uint64_t alpha_mult = (t.anchor2 >= 0) ? nz : 1ULL;

        int best_L = -1;
        uint64_t best_task_ops = kInfOps;
        uint64_t smallest_tbl = kInfOps;
        for (int L = 0; L <= w_rem; ++L) {
            int R = w_rem - L;
            uint64_t tbl = count_combos_weighted(P, L, nz);
            if (tbl < smallest_tbl) smallest_tbl = tbl;
            if (tbl > max_table) continue;
            uint64_t probes = sat_add(1ULL, count_combos_weighted(P, R, nz));
            uint64_t task_ops = sat_add(tbl, sat_mul(alpha_mult, probes));
            if (task_ops < best_task_ops) {
                best_task_ops = task_ops;
                best_L = L;
            }
        }
        if (best_L < 0) {
            plan.hit_table_limit = true;
            plan.needed_table = smallest_tbl;
            return plan;
        }
        uint64_t tbl = count_combos_weighted(P, best_L, nz);
        if (tbl > max_need_tbl) max_need_tbl = tbl;
        total_ops = sat_add(total_ops, best_task_ops);
        if (total_ops > max_ops) {
            plan.est_ops = total_ops;
            plan.needed_table = max_need_tbl;
            return plan;
        }
        plan.task_lmax[ti] = best_L;
        plan.task_rmax[ti] = w_rem - best_L;
    }
    plan.feasible = true;
    plan.needed_table = max_need_tbl;
    plan.est_ops = total_ops;
    return plan;
}

static int run_linear_mitm(
    const GF& F,
    int n,
    int r_H,
    int d_target,
    const Mat& H,
    const std::vector<MitmAnchorTask>& tasks,
    const MitmPlan& plan,
    int threads,
    uint64_t max_ops,
    uint64_t& out_ops,
    int& out_fail_wt
) {
    // Precompute column syndromes: col_syn[c][row] = H[row][c], and scaled keys for char 2.
    const int total_bits = r_H * F.bits;
    const int key_mode = (total_bits <= 64) ? 1 : ((total_bits <= 128) ? 2 : 3);
    const bool char2 = (F.p == 2);

    std::vector<std::vector<uint16_t>> col_syn(n, std::vector<uint16_t>(r_H, 0));
    std::vector<std::vector<Key256>> col_keys;
    for (int c = 0; c < n; ++c) {
        for (int r = 0; r < r_H; ++r) col_syn[c][r] = H[r][c];
    }
    if (char2) {
        col_keys.assign(n, std::vector<Key256>(F.Q));
        std::vector<uint16_t> tmp(r_H);
        for (int c = 0; c < n; ++c) {
            for (int a = 1; a < F.Q; ++a) {
                const uint16_t* ma = F.mul[a];
                for (int r = 0; r < r_H; ++r) tmp[r] = ma[col_syn[c][r]];
                col_keys[c][a] = pack_syndrome(tmp.data(), r_H, F.bits);
            }
        }
    }

    // Immediate weight-1 check on every column
    for (int c = 0; c < n; ++c) {
        bool all_zero = true;
        for (int r = 0; r < r_H; ++r) {
            if (col_syn[c][r] != 0) { all_zero = false; break; }
        }
        if (all_zero) {
            out_fail_wt = 1;
            return 1;
        }
    }
    if (d_target <= 2) {
        out_ops = static_cast<uint64_t>(n);
        return 0;
    }

    // Immediate weight-2 check across all pairs (fast O(n^2) / catches weight 2 before tables)
    // Wait: for n <= 256, checking 2-anchor pairs happens inside tasks anyway, AND for 1-anchor
    // tasks checking (r_o, j) with L>=0, R>=1 catches weight 2! Still, check (anchor1, anchor2)
    // explicitly for every 2-anchor task (that's probing v=0 against u=0).

    std::atomic<bool> stop_flag{false};
    std::atomic<int> fail_status{0};  // 1 = LOW_WEIGHT, 4 = OP_LIMIT
    std::atomic<int> fail_wt{d_target};
    std::atomic<uint64_t> global_ops{0};

    for (size_t ti = 0; ti < tasks.size() && !stop_flag.load(std::memory_order_relaxed); ++ti) {
        const auto& task = tasks[ti];
        const int L_max = plan.task_lmax[ti];
        const int R_max = plan.task_rmax[ti];
        const int P = static_cast<int>(task.pool.size());
        const uint64_t tbl_est = count_combos_weighted(P, L_max, static_cast<uint64_t>(F.Q - 1));

        // Build left-side hash set of { syn(u) : u supported on pool, 1 <= wt(u) <= L_max }.
        // If any nonzero u on pool has syn(u) == 0, that is a genuine low-weight codeword of wt <= L_max < d_target!
        HashSet64 hs64;
        HashSet128 hs128;
        HashSet256 hs256;
        if (L_max >= 1) {
            if (key_mode == 1) hs64.init(tbl_est);
            else if (key_mode == 2) hs128.init(tbl_est);
            else hs256.init(tbl_est);

            uint64_t local_ops = 0;
            if (char2) {
                auto build_dfs_c2 = [&](auto& self, int depth, int start, const Key256& cur) -> void {
                    if (stop_flag.load(std::memory_order_relaxed)) return;
                    for (int idx = start; idx < P; ++idx) {
                        int col = task.pool[idx];
                        const auto& ck = col_keys[col];
                        for (int a = 1; a < F.Q; ++a) {
                            Key256 nxt = cur ^ ck[a];
                            ++local_ops;
                            if ((local_ops & 4095ULL) == 0ULL) {
                                if (global_ops.fetch_add(4096ULL, std::memory_order_relaxed) + 4096ULL > max_ops) {
                                    fail_status.store(4, std::memory_order_relaxed);
                                    stop_flag.store(true, std::memory_order_relaxed);
                                    return;
                                }
                            }
                            if (nxt.is_zero()) {
                                fail_wt.store(depth + 1, std::memory_order_relaxed);
                                fail_status.store(1, std::memory_order_relaxed);
                                stop_flag.store(true, std::memory_order_relaxed);
                                return;
                            }
                            if (key_mode == 1) hs64.insert(nxt.w[0]);
                            else if (key_mode == 2) hs128.insert(nxt.w[0], nxt.w[1]);
                            else hs256.insert(nxt);
                            if (depth + 1 < L_max) {
                                self(self, depth + 1, idx + 1, nxt);
                                if (stop_flag.load(std::memory_order_relaxed)) return;
                            }
                        }
                    }
                };
                build_dfs_c2(build_dfs_c2, 0, 0, Key256{});
            } else {
                std::vector<uint16_t> cur(r_H, 0);
                auto build_dfs_odd = [&](auto& self, int depth, int start) -> void {
                    if (stop_flag.load(std::memory_order_relaxed)) return;
                    std::vector<uint16_t> saved = cur;
                    for (int idx = start; idx < P; ++idx) {
                        int col = task.pool[idx];
                        const auto& cs = col_syn[col];
                        for (int a = 1; a < F.Q; ++a) {
                            const uint16_t* ma = F.mul[a];
                            bool all_z = true;
                            for (int r = 0; r < r_H; ++r) {
                                uint16_t nv = F.add[saved[r]][ma[cs[r]]];
                                cur[r] = nv;
                                if (nv) all_z = false;
                            }
                            ++local_ops;
                            if ((local_ops & 4095ULL) == 0ULL) {
                                if (global_ops.fetch_add(4096ULL, std::memory_order_relaxed) + 4096ULL > max_ops) {
                                    fail_status.store(4, std::memory_order_relaxed);
                                    stop_flag.store(true, std::memory_order_relaxed);
                                    return;
                                }
                            }
                            if (all_z) {
                                fail_wt.store(depth + 1, std::memory_order_relaxed);
                                fail_status.store(1, std::memory_order_relaxed);
                                stop_flag.store(true, std::memory_order_relaxed);
                                return;
                            }
                            Key256 k = pack_syndrome(cur.data(), r_H, F.bits);
                            if (key_mode == 1) hs64.insert(k.w[0]);
                            else if (key_mode == 2) hs128.insert(k.w[0], k.w[1]);
                            else hs256.insert(k);
                            if (depth + 1 < L_max) {
                                self(self, depth + 1, idx + 1);
                                if (stop_flag.load(std::memory_order_relaxed)) return;
                            }
                        }
                    }
                    cur = saved;
                };
                build_dfs_odd(build_dfs_odd, 0, 0);
            }
            global_ops.fetch_add(local_ops & 4095ULL, std::memory_order_relaxed);
            if (stop_flag.load(std::memory_order_relaxed)) break;
        }

        // Prepare anchor syndromes for this task:
        // If anchor2 < 0: 1 anchor syndrome = col_syn[anchor1] (alpha fixed to 1).
        // If anchor2 >= 0: Q-1 anchor syndromes = col_syn[anchor1] + alpha * col_syn[anchor2].
        const int n_anch = (task.anchor2 >= 0) ? 2 : 1;
        std::vector<std::vector<uint16_t>> anchor_syns;
        std::vector<Key256> anchor_keys;
        if (task.anchor2 < 0) {
            anchor_syns.push_back(col_syn[task.anchor1]);
            anchor_keys.push_back(pack_syndrome(col_syn[task.anchor1].data(), r_H, F.bits));
        } else {
            for (int alpha = 1; alpha < F.Q; ++alpha) {
                std::vector<uint16_t> s(r_H);
                const uint16_t* ma = F.mul[alpha];
                bool all_z = true;
                for (int r = 0; r < r_H; ++r) {
                    s[r] = F.add[col_syn[task.anchor1][r]][ma[col_syn[task.anchor2][r]]];
                    if (s[r]) all_z = false;
                }
                if (all_z) {
                    fail_wt.store(2, std::memory_order_relaxed);
                    fail_status.store(1, std::memory_order_relaxed);
                    stop_flag.store(true, std::memory_order_relaxed);
                    break;
                }
                anchor_keys.push_back(pack_syndrome(s.data(), r_H, F.bits));
                anchor_syns.push_back(std::move(s));
            }
        }
        if (stop_flag.load(std::memory_order_relaxed)) break;

        auto probe_hit = [&](const uint16_t* neg_target_syn, const Key256& neg_key) -> bool {
            if (neg_key.is_zero()) return true;  // matches u == 0!
            if (L_max == 0) return false;
            if (key_mode == 1) return hs64.contains(neg_key.w[0]);
            if (key_mode == 2) return hs128.contains(neg_key.w[0], neg_key.w[1]);
            (void)neg_target_syn;
            return hs256.contains(neg_key);
        };

        // First probe v == 0 for every anchor (checks anchor + u == 0 with wt(u) <= L_max)
        for (size_t ai = 0; ai < anchor_syns.size() && !stop_flag.load(std::memory_order_relaxed); ++ai) {
            Key256 nk;
            if (char2) {
                nk = anchor_keys[ai];
            } else {
                std::vector<uint16_t> neg_s(r_H);
                for (int r = 0; r < r_H; ++r) neg_s[r] = F.neg[anchor_syns[ai][r]];
                nk = pack_syndrome(neg_s.data(), r_H, F.bits);
            }
            if (probe_hit(nullptr, nk)) {
                fail_wt.store(n_anch + L_max, std::memory_order_relaxed);
                fail_status.store(1, std::memory_order_relaxed);
                stop_flag.store(true, std::memory_order_relaxed);
                break;
            }
        }
        if (stop_flag.load(std::memory_order_relaxed) || R_max == 0 || P == 0) continue;

        // Parallelize right-side probing across (anchor_idx, first_pool_idx) work items
        const size_t n_anchors = anchor_syns.size();
        const size_t total_jobs = n_anchors * static_cast<size_t>(P);
        std::atomic<size_t> next_job{0};
        const int n_workers = std::max(1, std::min(threads, static_cast<int>(total_jobs)));

        auto worker = [&]() {
            uint64_t l_ops = 0;
            std::vector<uint16_t> cur(r_H);
            std::vector<uint16_t> neg_buf(r_H);
            while (!stop_flag.load(std::memory_order_relaxed)) {
                size_t jid = next_job.fetch_add(1, std::memory_order_relaxed);
                if (jid >= total_jobs) break;
                size_t ai = jid / static_cast<size_t>(P);
                int idx0 = static_cast<int>(jid % static_cast<size_t>(P));
                int col0 = task.pool[idx0];

                if (char2) {
                    const Key256& akey = anchor_keys[ai];
                    const auto& ck0 = col_keys[col0];
                    auto probe_dfs_c2 = [&](auto& self, int depth, int start, const Key256& cur_k) -> void {
                        if (stop_flag.load(std::memory_order_relaxed)) return;
                        for (int idx = start; idx < P; ++idx) {
                            int col = task.pool[idx];
                            const auto& ck = col_keys[col];
                            for (int a = 1; a < F.Q; ++a) {
                                Key256 nxt = cur_k ^ ck[a];
                                ++l_ops;
                                if ((l_ops & 4095ULL) == 0ULL) {
                                    if (global_ops.fetch_add(4096ULL, std::memory_order_relaxed) + 4096ULL > max_ops) {
                                        fail_status.store(4, std::memory_order_relaxed);
                                        stop_flag.store(true, std::memory_order_relaxed);
                                        return;
                                    }
                                }
                                if (probe_hit(nullptr, nxt)) {
                                    fail_wt.store(n_anch + depth + 1 + L_max, std::memory_order_relaxed);
                                    fail_status.store(1, std::memory_order_relaxed);
                                    stop_flag.store(true, std::memory_order_relaxed);
                                    return;
                                }
                                if (depth + 1 < R_max) {
                                    self(self, depth + 1, idx + 1, nxt);
                                    if (stop_flag.load(std::memory_order_relaxed)) return;
                                }
                            }
                        }
                    };
                    for (int a0 = 1; a0 < F.Q && !stop_flag.load(std::memory_order_relaxed); ++a0) {
                        Key256 nxt = akey ^ ck0[a0];
                        ++l_ops;
                        if (probe_hit(nullptr, nxt)) {
                            fail_wt.store(n_anch + 1 + L_max, std::memory_order_relaxed);
                            fail_status.store(1, std::memory_order_relaxed);
                            stop_flag.store(true, std::memory_order_relaxed);
                            break;
                        }
                        if (R_max > 1) probe_dfs_c2(probe_dfs_c2, 1, idx0 + 1, nxt);
                    }
                } else {
                    const auto& asyn = anchor_syns[ai];
                    const auto& cs0 = col_syn[col0];
                    auto probe_dfs_odd = [&](auto& self, int depth, int start) -> void {
                        if (stop_flag.load(std::memory_order_relaxed)) return;
                        std::vector<uint16_t> saved = cur;
                        for (int idx = start; idx < P; ++idx) {
                            int col = task.pool[idx];
                            const auto& cs = col_syn[col];
                            for (int a = 1; a < F.Q; ++a) {
                                const uint16_t* ma = F.mul[a];
                                for (int r = 0; r < r_H; ++r) {
                                    uint16_t nv = F.add[saved[r]][ma[cs[r]]];
                                    cur[r] = nv;
                                    neg_buf[r] = F.neg[nv];
                                }
                                ++l_ops;
                                if ((l_ops & 4095ULL) == 0ULL) {
                                    if (global_ops.fetch_add(4096ULL, std::memory_order_relaxed) + 4096ULL > max_ops) {
                                        fail_status.store(4, std::memory_order_relaxed);
                                        stop_flag.store(true, std::memory_order_relaxed);
                                        return;
                                    }
                                }
                                Key256 nk = pack_syndrome(neg_buf.data(), r_H, F.bits);
                                if (probe_hit(nullptr, nk)) {
                                    fail_wt.store(n_anch + depth + 1 + L_max, std::memory_order_relaxed);
                                    fail_status.store(1, std::memory_order_relaxed);
                                    stop_flag.store(true, std::memory_order_relaxed);
                                    return;
                                }
                                if (depth + 1 < R_max) {
                                    self(self, depth + 1, idx + 1);
                                    if (stop_flag.load(std::memory_order_relaxed)) return;
                                }
                            }
                        }
                        cur = saved;
                    };
                    for (int a0 = 1; a0 < F.Q && !stop_flag.load(std::memory_order_relaxed); ++a0) {
                        const uint16_t* ma0 = F.mul[a0];
                        for (int r = 0; r < r_H; ++r) {
                            cur[r] = F.add[asyn[r]][ma0[cs0[r]]];
                            neg_buf[r] = F.neg[cur[r]];
                        }
                        ++l_ops;
                        Key256 nk = pack_syndrome(neg_buf.data(), r_H, F.bits);
                        if (probe_hit(nullptr, nk)) {
                            fail_wt.store(n_anch + 1 + L_max, std::memory_order_relaxed);
                            fail_status.store(1, std::memory_order_relaxed);
                            stop_flag.store(true, std::memory_order_relaxed);
                            break;
                        }
                        if (R_max > 1) probe_dfs_odd(probe_dfs_odd, 1, idx0 + 1);
                    }
                }
            }
            global_ops.fetch_add(l_ops & 4095ULL, std::memory_order_relaxed);
        };

        if (n_workers == 1) {
            worker();
        } else {
            std::vector<std::thread> pool_th;
            pool_th.reserve(n_workers);
            for (int w = 0; w < n_workers; ++w) pool_th.emplace_back(worker);
            for (auto& th : pool_th) th.join();
        }
    }

    out_ops = global_ops.load(std::memory_order_relaxed);
    int st = fail_status.load(std::memory_order_relaxed);
    if (st == 1) {
        out_fail_wt = fail_wt.load(std::memory_order_relaxed);
        return 1;
    }
    if (st == 4) return 4;
    return 0;
}

// ---------------------------------------------------------------------------
// Mode LINEAR (Hermitian F_{q^2}, CSS F_q, Construction-X components)
// ---------------------------------------------------------------------------

static int run_linear_query(
    int p, int deg, int n, int r_H, int r_S, int k_val, int d_target, int pure_to, int n_auts,
    int threads, uint64_t max_ops, uint64_t max_table
) {
    auto t0 = std::chrono::steady_clock::now();
    if (n < 1 || n > kMaxN || r_H < 0 || r_H > n || r_S < 0 || r_S > n || k_val < 0 || k_val > n || n_auts < 0 || n_auts > 64) {
        printf("FAIL INVALID linear_bounds\n");
        return 2;
    }
    if (d_target < 1 || d_target > n + 1 || pure_to < 1 || pure_to > d_target) {
        printf("FAIL INVALID linear_distance_bounds\n");
        return 2;
    }
    if (k_val == 0 && pure_to != d_target) {
        printf("FAIL INVALID k0_requires_pure\n");
        return 2;
    }

    std::vector<int> mod_poly(deg + 1);
    for (int i = 0; i <= deg; ++i) {
        if (!(std::cin >> mod_poly[i])) {
            printf("FAIL INVALID eof_mod_poly\n");
            return 2;
        }
    }
    GF F;
    if (!F.init(p, deg, mod_poly)) {
        printf("FAIL INVALID field_or_reducible_poly\n");
        return 2;
    }

    Mat H(r_H, std::vector<uint16_t>(n, 0));
    for (int r = 0; r < r_H; ++r) {
        for (int c = 0; c < n; ++c) {
            int v;
            if (!(std::cin >> v) || v < 0 || v >= F.Q) {
                printf("FAIL INVALID bad_H_entry\n");
                return 2;
            }
            H[r][c] = static_cast<uint16_t>(v);
        }
    }
    Mat S(r_S, std::vector<uint16_t>(n, 0));
    for (int r = 0; r < r_S; ++r) {
        for (int c = 0; c < n; ++c) {
            int v;
            if (!(std::cin >> v) || v < 0 || v >= F.Q) {
                printf("FAIL INVALID bad_S_entry\n");
                return 2;
            }
            S[r][c] = static_cast<uint16_t>(v);
        }
    }

    // Read & verify monomial automorphisms
    std::vector<std::vector<int>> aut_perms;
    std::vector<std::vector<uint16_t>> aut_scales;
    for (int a = 0; a < n_auts; ++a) {
        std::vector<int> perm(n);
        std::vector<uint16_t> scale(n);
        std::vector<uint8_t> seen(n, 0);
        for (int j = 0; j < n; ++j) {
            if (!(std::cin >> perm[j]) || perm[j] < 0 || perm[j] >= n || seen[perm[j]]) {
                printf("FAIL INVALID bad_aut_perm\n");
                return 2;
            }
            seen[perm[j]] = 1;
        }
        for (int j = 0; j < n; ++j) {
            int sc;
            if (!(std::cin >> sc) || sc <= 0 || sc >= F.Q) {
                printf("FAIL INVALID bad_aut_scale\n");
                return 2;
            }
            scale[j] = static_cast<uint16_t>(sc);
        }
        aut_perms.push_back(std::move(perm));
        aut_scales.push_back(std::move(scale));
    }

    // Check exact ranks of H and S
    std::vector<int> id_order(n);
    for (int c = 0; c < n; ++c) id_order[c] = c;

    Mat H_rref = H;
    std::vector<int> H_pivs;
    int rk_H = rref_ordered(F, H_rref, r_H, n, id_order, H_pivs);
    if (rk_H != r_H) {
        printf("FAIL INVALID rank_H=%d expected=%d\n", rk_H, r_H);
        return 2;
    }

    Mat S_rref = S;
    std::vector<int> S_pivs;
    int rk_S = rref_ordered(F, S_rref, r_S, n, id_order, S_pivs);
    if (rk_S != r_S) {
        printf("FAIL INVALID rank_S=%d expected=%d\n", rk_S, r_S);
        return 2;
    }

    // Verify S subset ker(H) (i.e. H * S^T == 0)
    for (int a = 0; a < r_H; ++a) {
        for (int b = 0; b < r_S; ++b) {
            uint16_t acc = 0;
            for (int c = 0; c < n; ++c) {
                if (H[a][c] && S[b][c]) acc = F.add[acc][F.mul[H[a][c]][S[b][c]]];
            }
            if (acc != 0) {
                printf("FAIL INVALID S_not_in_ker_H rowH=%d rowS=%d\n", a, b);
                return 2;
            }
        }
    }

    // Verify every monomial automorphism g preserves ker(H):
    // (g.v)[perm[j]] = scale[j]*v[j] => h'[j] = h[perm[j]] * scale[j] must lie in rowspace(H).
    std::vector<uint16_t> pulled(n);
    for (int ai = 0; ai < n_auts; ++ai) {
        const auto& perm = aut_perms[ai];
        const auto& sc = aut_scales[ai];
        for (int r = 0; r < r_H; ++r) {
            for (int j = 0; j < n; ++j) {
                pulled[j] = F.mul[H[r][perm[j]]][sc[j]];
            }
            if (!in_rowspace_rref(F, H_rref, H_pivs, n, pulled.data())) {
                printf("FAIL INVALID aut_%d_not_preserving_ker_H\n", ai);
                return 2;
            }
        }
        if (k_val >= 1 && r_S > 0) {
            std::vector<uint16_t> pushed(n);
            for (int r = 0; r < r_S; ++r) {
                for (int j = 0; j < n; ++j) {
                    pushed[perm[j]] = F.mul[S[r][j]][sc[j]];
                }
                if (!in_rowspace_rref(F, S_rref, S_pivs, n, pushed.data())) {
                    printf("FAIL INVALID aut_%d_not_preserving_S\n", ai);
                    return 2;
                }
            }
        }
    }

    if (d_target <= 1) {
        printf("PASS LINEAR algo=trivial d=%d pure_to=%d min_stab_wt=%d ops=0\n", d_target, pure_to, d_target);
        return 0;
    }

    Mat G_dual = compute_nullspace(F, H, r_H, n);
    int k_dual = static_cast<int>(G_dual.size());
    if (k_dual != n - r_H) {
        printf("FAIL INVALID nullspace_dim=%d expected=%d\n", k_dual, n - r_H);
        return 2;
    }
    if (k_dual == 0) {
        // Only the zero vector lies in ker(H)
        printf("PASS LINEAR algo=trivial_zero d=%d pure_to=%d min_stab_wt=%d ops=0\n", d_target, pure_to, d_target);
        return 0;
    }

    const bool check_S = (k_val >= 1 && r_S > 0 && pure_to < d_target);
    // Note: even when pure_to == d_target and k_val >= 1, certifying ker(H) has NO nonzero vector
    // of weight < d_target proves BOTH d >= d_target AND pure_to >= d_target!
    // Conversely, when pure_to < d_target (degenerate), we MUST check membership in S and track min_stab_wt!
    const bool pure_only_cert = (k_val == 0 || r_S == 0 || pure_to == d_target);

    // -----------------------------------------------------------------------
    // Mode A: Projective Enumeration of ker(H) when small
    // -----------------------------------------------------------------------
    uint64_t proj_cnt = safe_proj_count(F.Q, k_dual);
    if (proj_cnt <= kGrayLimit && proj_cnt <= max_ops) {
        uint64_t ops = 0;
        bool failed = false;
        int fail_wt = 0;
        int min_stab_wt = d_target;
        std::vector<uint16_t> buf(n, 0);

        auto dfs_proj = [&](auto& self, int idx, bool has_nz) -> void {
            if (failed) return;
            if (idx < 0) {
                if (!has_nz) return;
                ++ops;
                int wt = 0;
                for (int c = 0; c < n; ++c) wt += (buf[c] != 0);
                if (wt < d_target) {
                    if (pure_only_cert) {
                        failed = true;
                        fail_wt = wt;
                        return;
                    }
                    if (!in_rowspace_rref(F, S_rref, S_pivs, n, buf.data())) {
                        failed = true;
                        fail_wt = wt;
                        return;
                    }
                    if (wt < min_stab_wt) min_stab_wt = wt;
                }
                return;
            }
            // Projective canonicalization: highest nonzero coordinate is 1
            self(self, idx - 1, has_nz);
            if (failed) return;
            const auto& row = G_dual[idx];
            int max_a = has_nz ? (F.Q - 1) : 1;
            std::vector<uint16_t> saved = buf;
            for (int a = 1; a <= max_a && !failed; ++a) {
                const uint16_t* ma = F.mul[a];
                for (int c = 0; c < n; ++c) buf[c] = F.add[saved[c]][ma[row[c]]];
                self(self, idx - 1, true);
            }
            buf = saved;
        };
        dfs_proj(dfs_proj, k_dual - 1, false);
        if (failed) {
            printf("FAIL LOW_WEIGHT wt=%d algo=enum\n", fail_wt);
            return 1;
        }
        if (min_stab_wt < pure_to) {
            printf("FAIL PURITY stab_wt=%d required=%d algo=enum\n", min_stab_wt, pure_to);
            return 1;
        }
        double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        printf("PASS LINEAR algo=enum d=%d pure_to=%d min_stab_wt=%d ops=%llu sec=%.4f\n",
               d_target, pure_to, min_stab_wt, static_cast<unsigned long long>(ops), sec);
        return 0;
    }

    // -----------------------------------------------------------------------
    // Plan Mode B (Brouwer-Zimmermann), Mode C (MITM if pure_only), Mode D (Subsets)
    // -----------------------------------------------------------------------
    struct BZMat {
        Mat G;
        int r_j = 0;
        std::vector<std::array<uint64_t, 4>> q2_rows;
        std::vector<std::array<uint64_t, 4>> q4_lo;
        std::vector<std::array<uint64_t, 4>> q4_hi;
    };
    const int n_words = (n + 63) >> 6;
    std::vector<BZMat> all_bz;
    std::vector<uint8_t> used_col(n, 0);
    int used_cnt = 0;
    while (used_cnt < n) {
        std::vector<int> col_order;
        col_order.reserve(n);
        for (int c = 0; c < n; ++c) if (!used_col[c]) col_order.push_back(c);
        for (int c = 0; c < n; ++c) if (used_col[c]) col_order.push_back(c);
        Mat Mj = G_dual;
        std::vector<int> pivs;
        rref_ordered(F, Mj, k_dual, n, col_order, pivs);
        int r_j = 0;
        for (int pc : pivs) {
            if (!used_col[pc]) ++r_j;
            else break;
        }
        if (r_j == 0) break;
        for (int i = 0; i < r_j; ++i) {
            used_col[pivs[i]] = 1;
            ++used_cnt;
        }
        BZMat bm;
        bm.r_j = r_j;
        if (F.Q == 2) {
            bm.q2_rows.assign(k_dual, {0, 0, 0, 0});
            for (int i = 0; i < k_dual; ++i) {
                for (int c = 0; c < n; ++c) {
                    if (Mj[i][c]) bm.q2_rows[i][c >> 6] |= (1ULL << (c & 63));
                }
            }
        } else if (F.Q == 4) {
            bm.q4_lo.assign(k_dual, {0, 0, 0, 0});
            bm.q4_hi.assign(k_dual, {0, 0, 0, 0});
            for (int i = 0; i < k_dual; ++i) {
                for (int c = 0; c < n; ++c) {
                    uint16_t v = Mj[i][c];
                    if (v & 1U) bm.q4_lo[i][c >> 6] |= (1ULL << (c & 63));
                    if (v & 2U) bm.q4_hi[i][c >> 6] |= (1ULL << (c & 63));
                }
            }
        }
        bm.G = std::move(Mj);
        all_bz.push_back(std::move(bm));
    }

    auto plan_bz = [&](const std::vector<BZMat>& mats, int& out_w, int& out_j, uint64_t& out_ops) -> bool {
        out_ops = 0;
        if (mats.empty()) return false;
        int L = static_cast<int>(mats.size());
        for (int w = 1; w <= k_dual; ++w) {
            uint64_t ckw = safe_comb(k_dual, w);
            uint64_t q1w = safe_pow_u64(static_cast<uint64_t>(F.Q - 1), w - 1);
            uint64_t step_ops = sat_mul(ckw, q1w);
            for (int j = 0; j < L; ++j) {
                out_ops = sat_add(out_ops, step_ops);
                if (out_ops > max_ops) return false;
                int lb = 0;
                for (int m = 0; m < L; ++m) {
                    int w_m = (m <= j) ? w : (w - 1);
                    int contrib = w_m + 1 - (k_dual - mats[m].r_j);
                    if (contrib > 0) lb += contrib;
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

    int w_stop = 0, j_stop = 0;
    uint64_t bz_ops_est = kInfOps;
    bool bz_ok = plan_bz(all_bz, w_stop, j_stop, bz_ops_est);
    std::vector<BZMat> active_bz;
    if (bz_ok) {
        for (size_t m = 0; m < all_bz.size(); ++m) {
            int w_m = (static_cast<int>(m) <= j_stop) ? w_stop : (w_stop - 1);
            if (w_m + 1 - (k_dual - all_bz[m].r_j) > 0) active_bz.push_back(all_bz[m]);
        }
        bz_ok = plan_bz(active_bz, w_stop, j_stop, bz_ops_est);
    }

    // Plan MITM (only when pure_only_cert)
    PermGroup G_perm;
    std::vector<MitmAnchorTask> mitm_tasks;
    MitmPlan mitm_plan;
    if (pure_only_cert) {
        G_perm.build(n, aut_perms);
        mitm_tasks = build_mitm_tasks(n, G_perm, d_target);
        mitm_plan = plan_linear_mitm(F, r_H, d_target, mitm_tasks, max_ops, max_table);
    }

    // Plan Subsets C(n, d_target - 1)
    uint64_t comb_est = safe_comb(n, d_target - 1);
    if (!pure_only_cert && pure_to > 1) {
        comb_est = sat_add(comb_est, safe_comb(n, pure_to - 1));
    }
    bool comb_ok = (comb_est <= max_ops && comb_est <= 2000000ULL);

    // Choose cheapest feasible algorithm
    enum class Algo { NONE, MITM, BZ, SUBSETS };
    Algo chosen = Algo::NONE;
    uint64_t best_cost = kInfOps;
    if (mitm_plan.feasible && mitm_plan.est_ops < best_cost) {
        chosen = Algo::MITM;
        best_cost = mitm_plan.est_ops;
    }
    if (bz_ok && bz_ops_est < best_cost) {
        chosen = Algo::BZ;
        best_cost = bz_ops_est;
    }
    if (comb_ok && (comb_est * static_cast<uint64_t>(r_H + 1)) < best_cost) {
        chosen = Algo::SUBSETS;
        best_cost = comb_est * static_cast<uint64_t>(r_H + 1);
    }

    if (chosen == Algo::MITM) {
        uint64_t ops = 0;
        int fwt = d_target;
        int rc = run_linear_mitm(F, n, r_H, d_target, H, mitm_tasks, mitm_plan, threads, max_ops, ops, fwt);
        if (rc == 1) {
            printf("FAIL LOW_WEIGHT wt=%d algo=mitm\n", fwt);
            return 1;
        }
        if (rc == 4) {
            printf("FAIL OP_LIMIT ops=%llu limit=%llu algo=mitm\n",
                   static_cast<unsigned long long>(ops), static_cast<unsigned long long>(max_ops));
            return 4;
        }
        double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        printf("PASS LINEAR algo=mitm d=%d pure_to=%d min_stab_wt=%d ops=%llu aut_order=%zu sec=%.4f\n",
               d_target, pure_to, d_target, static_cast<unsigned long long>(ops), G_perm.elems.size(), sec);
        return 0;
    }

    if (chosen == Algo::BZ) {
        std::atomic<bool> stop_flag{false};
        std::atomic<int> fail_wt{d_target};
        std::atomic<int> min_stab{d_target};
        std::atomic<uint64_t> global_ops{0};
        const int L = static_cast<int>(active_bz.size());

        std::vector<std::array<uint64_t, 4>> s_q2;
        if (F.Q == 2 && check_S) {
            s_q2.assign(r_S, {0, 0, 0, 0});
            for (int i = 0; i < r_S; ++i) {
                for (int c = 0; c < n; ++c) {
                    if (S_rref[i][c]) s_q2[i][c >> 6] |= (1ULL << (c & 63));
                }
            }
        }
        auto in_S_q2 = [&](std::array<uint64_t, 4> v) -> bool {
            for (int i = 0; i < r_S; ++i) {
                int pc = S_pivs[i];
                if ((v[pc >> 6] >> (pc & 63)) & 1ULL) {
                    for (int w = 0; w < n_words; ++w) v[w] ^= s_q2[i][w];
                }
            }
            uint64_t acc = 0;
            for (int w = 0; w < n_words; ++w) acc |= v[w];
            return acc == 0ULL;
        };

        auto update_min_stab = [&](int wt) {
            int cur = min_stab.load(std::memory_order_relaxed);
            while (wt < cur && !min_stab.compare_exchange_weak(cur, wt, std::memory_order_relaxed)) {}
        };

        for (int w = 1; w <= w_stop && !stop_flag.load(std::memory_order_relaxed); ++w) {
            int j_lim = (w == w_stop) ? (j_stop + 1) : L;
            for (int j = 0; j < j_lim && !stop_flag.load(std::memory_order_relaxed); ++j) {
                const BZMat& bm = active_bz[j];
                const int end0 = k_dual - w;
                std::atomic<int> next_i0{0};
                int n_workers = std::max(1, std::min(threads, end0 + 1));
                if (w == 1) n_workers = 1;

                auto bz_worker = [&]() {
                    uint64_t l_ops = 0;
                    if (F.Q == 2) {
                        auto dfs_q2 = [&](auto& self, int depth, int start, std::array<uint64_t, 4> cur) -> void {
                            if (stop_flag.load(std::memory_order_relaxed)) return;
                            int end = k_dual - (w - depth);
                            if (depth + 1 == w) {
                                for (int i = start; i <= end; ++i) {
                                    std::array<uint64_t, 4> v{};
                                    int wt = 0;
                                    for (int wd = 0; wd < n_words; ++wd) {
                                        v[wd] = cur[wd] ^ bm.q2_rows[i][wd];
                                        wt += __builtin_popcountll(v[wd]);
                                    }
                                    ++l_ops;
                                    if (wt < d_target) {
                                        if (pure_only_cert || !in_S_q2(v)) {
                                            fail_wt.store(wt, std::memory_order_relaxed);
                                            stop_flag.store(true, std::memory_order_relaxed);
                                            return;
                                        }
                                        update_min_stab(wt);
                                    }
                                }
                            } else {
                                for (int i = start; i <= end; ++i) {
                                    std::array<uint64_t, 4> nxt{};
                                    for (int wd = 0; wd < n_words; ++wd) nxt[wd] = cur[wd] ^ bm.q2_rows[i][wd];
                                    self(self, depth + 1, i + 1, nxt);
                                    if (stop_flag.load(std::memory_order_relaxed)) return;
                                }
                            }
                        };
                        while (!stop_flag.load(std::memory_order_relaxed)) {
                            int i0 = next_i0.fetch_add(1, std::memory_order_relaxed);
                            if (i0 > end0) break;
                            if (w == 1) {
                                int wt = 0;
                                for (int wd = 0; wd < n_words; ++wd) wt += __builtin_popcountll(bm.q2_rows[i0][wd]);
                                ++l_ops;
                                if (wt < d_target) {
                                    if (pure_only_cert || !in_S_q2(bm.q2_rows[i0])) {
                                        fail_wt.store(wt, std::memory_order_relaxed);
                                        stop_flag.store(true, std::memory_order_relaxed);
                                        break;
                                    }
                                    update_min_stab(wt);
                                }
                            } else {
                                dfs_q2(dfs_q2, 1, i0 + 1, bm.q2_rows[i0]);
                            }
                        }
                    } else if (F.Q == 4 && pure_only_cert) {
                        auto dfs_q4 = [&](auto& self, int depth, int start,
                                          std::array<uint64_t, 4> clo, std::array<uint64_t, 4> chi) -> void {
                            if (stop_flag.load(std::memory_order_relaxed)) return;
                            int end = k_dual - (w - depth);
                            if (depth + 1 == w) {
                                for (int i = start; i <= end; ++i) {
                                    const auto& rlo = bm.q4_lo[i];
                                    const auto& rhi = bm.q4_hi[i];
                                    int wt1 = 0, wt2 = 0, wt3 = 0;
                                    for (int wd = 0; wd < n_words; ++wd) {
                                        wt1 += __builtin_popcountll((clo[wd] ^ rlo[wd]) | (chi[wd] ^ rhi[wd]));
                                        wt2 += __builtin_popcountll((clo[wd] ^ rhi[wd]) | (chi[wd] ^ rlo[wd] ^ rhi[wd]));
                                        wt3 += __builtin_popcountll((clo[wd] ^ rlo[wd] ^ rhi[wd]) | (chi[wd] ^ rlo[wd]));
                                    }
                                    l_ops += 3;
                                    int mn = std::min(wt1, std::min(wt2, wt3));
                                    if (mn < d_target) {
                                        fail_wt.store(mn, std::memory_order_relaxed);
                                        stop_flag.store(true, std::memory_order_relaxed);
                                        return;
                                    }
                                }
                            } else {
                                for (int i = start; i <= end; ++i) {
                                    const auto& rlo = bm.q4_lo[i];
                                    const auto& rhi = bm.q4_hi[i];
                                    std::array<uint64_t, 4> nlo{}, nhi{};
                                    for (int wd = 0; wd < n_words; ++wd) { nlo[wd] = clo[wd] ^ rlo[wd]; nhi[wd] = chi[wd] ^ rhi[wd]; }
                                    self(self, depth + 1, i + 1, nlo, nhi);
                                    if (stop_flag.load(std::memory_order_relaxed)) return;
                                    for (int wd = 0; wd < n_words; ++wd) { nlo[wd] = clo[wd] ^ rhi[wd]; nhi[wd] = chi[wd] ^ rlo[wd] ^ rhi[wd]; }
                                    self(self, depth + 1, i + 1, nlo, nhi);
                                    if (stop_flag.load(std::memory_order_relaxed)) return;
                                    for (int wd = 0; wd < n_words; ++wd) { nlo[wd] = clo[wd] ^ rlo[wd] ^ rhi[wd]; nhi[wd] = chi[wd] ^ rlo[wd]; }
                                    self(self, depth + 1, i + 1, nlo, nhi);
                                    if (stop_flag.load(std::memory_order_relaxed)) return;
                                }
                            }
                        };
                        while (!stop_flag.load(std::memory_order_relaxed)) {
                            int i0 = next_i0.fetch_add(1, std::memory_order_relaxed);
                            if (i0 > end0) break;
                            if (w == 1) {
                                int wt = 0;
                                for (int wd = 0; wd < n_words; ++wd) wt += __builtin_popcountll(bm.q4_lo[i0][wd] | bm.q4_hi[i0][wd]);
                                ++l_ops;
                                if (wt < d_target) {
                                    fail_wt.store(wt, std::memory_order_relaxed);
                                    stop_flag.store(true, std::memory_order_relaxed);
                                    break;
                                }
                            } else {
                                dfs_q4(dfs_q4, 1, i0 + 1, bm.q4_lo[i0], bm.q4_hi[i0]);
                            }
                        }
                    } else {
                        uint16_t cur[kMaxN]{};
                        auto dfs_fq = [&](auto& self, int depth, int start) -> void {
                            if (stop_flag.load(std::memory_order_relaxed)) return;
                            int end = k_dual - (w - depth);
                            uint16_t saved[kMaxN];
                            std::memcpy(saved, cur, sizeof(uint16_t) * static_cast<size_t>(n));
                            for (int i = start; i <= end && !stop_flag.load(std::memory_order_relaxed); ++i) {
                                const auto& grow = bm.G[i];
                                for (int val = 1; val < F.Q && !stop_flag.load(std::memory_order_relaxed); ++val) {
                                    const uint16_t* mv = F.mul[val];
                                    for (int c = 0; c < n; ++c) cur[c] = F.add[saved[c]][mv[grow[c]]];
                                    if (depth + 1 == w) {
                                        ++l_ops;
                                        int wt = 0;
                                        for (int c = 0; c < n; ++c) wt += (cur[c] != 0);
                                        if (wt < d_target) {
                                            if (pure_only_cert || !in_rowspace_rref(F, S_rref, S_pivs, n, cur)) {
                                                fail_wt.store(wt, std::memory_order_relaxed);
                                                stop_flag.store(true, std::memory_order_relaxed);
                                                return;
                                            }
                                            update_min_stab(wt);
                                        }
                                    } else {
                                        self(self, depth + 1, i + 1);
                                    }
                                }
                            }
                            std::memcpy(cur, saved, sizeof(uint16_t) * static_cast<size_t>(n));
                        };
                        while (!stop_flag.load(std::memory_order_relaxed)) {
                            int i0 = next_i0.fetch_add(1, std::memory_order_relaxed);
                            if (i0 > end0) break;
                            std::memcpy(cur, bm.G[i0].data(), sizeof(uint16_t) * static_cast<size_t>(n));
                            if (w == 1) {
                                ++l_ops;
                                int wt = 0;
                                for (int c = 0; c < n; ++c) wt += (cur[c] != 0);
                                if (wt < d_target) {
                                    if (pure_only_cert || !in_rowspace_rref(F, S_rref, S_pivs, n, cur)) {
                                        fail_wt.store(wt, std::memory_order_relaxed);
                                        stop_flag.store(true, std::memory_order_relaxed);
                                        break;
                                    }
                                    update_min_stab(wt);
                                }
                            } else {
                                dfs_fq(dfs_fq, 1, i0 + 1);
                            }
                        }
                    }
                    global_ops.fetch_add(l_ops, std::memory_order_relaxed);
                };

                if (n_workers == 1) {
                    bz_worker();
                } else {
                    std::vector<std::thread> ths;
                    ths.reserve(n_workers);
                    for (int tw = 0; tw < n_workers; ++tw) ths.emplace_back(bz_worker);
                    for (auto& th : ths) th.join();
                }
            }
        }

        if (stop_flag.load(std::memory_order_relaxed)) {
            printf("FAIL LOW_WEIGHT wt=%d algo=bz\n", fail_wt.load(std::memory_order_relaxed));
            return 1;
        }
        int ms = min_stab.load(std::memory_order_relaxed);
        if (ms < pure_to) {
            printf("FAIL PURITY stab_wt=%d required=%d algo=bz\n", ms, pure_to);
            return 1;
        }
        double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        printf("PASS LINEAR algo=bz d=%d pure_to=%d min_stab_wt=%d ops=%llu sec=%.4f\n",
               d_target, pure_to, ms, static_cast<unsigned long long>(global_ops.load()), sec);
        return 0;
    }

    if (chosen == Algo::SUBSETS) {
        Mat K_S;
        int r_KS = 0;
        if (check_S) {
            K_S = compute_nullspace(F, S, r_S, n);
            r_KS = static_cast<int>(K_S.size());
        }
        std::vector<std::vector<uint16_t>> h_cols(n, std::vector<uint16_t>(r_H));
        std::vector<std::vector<uint16_t>> k_cols(n, std::vector<uint16_t>(r_KS));
        for (int c = 0; c < n; ++c) {
            for (int r = 0; r < r_H; ++r) h_cols[c][r] = H[r][c];
            for (int r = 0; r < r_KS; ++r) k_cols[c][r] = K_S[r][c];
        }

        auto push_col = [&](
            const uint16_t* col,
            int dim,
            std::vector<std::vector<uint16_t>>& bas,
            std::vector<int>& piv,
            int& rk,
            bool save_basis
        ) {
            uint16_t v[kMaxN];
            std::memcpy(v, col, sizeof(uint16_t) * static_cast<size_t>(dim));
            for (int i = 0; i < rk; ++i) {
                uint16_t fac = v[piv[i]];
                if (!fac) continue;
                const uint16_t* mf = F.mul[fac];
                const uint16_t* bi = bas[i].data();
                for (int r = 0; r < dim; ++r) {
                    if (bi[r]) v[r] = F.sub[v[r]][mf[bi[r]]];
                }
            }
            int pr = -1;
            for (int r = 0; r < dim; ++r) {
                if (v[r]) { pr = r; break; }
            }
            if (pr >= 0) {
                if (save_basis) {
                    uint16_t ip = F.inv[v[pr]];
                    if (ip != 1) {
                        const uint16_t* mp = F.mul[ip];
                        for (int r = 0; r < dim; ++r) v[r] = mp[v[r]];
                    }
                    std::memcpy(bas[rk].data(), v, sizeof(uint16_t) * static_cast<size_t>(dim));
                    piv[rk] = pr;
                }
                ++rk;
            }
        };

        uint64_t ops = 0;
        bool failed = false;
        int w_sub = d_target - 1;
        std::vector<std::vector<uint16_t>> bas_H(w_sub, std::vector<uint16_t>(r_H, 0));
        std::vector<std::vector<uint16_t>> bas_K(w_sub, std::vector<uint16_t>(r_KS, 0));
        std::vector<int> piv_H(w_sub, -1), piv_K(w_sub, -1);

        auto dfs_sub = [&](auto& self, int depth, int start, int rk_H, int rk_K) -> void {
            if (failed) return;
            int rem = w_sub - depth;
            int end = n - rem;
            bool is_leaf = (depth + 1 == w_sub);
            for (int c = start; c <= end; ++c) {
                int n_rkH = rk_H;
                push_col(h_cols[c].data(), r_H, bas_H, piv_H, n_rkH, !is_leaf);
                if (check_S) {
                    int n_rkK = rk_K;
                    push_col(k_cols[c].data(), r_KS, bas_K, piv_K, n_rkK, !is_leaf);
                    if (n_rkH < n_rkK) {
                        failed = true;
                        return;
                    }
                    if (is_leaf) ++ops;
                    else self(self, depth + 1, c + 1, n_rkH, n_rkK);
                } else {
                    if (n_rkH < depth + 1) {
                        failed = true;
                        return;
                    }
                    if (is_leaf) ++ops;
                    else self(self, depth + 1, c + 1, n_rkH, 0);
                }
                if (failed) return;
            }
        };
        dfs_sub(dfs_sub, 0, 0, 0, 0);
        if (failed) {
            printf("FAIL LOW_WEIGHT wt=%d algo=subsets\n", d_target - 1);
            return 1;
        }
        // If degenerate with pure_to >= 2, also prove no nonzero stabilizer of weight <= pure_to - 1
        // (equivalently every (pure_to - 1) columns of K_S have full rank pure_to - 1).
        if (check_S && pure_to >= 2) {
            int w_p = pure_to - 1;
            std::vector<std::vector<uint16_t>> bp(w_p, std::vector<uint16_t>(r_KS, 0));
            std::vector<int> pp(w_p, -1);
            bool purity_fail = false;
            auto dfs_pure = [&](auto& self, int depth, int start, int rk_K) -> void {
                if (purity_fail) return;
                int end = n - (w_p - depth);
                bool is_leaf = (depth + 1 == w_p);
                for (int c = start; c <= end; ++c) {
                    int nrk = rk_K;
                    push_col(k_cols[c].data(), r_KS, bp, pp, nrk, !is_leaf);
                    if (nrk < depth + 1) {
                        purity_fail = true;
                        return;
                    }
                    if (is_leaf) ++ops;
                    else self(self, depth + 1, c + 1, nrk);
                    if (purity_fail) return;
                }
            };
            dfs_pure(dfs_pure, 0, 0, 0);
            if (purity_fail) {
                printf("FAIL PURITY stab_wt=%d required=%d algo=subsets\n", w_p, pure_to);
                return 1;
            }
        }
        double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        printf("PASS LINEAR algo=subsets d=%d pure_to=%d min_stab_wt=%d ops=%llu sec=%.4f\n",
               d_target, pure_to, pure_to, static_cast<unsigned long long>(ops), sec);
        return 0;
    }

    if (mitm_plan.hit_table_limit) {
        printf("FAIL TABLE_LIMIT needed=%llu limit=%llu\n",
               static_cast<unsigned long long>(mitm_plan.needed_table),
               static_cast<unsigned long long>(max_table));
        return 3;
    }
    printf("FAIL OP_LIMIT bz_ops=%llu mitm_ops=%llu comb=%llu limit=%llu\n",
           static_cast<unsigned long long>(bz_ops_est),
           static_cast<unsigned long long>(mitm_plan.est_ops),
           static_cast<unsigned long long>(comb_est),
           static_cast<unsigned long long>(max_ops));
    return 4;
}

// ---------------------------------------------------------------------------
// Mode SYMPLECTIC: Canonical split_xz [X | Z] over F_p (m >= 1, 2*m*n cols)
// ---------------------------------------------------------------------------

static int run_symplectic_query(
    int p, int m, int n, int r_fp, int k_val, int d_target, int pure_to, int n_auts,
    int threads, uint64_t max_ops, uint64_t max_table
) {
    auto t0 = std::chrono::steady_clock::now();
    GF Fp;
    if (!Fp.init(p, 1, {0, 1})) {
        printf("FAIL INVALID prime=%d\n", p);
        return 2;
    }
    if (m < 1 || n < 1 || n > kMaxN || k_val < 0 || k_val > n || r_fp != m * (n - k_val) || n_auts < 0 || n_auts > 64) {
        printf("FAIL INVALID symp_bounds\n");
        return 2;
    }
    const int mn = m * n;
    const int ncols = 2 * mn;
    if (ncols > kMaxFpCols || d_target < 1 || d_target > n + 1 || pure_to < 1 || pure_to > d_target) {
        printf("FAIL INVALID symp_dims\n");
        return 2;
    }
    if (k_val == 0 && pure_to != d_target) {
        printf("FAIL INVALID k0_requires_pure\n");
        return 2;
    }

    Mat S(r_fp, std::vector<uint16_t>(ncols, 0));
    for (int r = 0; r < r_fp; ++r) {
        for (int c = 0; c < ncols; ++c) {
            int v;
            if (!(std::cin >> v) || v < 0 || v >= p) {
                printf("FAIL INVALID bad_S_entry\n");
                return 2;
            }
            S[r][c] = static_cast<uint16_t>(v);
        }
    }

    std::vector<std::vector<int>> aut_perms;
    for (int a = 0; a < n_auts; ++a) {
        std::vector<int> perm(n);
        std::vector<uint8_t> seen(n, 0);
        for (int j = 0; j < n; ++j) {
            if (!(std::cin >> perm[j]) || perm[j] < 0 || perm[j] >= n || seen[perm[j]]) {
                printf("FAIL INVALID bad_symp_aut_perm\n");
                return 2;
            }
            seen[perm[j]] = 1;
        }
        aut_perms.push_back(std::move(perm));
    }

    // Exact rank of S
    std::vector<int> id_order(ncols);
    for (int c = 0; c < ncols; ++c) id_order[c] = c;
    Mat S_rref = S;
    std::vector<int> S_pivs;
    int rk_S = rref_ordered(Fp, S_rref, r_fp, ncols, id_order, S_pivs);
    if (rk_S != r_fp) {
        printf("FAIL INVALID rank_S=%d expected=%d\n", rk_S, r_fp);
        return 2;
    }

    // Exact symplectic commutation X Z^T - Z X^T == 0 (mod p) in split_xz layout
    for (int a = 0; a < r_fp; ++a) {
        for (int b = a; b < r_fp; ++b) {
            long long acc = 0;
            for (int j = 0; j < mn; ++j) {
                acc += static_cast<long long>(S[a][j]) * S[b][mn + j]
                     - static_cast<long long>(S[a][mn + j]) * S[b][j];
            }
            if (((acc % p) + p) % p != 0) {
                printf("FAIL INVALID symp_comm row1=%d row2=%d\n", a, b);
                return 2;
            }
        }
    }

    // Verify site-permutation automorphisms preserve S (hence also preserve N(S))
    for (int ai = 0; ai < n_auts; ++ai) {
        const auto& perm = aut_perms[ai];
        std::vector<uint16_t> pushed(ncols, 0);
        for (int r = 0; r < r_fp; ++r) {
            for (int s = 0; s < n; ++s) {
                int dst = perm[s];
                for (int o = 0; o < m; ++o) {
                    pushed[m * dst + o] = S[r][m * s + o];
                    pushed[mn + m * dst + o] = S[r][mn + m * s + o];
                }
            }
            if (!in_rowspace_rref(Fp, S_rref, S_pivs, ncols, pushed.data())) {
                printf("FAIL INVALID symp_aut_%d_not_preserving_S\n", ai);
                return 2;
            }
        }
    }

    if (d_target <= 1) {
        printf("PASS SYMPLECTIC algo=trivial d=%d pure_to=%d min_stab_wt=%d ops=0\n", d_target, pure_to, d_target);
        return 0;
    }
    if (r_fp == 0) {
        printf("FAIL LOW_WEIGHT wt=1 algo=trivial\n");
        return 1;
    }

    // Build H_symp = [-Z | X] so ker(H_symp) == N(S)
    Mat H_symp(r_fp, std::vector<uint16_t>(ncols, 0));
    for (int r = 0; r < r_fp; ++r) {
        for (int j = 0; j < mn; ++j) {
            H_symp[r][j] = Fp.neg[S[r][mn + j]];
            H_symp[r][mn + j] = S[r][j];
        }
    }
    Mat G_N = compute_nullspace(Fp, H_symp, r_fp, ncols);
    int r_perp = static_cast<int>(G_N.size());
    if (r_perp != ncols - r_fp) {
        printf("FAIL INVALID symp_nullspace_dim=%d expected=%d\n", r_perp, ncols - r_fp);
        return 2;
    }

    const bool pure_only_cert = (k_val == 0 || pure_to == d_target);
    const bool check_S = !pure_only_cert;

    auto site_wt = [&](const uint16_t* v) -> int {
        int wt = 0;
        for (int s = 0; s < n; ++s) {
            bool nz = false;
            int bx = m * s;
            int bz = mn + m * s;
            for (int o = 0; o < m; ++o) {
                if (v[bx + o] || v[bz + o]) { nz = true; break; }
            }
            wt += nz ? 1 : 0;
        }
        return wt;
    };

    // -----------------------------------------------------------------------
    // Mode A: Projective Enumeration of N(S) over F_p when tiny
    // -----------------------------------------------------------------------
    uint64_t proj_cnt = safe_proj_count(p, r_perp);
    if (proj_cnt <= kGrayLimit && proj_cnt <= max_ops) {
        uint64_t ops = 0;
        bool failed = false;
        int fail_wt = 0;
        int min_stab_wt = d_target;
        std::vector<uint16_t> buf(ncols, 0);
        auto dfs_p = [&](auto& self, int idx, bool has_nz) -> void {
            if (failed) return;
            if (idx < 0) {
                if (!has_nz) return;
                ++ops;
                int wt = site_wt(buf.data());
                if (wt < d_target) {
                    if (pure_only_cert) {
                        failed = true;
                        fail_wt = wt;
                        return;
                    }
                    if (!in_rowspace_rref(Fp, S_rref, S_pivs, ncols, buf.data())) {
                        failed = true;
                        fail_wt = wt;
                        return;
                    }
                    if (wt < min_stab_wt) min_stab_wt = wt;
                }
                return;
            }
            self(self, idx - 1, has_nz);
            if (failed) return;
            const auto& row = G_N[idx];
            int max_a = has_nz ? (p - 1) : 1;
            std::vector<uint16_t> saved = buf;
            for (int a = 1; a <= max_a && !failed; ++a) {
                const uint16_t* ma = Fp.mul[a];
                for (int c = 0; c < ncols; ++c) buf[c] = Fp.add[saved[c]][ma[row[c]]];
                self(self, idx - 1, true);
            }
            buf = saved;
        };
        dfs_p(dfs_p, r_perp - 1, false);
        if (failed) {
            printf("FAIL LOW_WEIGHT wt=%d algo=symp_enum\n", fail_wt);
            return 1;
        }
        if (min_stab_wt < pure_to) {
            printf("FAIL PURITY stab_wt=%d required=%d algo=symp_enum\n", min_stab_wt, pure_to);
            return 1;
        }
        double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        printf("PASS SYMPLECTIC algo=symp_enum d=%d pure_to=%d min_stab_wt=%d ops=%llu sec=%.4f\n",
               d_target, pure_to, min_stab_wt, static_cast<unsigned long long>(ops), sec);
        return 0;
    }

    // -----------------------------------------------------------------------
    // Plan Mode C (Site-Level Syndrome-MITM when pure_only_cert & q^2 <= 256)
    // -----------------------------------------------------------------------
    const uint64_t q2_site = safe_pow_u64(static_cast<uint64_t>(p), 2 * m);
    const bool can_site_mitm = pure_only_cert && (q2_site <= 256ULL) && (r_fp * Fp.bits <= 256);
    PermGroup G_perm;
    std::vector<MitmAnchorTask> mitm_tasks;
    MitmPlan symp_mitm_plan;
    if (can_site_mitm) {
        G_perm.build(n, aut_perms);
        mitm_tasks = build_mitm_tasks(n, G_perm, d_target);
        // Each site has nz_site = q^2 - 1 nonzero Pauli tuples.
        // Note: on anchor1, scaling by F_p^* only divides by (p - 1), so anchor1 takes
        // (q^2 - 1) / (p - 1) projective Pauli choices (1 choice only when q^2-1 == p-1, never).
        // Specifically, anchor1 has n_proj = (q^2 - 1)/(p - 1) choices; anchor2 has (q^2 - 1) choices!
        const uint64_t nz_site = q2_site - 1ULL;
        const uint64_t a1_choices = nz_site / static_cast<uint64_t>(p - 1);
        uint64_t total_ops = 0;
        uint64_t max_tbl = 0;
        symp_mitm_plan.task_lmax.resize(mitm_tasks.size(), 0);
        symp_mitm_plan.task_rmax.resize(mitm_tasks.size(), 0);
        bool ok_all = true;
        for (size_t ti = 0; ti < mitm_tasks.size(); ++ti) {
            const auto& t = mitm_tasks[ti];
            const int n_anch = (t.anchor2 >= 0) ? 2 : 1;
            const int w_rem = std::max(0, d_target - 1 - n_anch);
            const int P = static_cast<int>(t.pool.size());
            const uint64_t anch_mult = (t.anchor2 >= 0) ? sat_mul(a1_choices, nz_site) : a1_choices;
            int best_L = -1;
            uint64_t best_ops = kInfOps;
            uint64_t min_tbl = kInfOps;
            for (int L = 0; L <= w_rem; ++L) {
                int R = w_rem - L;
                uint64_t tbl = count_combos_weighted(P, L, nz_site);
                if (tbl < min_tbl) min_tbl = tbl;
                if (tbl > max_table) continue;
                uint64_t probes = sat_add(1ULL, count_combos_weighted(P, R, nz_site));
                uint64_t t_ops = sat_add(tbl, sat_mul(anch_mult, probes));
                if (t_ops < best_ops) {
                    best_ops = t_ops;
                    best_L = L;
                }
            }
            if (best_L < 0) {
                symp_mitm_plan.hit_table_limit = true;
                symp_mitm_plan.needed_table = min_tbl;
                ok_all = false;
                break;
            }
            uint64_t tbl = count_combos_weighted(P, best_L, nz_site);
            if (tbl > max_tbl) max_tbl = tbl;
            total_ops = sat_add(total_ops, best_ops);
            if (total_ops > max_ops) {
                symp_mitm_plan.est_ops = total_ops;
                ok_all = false;
                break;
            }
            symp_mitm_plan.task_lmax[ti] = best_L;
            symp_mitm_plan.task_rmax[ti] = w_rem - best_L;
        }
        if (ok_all) {
            symp_mitm_plan.feasible = true;
            symp_mitm_plan.needed_table = max_tbl;
            symp_mitm_plan.est_ops = total_ops;
        }
    }

    // -----------------------------------------------------------------------
    // Plan Mode B (Site-Disjoint Brouwer-Zimmermann over F_p)
    // -----------------------------------------------------------------------
    struct SympBZMat {
        Mat G;
        int r_j = 0;
        int u_j = 1;  // max pivot cols in any single site of this block
    };
    auto col_to_site = [&](int c) -> int {
        return (c < mn) ? (c / m) : ((c - mn) / m);
    };
    std::vector<SympBZMat> symp_bz;
    std::vector<uint8_t> used_site(n, 0);
    int used_sites_cnt = 0;
    while (used_sites_cnt < n) {
        std::vector<int> col_order;
        col_order.reserve(ncols);
        for (int s = 0; s < n; ++s) {
            if (!used_site[s]) {
                for (int o = 0; o < m; ++o) col_order.push_back(m * s + o);
                for (int o = 0; o < m; ++o) col_order.push_back(mn + m * s + o);
            }
        }
        for (int s = 0; s < n; ++s) {
            if (used_site[s]) {
                for (int o = 0; o < m; ++o) col_order.push_back(m * s + o);
                for (int o = 0; o < m; ++o) col_order.push_back(mn + m * s + o);
            }
        }
        Mat Mj = G_N;
        std::vector<int> pivs;
        rref_ordered(Fp, Mj, r_perp, ncols, col_order, pivs);
        int r_j = 0;
        std::vector<int> site_cnt(n, 0);
        int u_j = 0;
        for (int pc : pivs) {
            int s = col_to_site(pc);
            if (!used_site[s]) {
                ++r_j;
                ++site_cnt[s];
                if (site_cnt[s] > u_j) u_j = site_cnt[s];
            } else {
                break;
            }
        }
        if (r_j == 0) break;
        for (int s = 0; s < n; ++s) {
            if (site_cnt[s] > 0) {
                used_site[s] = 1;
                ++used_sites_cnt;
            }
        }
        symp_bz.push_back(SympBZMat{std::move(Mj), r_j, u_j});
    }

    auto plan_symp_bz = [&](const std::vector<SympBZMat>& mats, int& out_w, int& out_j, uint64_t& out_ops) -> bool {
        out_ops = 0;
        if (mats.empty()) return false;
        int L = static_cast<int>(mats.size());
        for (int w = 1; w <= r_perp; ++w) {
            uint64_t ckw = safe_comb(r_perp, w);
            uint64_t p1w = safe_pow_u64(static_cast<uint64_t>(p - 1), w - 1);
            uint64_t step_ops = sat_mul(ckw, p1w);
            for (int j = 0; j < L; ++j) {
                out_ops = sat_add(out_ops, step_ops);
                if (out_ops > max_ops) return false;
                int lb = 0;
                for (int bi = 0; bi < L; ++bi) {
                    int w_m = (bi <= j) ? w : (w - 1);
                    int t = w_m + 1 - (r_perp - mats[bi].r_j);
                    if (t > 0) lb += (t + mats[bi].u_j - 1) / mats[bi].u_j;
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

    int sbz_w = 0, sbz_j = 0;
    uint64_t sbz_ops_est = kInfOps;
    bool sbz_ok = plan_symp_bz(symp_bz, sbz_w, sbz_j, sbz_ops_est);

    // Plan Mode D: Site-subset rank duality C(n, d_target - 1)
    uint64_t comb_est = safe_comb(n, d_target - 1);
    if (!pure_only_cert && pure_to > 1) comb_est = sat_add(comb_est, safe_comb(n, pure_to - 1));
    bool comb_ok = (comb_est <= max_ops && comb_est <= 500000ULL);

    enum class SAlgo { NONE, MITM, BZ, SUBSETS };
    SAlgo chosen = SAlgo::NONE;
    uint64_t best_cost = kInfOps;
    if (symp_mitm_plan.feasible && symp_mitm_plan.est_ops < best_cost) {
        chosen = SAlgo::MITM;
        best_cost = symp_mitm_plan.est_ops;
    }
    if (sbz_ok && sbz_ops_est < best_cost) {
        chosen = SAlgo::BZ;
        best_cost = sbz_ops_est;
    }
    if (comb_ok && (comb_est * static_cast<uint64_t>(r_fp + 1)) < best_cost) {
        chosen = SAlgo::SUBSETS;
        best_cost = comb_est * static_cast<uint64_t>(r_fp + 1);
    }

    if (chosen == SAlgo::MITM) {
        const int total_bits = r_fp * Fp.bits;
        const int key_mode = (total_bits <= 64) ? 1 : ((total_bits <= 128) ? 2 : 3);
        const bool char2 = (p == 2);
        const int two_m = 2 * m;
        const int nz_site = static_cast<int>(q2_site - 1ULL);

        // Precompute all nonzero Pauli syndromes per site: site_syn[s][a][r] for a = 1..q^2-1
        // and projective representatives a1_list (first nonzero F_p digit == 1).
        std::vector<int> a1_list;
        std::vector<std::vector<uint16_t>> digits(nz_site + 1, std::vector<uint16_t>(two_m, 0));
        for (int a = 1; a <= nz_site; ++a) {
            int rem = a;
            int first_nz = -1;
            for (int o = 0; o < two_m; ++o) {
                digits[a][o] = static_cast<uint16_t>(rem % p);
                if (first_nz < 0 && digits[a][o] != 0) first_nz = digits[a][o];
                rem /= p;
            }
            if (first_nz == 1) a1_list.push_back(a);
        }

        std::vector<std::vector<std::vector<uint16_t>>> site_syn(
            n, std::vector<std::vector<uint16_t>>(nz_site + 1, std::vector<uint16_t>(r_fp, 0))
        );
        std::vector<std::vector<Key256>> site_keys(n, std::vector<Key256>(nz_site + 1));
        for (int s = 0; s < n; ++s) {
            for (int a = 1; a <= nz_site; ++a) {
                bool all_z = true;
                for (int r = 0; r < r_fp; ++r) {
                    uint16_t acc = 0;
                    for (int o = 0; o < m; ++o) {
                        uint16_t dx = digits[a][o];
                        uint16_t dz = digits[a][m + o];
                        if (dx) acc = Fp.add[acc][Fp.mul[dx][H_symp[r][m * s + o]]];
                        if (dz) acc = Fp.add[acc][Fp.mul[dz][H_symp[r][mn + m * s + o]]];
                    }
                    site_syn[s][a][r] = acc;
                    if (acc) all_z = false;
                }
                if (all_z) {
                    printf("FAIL LOW_WEIGHT wt=1 algo=symp_mitm\n");
                    return 1;
                }
                if (char2) site_keys[s][a] = pack_syndrome(site_syn[s][a].data(), r_fp, Fp.bits);
            }
        }
        if (d_target <= 2) {
            double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
            printf("PASS SYMPLECTIC algo=symp_mitm d=%d pure_to=%d min_stab_wt=%d ops=%d sec=%.4f\n",
                   d_target, pure_to, d_target, n * nz_site, sec);
            return 0;
        }

        std::atomic<bool> stop_flag{false};
        std::atomic<int> fail_status{0};
        std::atomic<int> fail_wt{d_target};
        std::atomic<uint64_t> global_ops{0};

        for (size_t ti = 0; ti < mitm_tasks.size() && !stop_flag.load(std::memory_order_relaxed); ++ti) {
            const auto& task = mitm_tasks[ti];
            const int L_max = symp_mitm_plan.task_lmax[ti];
            const int R_max = symp_mitm_plan.task_rmax[ti];
            const int P = static_cast<int>(task.pool.size());
            const uint64_t tbl_est = count_combos_weighted(P, L_max, static_cast<uint64_t>(nz_site));

            HashSet64 hs64;
            HashSet128 hs128;
            HashSet256 hs256;
            if (L_max >= 1) {
                if (key_mode == 1) hs64.init(tbl_est);
                else if (key_mode == 2) hs128.init(tbl_est);
                else hs256.init(tbl_est);

                uint64_t l_ops = 0;
                if (char2) {
                    auto b_dfs = [&](auto& self, int depth, int start, const Key256& cur) -> void {
                        if (stop_flag.load(std::memory_order_relaxed)) return;
                        for (int idx = start; idx < P; ++idx) {
                            int site = task.pool[idx];
                            const auto& sk = site_keys[site];
                            for (int a = 1; a <= nz_site; ++a) {
                                Key256 nxt = cur ^ sk[a];
                                ++l_ops;
                                if ((l_ops & 4095ULL) == 0ULL) {
                                    if (global_ops.fetch_add(4096ULL, std::memory_order_relaxed) + 4096ULL > max_ops) {
                                        fail_status.store(4, std::memory_order_relaxed);
                                        stop_flag.store(true, std::memory_order_relaxed);
                                        return;
                                    }
                                }
                                if (nxt.is_zero()) {
                                    fail_wt.store(depth + 1, std::memory_order_relaxed);
                                    fail_status.store(1, std::memory_order_relaxed);
                                    stop_flag.store(true, std::memory_order_relaxed);
                                    return;
                                }
                                if (key_mode == 1) hs64.insert(nxt.w[0]);
                                else if (key_mode == 2) hs128.insert(nxt.w[0], nxt.w[1]);
                                else hs256.insert(nxt);
                                if (depth + 1 < L_max) {
                                    self(self, depth + 1, idx + 1, nxt);
                                    if (stop_flag.load(std::memory_order_relaxed)) return;
                                }
                            }
                        }
                    };
                    b_dfs(b_dfs, 0, 0, Key256{});
                } else {
                    std::vector<uint16_t> cur(r_fp, 0);
                    auto b_dfs_odd = [&](auto& self, int depth, int start) -> void {
                        if (stop_flag.load(std::memory_order_relaxed)) return;
                        std::vector<uint16_t> saved = cur;
                        for (int idx = start; idx < P; ++idx) {
                            int site = task.pool[idx];
                            for (int a = 1; a <= nz_site; ++a) {
                                const auto& ss = site_syn[site][a];
                                bool all_z = true;
                                for (int r = 0; r < r_fp; ++r) {
                                    uint16_t nv = Fp.add[saved[r]][ss[r]];
                                    cur[r] = nv;
                                    if (nv) all_z = false;
                                }
                                ++l_ops;
                                if ((l_ops & 4095ULL) == 0ULL) {
                                    if (global_ops.fetch_add(4096ULL, std::memory_order_relaxed) + 4096ULL > max_ops) {
                                        fail_status.store(4, std::memory_order_relaxed);
                                        stop_flag.store(true, std::memory_order_relaxed);
                                        return;
                                    }
                                }
                                if (all_z) {
                                    fail_wt.store(depth + 1, std::memory_order_relaxed);
                                    fail_status.store(1, std::memory_order_relaxed);
                                    stop_flag.store(true, std::memory_order_relaxed);
                                    return;
                                }
                                Key256 k = pack_syndrome(cur.data(), r_fp, Fp.bits);
                                if (key_mode == 1) hs64.insert(k.w[0]);
                                else if (key_mode == 2) hs128.insert(k.w[0], k.w[1]);
                                else hs256.insert(k);
                                if (depth + 1 < L_max) {
                                    self(self, depth + 1, idx + 1);
                                    if (stop_flag.load(std::memory_order_relaxed)) return;
                                }
                            }
                        }
                        cur = saved;
                    };
                    b_dfs_odd(b_dfs_odd, 0, 0);
                }
                global_ops.fetch_add(l_ops & 4095ULL, std::memory_order_relaxed);
                if (stop_flag.load(std::memory_order_relaxed)) break;
            }

            const int n_anch = (task.anchor2 >= 0) ? 2 : 1;
            std::vector<std::vector<uint16_t>> anch_syns;
            std::vector<Key256> anch_keys;
            if (task.anchor2 < 0) {
                for (int a1 : a1_list) {
                    anch_syns.push_back(site_syn[task.anchor1][a1]);
                    anch_keys.push_back(pack_syndrome(site_syn[task.anchor1][a1].data(), r_fp, Fp.bits));
                }
            } else {
                for (int a1 : a1_list) {
                    const auto& s1 = site_syn[task.anchor1][a1];
                    for (int a2 = 1; a2 <= nz_site; ++a2) {
                        const auto& s2 = site_syn[task.anchor2][a2];
                        std::vector<uint16_t> comb(r_fp);
                        bool all_z = true;
                        for (int r = 0; r < r_fp; ++r) {
                            comb[r] = Fp.add[s1[r]][s2[r]];
                            if (comb[r]) all_z = false;
                        }
                        if (all_z) {
                            fail_wt.store(2, std::memory_order_relaxed);
                            fail_status.store(1, std::memory_order_relaxed);
                            stop_flag.store(true, std::memory_order_relaxed);
                            break;
                        }
                        anch_keys.push_back(pack_syndrome(comb.data(), r_fp, Fp.bits));
                        anch_syns.push_back(std::move(comb));
                    }
                    if (stop_flag.load(std::memory_order_relaxed)) break;
                }
            }
            if (stop_flag.load(std::memory_order_relaxed)) break;

            auto probe_hit = [&](const Key256& nk) -> bool {
                if (nk.is_zero()) return true;
                if (L_max == 0) return false;
                if (key_mode == 1) return hs64.contains(nk.w[0]);
                if (key_mode == 2) return hs128.contains(nk.w[0], nk.w[1]);
                return hs256.contains(nk);
            };

            for (size_t ai = 0; ai < anch_syns.size() && !stop_flag.load(std::memory_order_relaxed); ++ai) {
                Key256 nk;
                if (char2) {
                    nk = anch_keys[ai];
                } else {
                    std::vector<uint16_t> nb(r_fp);
                    for (int r = 0; r < r_fp; ++r) nb[r] = Fp.neg[anch_syns[ai][r]];
                    nk = pack_syndrome(nb.data(), r_fp, Fp.bits);
                }
                if (probe_hit(nk)) {
                    fail_wt.store(n_anch + L_max, std::memory_order_relaxed);
                    fail_status.store(1, std::memory_order_relaxed);
                    stop_flag.store(true, std::memory_order_relaxed);
                    break;
                }
            }
            if (stop_flag.load(std::memory_order_relaxed) || R_max == 0 || P == 0) continue;

            const size_t total_jobs = anch_syns.size() * static_cast<size_t>(P);
            std::atomic<size_t> next_job{0};
            const int n_workers = std::max(1, std::min(threads, static_cast<int>(total_jobs)));

            auto worker = [&]() {
                uint64_t l_ops = 0;
                std::vector<uint16_t> cur(r_fp);
                std::vector<uint16_t> nb(r_fp);
                while (!stop_flag.load(std::memory_order_relaxed)) {
                    size_t jid = next_job.fetch_add(1, std::memory_order_relaxed);
                    if (jid >= total_jobs) break;
                    size_t ai = jid / static_cast<size_t>(P);
                    int idx0 = static_cast<int>(jid % static_cast<size_t>(P));
                    int site0 = task.pool[idx0];
                    if (char2) {
                        const Key256& akey = anch_keys[ai];
                        const auto& sk0 = site_keys[site0];
                        auto p_dfs = [&](auto& self, int depth, int start, const Key256& ck) -> void {
                            if (stop_flag.load(std::memory_order_relaxed)) return;
                            for (int idx = start; idx < P; ++idx) {
                                int site = task.pool[idx];
                                const auto& sk = site_keys[site];
                                for (int a = 1; a <= nz_site; ++a) {
                                    Key256 nxt = ck ^ sk[a];
                                    ++l_ops;
                                    if ((l_ops & 4095ULL) == 0ULL) {
                                        if (global_ops.fetch_add(4096ULL, std::memory_order_relaxed) + 4096ULL > max_ops) {
                                            fail_status.store(4, std::memory_order_relaxed);
                                            stop_flag.store(true, std::memory_order_relaxed);
                                            return;
                                        }
                                    }
                                    if (probe_hit(nxt)) {
                                        fail_wt.store(n_anch + depth + 1 + L_max, std::memory_order_relaxed);
                                        fail_status.store(1, std::memory_order_relaxed);
                                        stop_flag.store(true, std::memory_order_relaxed);
                                        return;
                                    }
                                    if (depth + 1 < R_max) {
                                        self(self, depth + 1, idx + 1, nxt);
                                        if (stop_flag.load(std::memory_order_relaxed)) return;
                                    }
                                }
                            }
                        };
                        for (int a0 = 1; a0 <= nz_site && !stop_flag.load(std::memory_order_relaxed); ++a0) {
                            Key256 nxt = akey ^ sk0[a0];
                            ++l_ops;
                            if (probe_hit(nxt)) {
                                fail_wt.store(n_anch + 1 + L_max, std::memory_order_relaxed);
                                fail_status.store(1, std::memory_order_relaxed);
                                stop_flag.store(true, std::memory_order_relaxed);
                                break;
                            }
                            if (R_max > 1) p_dfs(p_dfs, 1, idx0 + 1, nxt);
                        }
                    } else {
                        const auto& asyn = anch_syns[ai];
                        auto p_dfs_odd = [&](auto& self, int depth, int start) -> void {
                            if (stop_flag.load(std::memory_order_relaxed)) return;
                            std::vector<uint16_t> saved = cur;
                            for (int idx = start; idx < P; ++idx) {
                                int site = task.pool[idx];
                                for (int a = 1; a <= nz_site; ++a) {
                                    const auto& ss = site_syn[site][a];
                                    for (int r = 0; r < r_fp; ++r) {
                                        uint16_t nv = Fp.add[saved[r]][ss[r]];
                                        cur[r] = nv;
                                        nb[r] = Fp.neg[nv];
                                    }
                                    ++l_ops;
                                    if ((l_ops & 4095ULL) == 0ULL) {
                                        if (global_ops.fetch_add(4096ULL, std::memory_order_relaxed) + 4096ULL > max_ops) {
                                            fail_status.store(4, std::memory_order_relaxed);
                                            stop_flag.store(true, std::memory_order_relaxed);
                                            return;
                                        }
                                    }
                                    if (probe_hit(pack_syndrome(nb.data(), r_fp, Fp.bits))) {
                                        fail_wt.store(n_anch + depth + 1 + L_max, std::memory_order_relaxed);
                                        fail_status.store(1, std::memory_order_relaxed);
                                        stop_flag.store(true, std::memory_order_relaxed);
                                        return;
                                    }
                                    if (depth + 1 < R_max) {
                                        self(self, depth + 1, idx + 1);
                                        if (stop_flag.load(std::memory_order_relaxed)) return;
                                    }
                                }
                            }
                            cur = saved;
                        };
                        for (int a0 = 1; a0 <= nz_site && !stop_flag.load(std::memory_order_relaxed); ++a0) {
                            const auto& ss0 = site_syn[site0][a0];
                            for (int r = 0; r < r_fp; ++r) {
                                cur[r] = Fp.add[asyn[r]][ss0[r]];
                                nb[r] = Fp.neg[cur[r]];
                            }
                            ++l_ops;
                            if (probe_hit(pack_syndrome(nb.data(), r_fp, Fp.bits))) {
                                fail_wt.store(n_anch + 1 + L_max, std::memory_order_relaxed);
                                fail_status.store(1, std::memory_order_relaxed);
                                stop_flag.store(true, std::memory_order_relaxed);
                                break;
                            }
                            if (R_max > 1) p_dfs_odd(p_dfs_odd, 1, idx0 + 1);
                        }
                    }
                }
                global_ops.fetch_add(l_ops & 4095ULL, std::memory_order_relaxed);
            };
            if (n_workers == 1) {
                worker();
            } else {
                std::vector<std::thread> ths;
                ths.reserve(n_workers);
                for (int w = 0; w < n_workers; ++w) ths.emplace_back(worker);
                for (auto& th : ths) th.join();
            }
        }

        int st = fail_status.load(std::memory_order_relaxed);
        if (st == 1) {
            printf("FAIL LOW_WEIGHT wt=%d algo=symp_mitm\n", fail_wt.load());
            return 1;
        }
        if (st == 4) {
            printf("FAIL OP_LIMIT ops=%llu limit=%llu algo=symp_mitm\n",
                   static_cast<unsigned long long>(global_ops.load()), static_cast<unsigned long long>(max_ops));
            return 4;
        }
        double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        printf("PASS SYMPLECTIC algo=symp_mitm d=%d pure_to=%d min_stab_wt=%d ops=%llu aut_order=%zu sec=%.4f\n",
               d_target, pure_to, d_target, static_cast<unsigned long long>(global_ops.load()), G_perm.elems.size(), sec);
        return 0;
    }

    if (chosen == SAlgo::BZ) {
        std::atomic<bool> stop_flag{false};
        std::atomic<int> fail_wt{d_target};
        std::atomic<int> min_stab{d_target};
        std::atomic<uint64_t> global_ops{0};
        const int L = static_cast<int>(symp_bz.size());
        auto update_min_stab = [&](int wt) {
            int cur = min_stab.load(std::memory_order_relaxed);
            while (wt < cur && !min_stab.compare_exchange_weak(cur, wt, std::memory_order_relaxed)) {}
        };

        for (int w = 1; w <= sbz_w && !stop_flag.load(std::memory_order_relaxed); ++w) {
            int j_lim = (w == sbz_w) ? (sbz_j + 1) : L;
            for (int j = 0; j < j_lim && !stop_flag.load(std::memory_order_relaxed); ++j) {
                const auto& bm = symp_bz[j];
                const int end0 = r_perp - w;
                std::atomic<int> next_i0{0};
                int n_workers = (w == 1) ? 1 : std::max(1, std::min(threads, end0 + 1));

                auto worker = [&]() {
                    uint64_t l_ops = 0;
                    uint16_t cur[kMaxFpCols]{};
                    auto dfs_s = [&](auto& self, int depth, int start) -> void {
                        if (stop_flag.load(std::memory_order_relaxed)) return;
                        int end = r_perp - (w - depth);
                        uint16_t saved[kMaxFpCols];
                        std::memcpy(saved, cur, sizeof(uint16_t) * static_cast<size_t>(ncols));
                        for (int i = start; i <= end && !stop_flag.load(std::memory_order_relaxed); ++i) {
                            const auto& grow = bm.G[i];
                            for (int val = 1; val < p && !stop_flag.load(std::memory_order_relaxed); ++val) {
                                const uint16_t* mv = Fp.mul[val];
                                for (int c = 0; c < ncols; ++c) cur[c] = Fp.add[saved[c]][mv[grow[c]]];
                                if (depth + 1 == w) {
                                    ++l_ops;
                                    int wt = site_wt(cur);
                                    if (wt < d_target) {
                                        if (pure_only_cert || !in_rowspace_rref(Fp, S_rref, S_pivs, ncols, cur)) {
                                            fail_wt.store(wt, std::memory_order_relaxed);
                                            stop_flag.store(true, std::memory_order_relaxed);
                                            return;
                                        }
                                        update_min_stab(wt);
                                    }
                                } else {
                                    self(self, depth + 1, i + 1);
                                }
                            }
                        }
                        std::memcpy(cur, saved, sizeof(uint16_t) * static_cast<size_t>(ncols));
                    };
                    while (!stop_flag.load(std::memory_order_relaxed)) {
                        int i0 = next_i0.fetch_add(1, std::memory_order_relaxed);
                        if (i0 > end0) break;
                        std::memcpy(cur, bm.G[i0].data(), sizeof(uint16_t) * static_cast<size_t>(ncols));
                        if (w == 1) {
                            ++l_ops;
                            int wt = site_wt(cur);
                            if (wt < d_target) {
                                if (pure_only_cert || !in_rowspace_rref(Fp, S_rref, S_pivs, ncols, cur)) {
                                    fail_wt.store(wt, std::memory_order_relaxed);
                                    stop_flag.store(true, std::memory_order_relaxed);
                                    break;
                                }
                                update_min_stab(wt);
                            }
                        } else {
                            dfs_s(dfs_s, 1, i0 + 1);
                        }
                    }
                    global_ops.fetch_add(l_ops, std::memory_order_relaxed);
                };
                if (n_workers == 1) worker();
                else {
                    std::vector<std::thread> ths;
                    ths.reserve(n_workers);
                    for (int tw = 0; tw < n_workers; ++tw) ths.emplace_back(worker);
                    for (auto& th : ths) th.join();
                }
            }
        }
        if (stop_flag.load(std::memory_order_relaxed)) {
            printf("FAIL LOW_WEIGHT wt=%d algo=symp_bz\n", fail_wt.load());
            return 1;
        }
        int ms = min_stab.load();
        if (ms < pure_to) {
            printf("FAIL PURITY stab_wt=%d required=%d algo=symp_bz\n", ms, pure_to);
            return 1;
        }
        double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        printf("PASS SYMPLECTIC algo=symp_bz d=%d pure_to=%d min_stab_wt=%d ops=%llu sec=%.4f\n",
               d_target, pure_to, ms, static_cast<unsigned long long>(global_ops.load()), sec);
        return 0;
    }

    if (chosen == SAlgo::SUBSETS) {
        // Exact site-subset rank duality over F_p
        Mat K_S;
        int r_KS = 0;
        if (check_S) {
            K_S = compute_nullspace(Fp, S, r_fp, ncols);
            r_KS = static_cast<int>(K_S.size());
        }
        auto get_site_cols = [&](int s) -> std::vector<int> {
            std::vector<int> cols;
            cols.reserve(2 * m);
            for (int o = 0; o < m; ++o) cols.push_back(m * s + o);
            for (int o = 0; o < m; ++o) cols.push_back(mn + m * s + o);
            return cols;
        };
        auto rank_subset = [&](const Mat& M, int rows, const std::vector<int>& sites) -> int {
            if (rows == 0 || sites.empty()) return 0;
            std::vector<int> cols;
            cols.reserve(sites.size() * static_cast<size_t>(2 * m));
            for (int s : sites) {
                auto sc = get_site_cols(s);
                cols.insert(cols.end(), sc.begin(), sc.end());
            }
            int nc = static_cast<int>(cols.size());
            Mat sub(rows, std::vector<uint16_t>(nc, 0));
            for (int r = 0; r < rows; ++r) {
                for (int j = 0; j < nc; ++j) sub[r][j] = M[r][cols[j]];
            }
            std::vector<int> ord(nc);
            for (int j = 0; j < nc; ++j) ord[j] = j;
            std::vector<int> pivs;
            return rref_ordered(Fp, sub, rows, nc, ord, pivs);
        };

        uint64_t ops = 0;
        bool failed = false;
        int w_sub = d_target - 1;
        std::vector<int> chosen_sites;
        auto dfs_ss = [&](auto& self, int start) -> void {
            if (failed) return;
            if (static_cast<int>(chosen_sites.size()) == w_sub) {
                ++ops;
                int rk_H = rank_subset(H_symp, r_fp, chosen_sites);
                if (check_S) {
                    int rk_K = rank_subset(K_S, r_KS, chosen_sites);
                    if (rk_H < rk_K) { failed = true; return; }
                } else {
                    if (rk_H < 2 * m * w_sub) { failed = true; return; }
                }
                return;
            }
            int need = w_sub - static_cast<int>(chosen_sites.size());
            for (int s = start; s <= n - need && !failed; ++s) {
                chosen_sites.push_back(s);
                self(self, s + 1);
                chosen_sites.pop_back();
            }
        };
        dfs_ss(dfs_ss, 0);
        if (failed) {
            printf("FAIL LOW_WEIGHT wt=%d algo=symp_subsets\n", w_sub);
            return 1;
        }
        if (check_S && pure_to >= 2) {
            int w_p = pure_to - 1;
            bool pfail = false;
            chosen_sites.clear();
            auto dfs_sp = [&](auto& self, int start) -> void {
                if (pfail) return;
                if (static_cast<int>(chosen_sites.size()) == w_p) {
                    ++ops;
                    int rk_K = rank_subset(K_S, r_KS, chosen_sites);
                    if (rk_K < 2 * m * w_p) { pfail = true; return; }
                    return;
                }
                int need = w_p - static_cast<int>(chosen_sites.size());
                for (int s = start; s <= n - need && !pfail; ++s) {
                    chosen_sites.push_back(s);
                    self(self, s + 1);
                    chosen_sites.pop_back();
                }
            };
            dfs_sp(dfs_sp, 0);
            if (pfail) {
                printf("FAIL PURITY stab_wt=%d required=%d algo=symp_subsets\n", w_p, pure_to);
                return 1;
            }
        }
        double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        printf("PASS SYMPLECTIC algo=symp_subsets d=%d pure_to=%d min_stab_wt=%d ops=%llu sec=%.4f\n",
               d_target, pure_to, pure_to, static_cast<unsigned long long>(ops), sec);
        return 0;
    }

    if (symp_mitm_plan.hit_table_limit) {
        printf("FAIL TABLE_LIMIT needed=%llu limit=%llu\n",
               static_cast<unsigned long long>(symp_mitm_plan.needed_table),
               static_cast<unsigned long long>(max_table));
        return 3;
    }
    printf("FAIL OP_LIMIT sbz_ops=%llu mitm_ops=%llu comb=%llu limit=%llu\n",
           static_cast<unsigned long long>(sbz_ops_est),
           static_cast<unsigned long long>(symp_mitm_plan.est_ops),
           static_cast<unsigned long long>(comb_est),
           static_cast<unsigned long long>(max_ops));
    return 4;
}

}  // namespace

int main(int argc, char** argv) {
    int threads = 2;
    uint64_t max_ops = kDefaultMaxOps;
    uint64_t max_table = kDefaultMaxTable;

    for (int i = 1; i < argc; ++i) {
        std::string arg = argv[i];
        if (arg == "--threads" && i + 1 < argc) {
            if (!parse_int_strict(argv[++i], threads) || threads < 1 || threads > 6) {
                printf("FAIL INVALID bad_threads\n");
                return 2;
            }
        } else if (arg == "--max-ops" && i + 1 < argc) {
            if (!parse_u64_strict(argv[++i], max_ops) || max_ops == 0) {
                printf("FAIL INVALID bad_max_ops\n");
                return 2;
            }
        } else if (arg == "--max-table" && i + 1 < argc) {
            if (!parse_u64_strict(argv[++i], max_table) || max_table == 0) {
                printf("FAIL INVALID bad_max_table\n");
                return 2;
            }
        } else {
            printf("FAIL INVALID unknown_arg\n");
            return 2;
        }
    }

    std::string mode;
    if (!(std::cin >> mode)) {
        printf("FAIL INVALID empty_stdin\n");
        return 2;
    }
    if (mode == "LINEAR") {
        int p, deg, n, r_H, r_S, k_val, d_target, pure_to, n_auts;
        if (!(std::cin >> p >> deg >> n >> r_H >> r_S >> k_val >> d_target >> pure_to >> n_auts)) {
            printf("FAIL INVALID linear_header\n");
            return 2;
        }
        return run_linear_query(p, deg, n, r_H, r_S, k_val, d_target, pure_to, n_auts, threads, max_ops, max_table);
    }
    if (mode == "SYMPLECTIC") {
        int p, m, n, r_fp, k_val, d_target, pure_to, n_auts;
        if (!(std::cin >> p >> m >> n >> r_fp >> k_val >> d_target >> pure_to >> n_auts)) {
            printf("FAIL INVALID symp_header\n");
            return 2;
        }
        return run_symplectic_query(p, m, n, r_fp, k_val, d_target, pure_to, n_auts, threads, max_ops, max_table);
    }
    printf("FAIL INVALID unknown_mode\n");
    return 2;
}
