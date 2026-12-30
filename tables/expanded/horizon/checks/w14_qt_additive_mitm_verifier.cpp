// Independent Multi-Core C++17 Exact Syndrome-MITM Verifier for Wave 14
// B-Block lambda-Quasi-Twisted Construction X (F_4 & F_9) + F_4-Additive Cyclic Codes.
//
// Zero external dependencies (pure C++17 stdlib + pthreads). Zero shared source
// with the hunter. Fail-closed on invalid parameters, range/overflow errors,
// weight-cap overflow (FAIL INCONCLUSIVE), table-limit overflow (FAIL TABLE_LIMIT),
// op-limit overflow (FAIL OP_LIMIT), or any nonzero codeword of weight <= d_target - 1
// (FAIL LOW_WEIGHT).
//
// Mathematical basis:
//   Let H (m x n) over F_4 or F_9 (or binary symplectic S, r x 2n, for F_4-additive)
//   have a verified unitary monomial block-shift automorphism P_sigma acting as
//   simultaneous lam-constacyclic shift on B blocks of length m_blk (cols 0..B*m_blk-1)
//   and unitary scalar on e in {0, 1} auxiliary column (col B*m_blk).
//   Every nonzero codeword c in ker(H) (resp. S^{perp_s}) has either:
//     - first nonzero block b in {0..B-1}: applying P_sigma^s moves a nonzero entry
//       in block b to anchor = b*m_blk while keeping blocks 0..b-1 identically zero;
//       for F_4/F_9-linear codes scalar symmetry normalizes c[anchor] = 1, whereas for
//       F_4-additive cyclic (B=1, m_blk=n, e=0) ALL THREE non-identity Paulis
//       {X, Z, Y} at anchor = 0 are checked explicitly; or
//     - all B blocks zero and nonzero entry at aux col anchor = B*m_blk (e == 1).
//   After checking weight 1 across ALL n columns, for each anchor we rule out any
//   vector of free weight 1..M_eff (M_eff = min(d_target - 2, n - anchor - 1)) on
//   [anchor + 1 .. n - 1] matching target = -syn(anchor). Splitting a = M_eff / 2,
//   b_wt = M_eff - a (0 <= a <= b_wt <= a + 1, a + b_wt = M_eff, capped at a, b_wt <= 4):
//     - Hash table T stores all free sums of weight 0..a (covering 0..a directly).
//     - Multi-threaded probes of exact weight b_wt query target - v in T (covering
//       all weights b_wt..a+b_wt = M_eff).
//   Because anchor < anchor + 1 <= supp(u) U supp(v), any collision produces a
//   GUARANTEED NONZERO codeword anchor_vec + u + v of weight <= 1 + a + b_wt <= d_target - 1
//   (zero false negatives AND zero false positives).
//
// CLI:
//   w14_qt_additive_mitm_verifier [--threads T] [--max-ops M] [--max-table K]
//
// Stdin modes (single task per invocation; trailing tokens rejected):
//   1) W14_F4_QT <n> <m> <B> <m_blk> <d_target>
//      <m*n decimal entries in 0..3, row-major>
//   2) W14_F4_ADD <n> <r> <d_target>
//      <n hex u64 sx[0..n-1]> <n hex u64 sz[0..n-1]>
//   3) W14_F9_QT <n> <m> <B> <m_blk> <d_target>
//      <m*n decimal entries in 0..8, row-major>
//
// Exit codes:
//   0: PASS W14_MITM mode=<mode> n=<n> m=<m> B=<B> m_blk=<m_blk> d=<d> ops=<ops>
//   1: FAIL LOW_WEIGHT wt=<w>
//   2: FAIL INVALID <reason>
//   3: FAIL TABLE_LIMIT needed=<need> limit=<limit>
//   4: FAIL OP_LIMIT ops=<ops> limit=<limit>
//   5: FAIL INCONCLUSIVE <reason>

#include <algorithm>
#include <array>
#include <atomic>
#include <cerrno>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <numeric>
#include <string>
#include <thread>
#include <utility>
#include <vector>

namespace {

static constexpr uint64_t kDefaultMaxOps = 25000000000ULL;   // 25B ops
static constexpr uint64_t kDefaultMaxTable = 60000000ULL;    // 60M entries
static constexpr uint64_t kU64Max = std::numeric_limits<uint64_t>::max();

static bool parse_u64_dec_strict(const std::string& s, uint64_t& out) {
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

static bool parse_u64_hex_strict(const std::string& s, uint64_t& out) {
    if (s.empty() || s.size() > 16) return false;
    for (char ch : s) {
        bool ok = (ch >= '0' && ch <= '9') || (ch >= 'a' && ch <= 'f') || (ch >= 'A' && ch <= 'F');
        if (!ok) return false;
    }
    errno = 0;
    char* endp = nullptr;
    unsigned long long v = std::strtoull(s.c_str(), &endp, 16);
    if (errno == ERANGE || !endp || *endp != '\0') return false;
    out = static_cast<uint64_t>(v);
    return true;
}

static bool parse_int_strict(const std::string& s, int& out) {
    uint64_t u = 0;
    if (!parse_u64_dec_strict(s, u)) return false;
    if (u > static_cast<uint64_t>(std::numeric_limits<int>::max())) return false;
    out = static_cast<int>(u);
    return true;
}

static inline uint64_t sat_add(uint64_t a, uint64_t b) {
    return (a > kU64Max - b) ? kU64Max : (a + b);
}

static inline uint64_t sat_mul(uint64_t a, uint64_t b) {
    if (a == 0 || b == 0) return 0;
    if (a > kU64Max / b) return kU64Max;
    return a * b;
}

// Compute 1 + sum_{w=1}^{k} C(P, w) * base^w (saturating at UINT64_MAX).
static uint64_t count_table_entries(int P, int k, uint64_t base) {
    if (k <= 0 || P <= 0) return 1ULL;
    if (k > P) k = P;
    uint64_t total = 1ULL;
    uint64_t comb = 1ULL;
    uint64_t pow_b = 1ULL;
    for (int s = 1; s <= k; ++s) {
        uint64_t num = static_cast<uint64_t>(P - s + 1);
        uint64_t den = static_cast<uint64_t>(s);
        uint64_t g = std::gcd(comb, den);
        comb /= g;
        den /= g;
        num /= den;
        comb = sat_mul(comb, num);
        pow_b = sat_mul(pow_b, base);
        total = sat_add(total, sat_mul(comb, pow_b));
    }
    return total;
}

static inline uint64_t splitmix64(uint64_t x) {
    x += 0x9e3779b97f4a7c15ULL;
    x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
    x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL;
    return x ^ (x >> 31);
}

static size_t choose_table_cap(uint64_t expected_entries) {
    uint64_t min_slots = sat_add(sat_mul(expected_entries, 100ULL) / 70ULL, 16ULL);
    size_t cap = 64;
    while (static_cast<uint64_t>(cap) < min_slots) {
        if (cap > (std::numeric_limits<size_t>::max() >> 1)) break;
        cap <<= 1;
    }
    return cap;
}

// ---------------------------------------------------------------------------
// Finite Field Arithmetic (F_4 and F_9) & Syndrome Types
// ---------------------------------------------------------------------------

static constexpr uint8_t kF4Mul[4][4] = {
    {0, 0, 0, 0},
    {0, 1, 2, 3},
    {0, 2, 3, 1},
    {0, 3, 1, 2},
};

static inline uint8_t f9_mul(uint8_t x, uint8_t y) {
    int a = x % 3;
    int b = x / 3;
    int c = y % 3;
    int d = y / 3;
    int re = (a * c + 2 * b * d) % 3;
    int im = (a * d + b * c) % 3;
    return static_cast<uint8_t>(re + 3 * im);
}

// 64-lane branchless bit-sliced SWAR F_3 vector (holds up to 32 F_9 coords = 64 trits).
// Encoding per trit: 0 -> (0,0), 1 -> (1,0), 2 -> (0,1).
struct F3Vec {
    uint64_t lo = 0ULL;
    uint64_t hi = 0ULL;

    inline bool is_zero() const { return (lo | hi) == 0ULL; }
    inline bool operator==(const F3Vec& o) const { return lo == o.lo && hi == o.hi; }
    inline F3Vec neg() const { return F3Vec{hi, lo}; }
    inline F3Vec operator+(const F3Vec& b) const {
        uint64_t az = ~(lo | hi);
        uint64_t bz = ~(b.lo | b.hi);
        return F3Vec{
            (lo & bz) | (az & b.lo) | (hi & b.hi),
            (hi & bz) | (az & b.hi) | (lo & b.lo),
        };
    }
    inline F3Vec operator-(const F3Vec& b) const {
        return (*this) + b.neg();
    }
};

// ---------------------------------------------------------------------------
// Open-Addressed Hash Sets (Explicit has_zero Flag; 0 = Empty Slot Sentinel)
// ---------------------------------------------------------------------------

struct HashSetU64 {
    std::vector<uint64_t> slots;
    size_t mask = 0;
    bool has_zero = false;

    void init(uint64_t expected_entries) {
        size_t cap = choose_table_cap(expected_entries);
        slots.assign(cap, 0ULL);
        mask = cap - 1;
        has_zero = false;
    }

    inline void insert(uint64_t k) {
        if (k == 0ULL) {
            has_zero = true;
            return;
        }
        size_t idx = static_cast<size_t>(splitmix64(k)) & mask;
        while (true) {
            uint64_t cur = slots[idx];
            if (cur == 0ULL) {
                slots[idx] = k;
                return;
            }
            if (cur == k) return;
            idx = (idx + 1) & mask;
        }
    }

    inline bool contains(uint64_t k) const {
        if (k == 0ULL) return has_zero;
        size_t idx = static_cast<size_t>(splitmix64(k)) & mask;
        while (true) {
            uint64_t cur = slots[idx];
            if (cur == 0ULL) return false;
            if (cur == k) return true;
            idx = (idx + 1) & mask;
        }
    }
};

struct HashSetF3 {
    struct Slot {
        uint64_t lo;
        uint64_t hi;
    };
    std::vector<Slot> slots;
    size_t mask = 0;
    bool has_zero = false;

    void init(uint64_t expected_entries) {
        size_t cap = choose_table_cap(expected_entries);
        slots.assign(cap, Slot{0ULL, 0ULL});
        mask = cap - 1;
        has_zero = false;
    }

    static inline uint64_t hkey(const F3Vec& v) {
        return splitmix64(v.lo ^ splitmix64(v.hi + 0x517cc1b727220a95ULL));
    }

    inline void insert(const F3Vec& v) {
        if (v.is_zero()) {
            has_zero = true;
            return;
        }
        size_t idx = static_cast<size_t>(hkey(v)) & mask;
        while (true) {
            Slot& cur = slots[idx];
            if ((cur.lo | cur.hi) == 0ULL) {
                cur.lo = v.lo;
                cur.hi = v.hi;
                return;
            }
            if (cur.lo == v.lo && cur.hi == v.hi) return;
            idx = (idx + 1) & mask;
        }
    }

    inline bool contains(const F3Vec& v) const {
        if (v.is_zero()) return has_zero;
        size_t idx = static_cast<size_t>(hkey(v)) & mask;
        while (true) {
            const Slot& cur = slots[idx];
            if ((cur.lo | cur.hi) == 0ULL) return false;
            if (cur.lo == v.lo && cur.hi == v.hi) return true;
            idx = (idx + 1) & mask;
        }
    }
};

// ---------------------------------------------------------------------------
// Shared Budget, Stop Context & Unified Exact MITM Driver
// ---------------------------------------------------------------------------

enum class Status {
    PASS = 0,
    LOW_WEIGHT = 1,
    TABLE_LIMIT = 3,
    OP_LIMIT = 4,
    INCONCLUSIVE = 5,
};

struct RunCtx {
    uint64_t max_ops = kDefaultMaxOps;
    uint64_t flush_step = 4096ULL;
    std::atomic<int> stop_code{0};  // 0=running, 1=low_weight, 4=op_limit
    std::atomic<int> found_wt{0};
    std::atomic<uint64_t> total_ops{0};

    inline bool stopped() const {
        return stop_code.load(std::memory_order_relaxed) != 0;
    }

    inline void signal_low_weight(int wt) {
        int exp = 0;
        if (stop_code.compare_exchange_strong(exp, 1, std::memory_order_relaxed)) {
            found_wt.store(wt, std::memory_order_relaxed);
        }
    }

    inline bool tick(uint64_t& local_ops, uint64_t delta) {
        local_ops += delta;
        if (local_ops >= flush_step) {
            uint64_t tot = total_ops.fetch_add(local_ops, std::memory_order_relaxed) + local_ops;
            local_ops = 0;
            if (stop_code.load(std::memory_order_relaxed) != 0) return false;
            if (tot > max_ops) {
                int exp = 0;
                stop_code.compare_exchange_strong(exp, 4, std::memory_order_relaxed);
                return false;
            }
        }
        return true;
    }

    inline void flush(uint64_t& local_ops) {
        if (local_ops > 0) {
            uint64_t tot = total_ops.fetch_add(local_ops, std::memory_order_relaxed) + local_ops;
            local_ops = 0;
            if (tot > max_ops) {
                int exp = 0;
                stop_code.compare_exchange_strong(exp, 4, std::memory_order_relaxed);
            }
        }
    }
};

struct OpsU64 {
    using Vec = uint64_t;
    using Set = HashSetU64;
    static constexpr int S = 3;
    static inline Vec zero() { return 0ULL; }
    static inline bool is_zero(Vec v) { return v == 0ULL; }
    static inline Vec add(Vec a, Vec b) { return a ^ b; }
    static inline Vec sub(Vec a, Vec b) { return a ^ b; }
    static inline Vec neg(Vec a) { return a; }
};

struct OpsF3 {
    using Vec = F3Vec;
    using Set = HashSetF3;
    static constexpr int S = 8;
    static inline Vec zero() { return F3Vec{0ULL, 0ULL}; }
    static inline bool is_zero(const Vec& v) { return v.is_zero(); }
    static inline Vec add(const Vec& a, const Vec& b) { return a + b; }
    static inline Vec sub(const Vec& a, const Vec& b) { return a - b; }
    static inline Vec neg(const Vec& a) { return a.neg(); }
};

template <typename FieldOps>
static Status run_exact_mitm(
    int n,
    int d_target,
    const std::vector<typename FieldOps::Vec>& col,  // size n * FieldOps::S
    const std::vector<int>& anchors,
    bool all_anchor_scales,  // false for F_4/F_9-linear (scalar=1); true for F_4-additive ({X,Z,Y})
    int n_threads,
    uint64_t max_ops,
    uint64_t max_table,
    uint64_t& out_ops,
    int& out_low_wt,
    uint64_t& out_table_needed,
    std::string& out_inconclusive_reason
) {
    using Vec = typename FieldOps::Vec;
    using Set = typename FieldOps::Set;
    constexpr int S = FieldOps::S;

    const int W = d_target - 1;
    if (W <= 0) {
        out_ops = 0;
        return Status::PASS;
    }

    // Explicit weight-1 check across ALL n columns (and all S choices for additive mode)
    const int w1_scales = all_anchor_scales ? S : 1;
    uint64_t w1_ops = 0;
    for (int j = 0; j < n; ++j) {
        for (int s = 0; s < w1_scales; ++s) {
            ++w1_ops;
            if (FieldOps::is_zero(col[static_cast<size_t>(j * S + s)])) {
                out_ops = w1_ops;
                out_low_wt = 1;
                return Status::LOW_WEIGHT;
            }
        }
    }
    if (w1_ops > max_ops) {
        out_ops = w1_ops;
        return Status::OP_LIMIT;
    }
    if (W == 1) {
        out_ops = w1_ops;
        return Status::PASS;
    }

    RunCtx ctx;
    ctx.max_ops = max_ops;
    ctx.total_ops.store(w1_ops, std::memory_order_relaxed);
    ctx.flush_step = std::min<uint64_t>(4096ULL, std::max<uint64_t>(1ULL, max_ops / 8ULL));

    for (int anchor : anchors) {
        if (ctx.stopped()) break;
        const int start = anchor + 1;
        const int m_cols = n - start;
        if (m_cols <= 0) continue;

        const int M_eff = std::min(W - 1, m_cols);
        const int a = M_eff / 2;
        const int b_wt = M_eff - a;
        if (a > 4 || b_wt > 4) {
            out_ops = ctx.total_ops.load();
            out_inconclusive_reason = "weight_cap_exceeded";
            return Status::INCONCLUSIVE;
        }

        const uint64_t est_table = count_table_entries(m_cols, a, static_cast<uint64_t>(S));
        if (est_table > max_table) {
            out_ops = ctx.total_ops.load();
            out_table_needed = est_table;
            return Status::TABLE_LIMIT;
        }

        std::vector<Vec> targets;
        if (all_anchor_scales) {
            targets.reserve(static_cast<size_t>(S));
            for (int s = 0; s < S; ++s) {
                targets.push_back(FieldOps::neg(col[static_cast<size_t>(anchor * S + s)]));
            }
        } else {
            targets.push_back(FieldOps::neg(col[static_cast<size_t>(anchor * S)]));
        }

        Set table;
        table.init(est_table);
        table.insert(FieldOps::zero());

        // Populate table with ALL free sums of weight 1..a on [start .. n-1]
        uint64_t b_ops = 1ULL;
        if (a >= 1 && !ctx.stopped()) {
            for (int i = start; i < n && !ctx.stopped(); ++i) {
                const size_t bi = static_cast<size_t>(i * S);
                for (int si = 0; si < S; ++si) {
                    const Vec& v1 = col[bi + static_cast<size_t>(si)];
                    if (FieldOps::is_zero(v1)) {
                        ctx.signal_low_weight(1);
                        break;
                    }
                    table.insert(v1);
                }
                ctx.tick(b_ops, static_cast<uint64_t>(S));
            }
        }
        if (a >= 2 && !ctx.stopped()) {
            for (int i = start; i < n && !ctx.stopped(); ++i) {
                const size_t bi = static_cast<size_t>(i * S);
                for (int si = 0; si < S && !ctx.stopped(); ++si) {
                    const Vec v1 = col[bi + static_cast<size_t>(si)];
                    for (int j = i + 1; j < n && !ctx.stopped(); ++j) {
                        const size_t bj = static_cast<size_t>(j * S);
                        for (int sj = 0; sj < S; ++sj) {
                            const Vec v2 = FieldOps::add(v1, col[bj + static_cast<size_t>(sj)]);
                            if (FieldOps::is_zero(v2)) {
                                ctx.signal_low_weight(2);
                                break;
                            }
                            table.insert(v2);
                        }
                        ctx.tick(b_ops, static_cast<uint64_t>(S));
                    }
                }
            }
        }
        if (a >= 3 && !ctx.stopped()) {
            for (int i = start; i < n && !ctx.stopped(); ++i) {
                const size_t bi = static_cast<size_t>(i * S);
                for (int si = 0; si < S && !ctx.stopped(); ++si) {
                    const Vec v1 = col[bi + static_cast<size_t>(si)];
                    for (int j = i + 1; j < n && !ctx.stopped(); ++j) {
                        const size_t bj = static_cast<size_t>(j * S);
                        for (int sj = 0; sj < S && !ctx.stopped(); ++sj) {
                            const Vec v2 = FieldOps::add(v1, col[bj + static_cast<size_t>(sj)]);
                            for (int k = j + 1; k < n && !ctx.stopped(); ++k) {
                                const size_t bk = static_cast<size_t>(k * S);
                                for (int sk = 0; sk < S; ++sk) {
                                    const Vec v3 = FieldOps::add(v2, col[bk + static_cast<size_t>(sk)]);
                                    if (FieldOps::is_zero(v3)) {
                                        ctx.signal_low_weight(3);
                                        break;
                                    }
                                    table.insert(v3);
                                }
                                ctx.tick(b_ops, static_cast<uint64_t>(S));
                            }
                        }
                    }
                }
            }
        }
        if (a >= 4 && !ctx.stopped()) {
            for (int i = start; i < n && !ctx.stopped(); ++i) {
                const size_t bi = static_cast<size_t>(i * S);
                for (int si = 0; si < S && !ctx.stopped(); ++si) {
                    const Vec v1 = col[bi + static_cast<size_t>(si)];
                    for (int j = i + 1; j < n && !ctx.stopped(); ++j) {
                        const size_t bj = static_cast<size_t>(j * S);
                        for (int sj = 0; sj < S && !ctx.stopped(); ++sj) {
                            const Vec v2 = FieldOps::add(v1, col[bj + static_cast<size_t>(sj)]);
                            for (int k = j + 1; k < n && !ctx.stopped(); ++k) {
                                const size_t bk = static_cast<size_t>(k * S);
                                for (int sk = 0; sk < S && !ctx.stopped(); ++sk) {
                                    const Vec v3 = FieldOps::add(v2, col[bk + static_cast<size_t>(sk)]);
                                    for (int l = k + 1; l < n && !ctx.stopped(); ++l) {
                                        const size_t bl = static_cast<size_t>(l * S);
                                        for (int sl = 0; sl < S; ++sl) {
                                            const Vec v4 = FieldOps::add(v3, col[bl + static_cast<size_t>(sl)]);
                                            if (FieldOps::is_zero(v4)) {
                                                ctx.signal_low_weight(4);
                                                break;
                                            }
                                            table.insert(v4);
                                        }
                                        ctx.tick(b_ops, static_cast<uint64_t>(S));
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        ctx.flush(b_ops);
        if (ctx.stopped()) break;

        // Direct table check covers free weight 0..a (total codeword weight 1..a+1)
        for (const Vec& tg : targets) {
            if (table.contains(tg)) {
                ctx.signal_low_weight(1 + a);
                break;
            }
        }
        if (ctx.stopped()) break;

        const size_t n_tg = targets.size();
        const uint64_t leaf_cost = static_cast<uint64_t>(S) * static_cast<uint64_t>(n_tg);

        auto check_vec = [&](const Vec& v) -> bool {
            if (FieldOps::is_zero(v)) {
                ctx.signal_low_weight(b_wt);
                return true;
            }
            for (size_t t = 0; t < n_tg; ++t) {
                if (table.contains(FieldOps::sub(targets[t], v))) {
                    ctx.signal_low_weight(1 + a + b_wt);
                    return true;
                }
            }
            return false;
        };

        // Probe exact weight b_wt on [start .. n-1] across n_threads workers
        if (b_wt == 1) {
            uint64_t l_ops = 0;
            for (int i = start; i < n && !ctx.stopped(); ++i) {
                const size_t bi = static_cast<size_t>(i * S);
                for (int si = 0; si < S; ++si) {
                    if (check_vec(col[bi + static_cast<size_t>(si)])) break;
                }
                ctx.tick(l_ops, leaf_cost);
            }
            ctx.flush(l_ops);
        } else if (b_wt == 2) {
            std::atomic<int> next_i{start};
            const int workers = std::min(n_threads, std::max(1, n - start - 1));
            auto work = [&]() {
                uint64_t l_ops = 0;
                while (!ctx.stopped()) {
                    int i = next_i.fetch_add(1, std::memory_order_relaxed);
                    if (i >= n - 1) break;
                    const size_t bi = static_cast<size_t>(i * S);
                    for (int si = 0; si < S && !ctx.stopped(); ++si) {
                        const Vec v1 = col[bi + static_cast<size_t>(si)];
                        for (int j = i + 1; j < n && !ctx.stopped(); ++j) {
                            const size_t bj = static_cast<size_t>(j * S);
                            for (int sj = 0; sj < S; ++sj) {
                                if (check_vec(FieldOps::add(v1, col[bj + static_cast<size_t>(sj)]))) break;
                            }
                            ctx.tick(l_ops, leaf_cost);
                        }
                    }
                }
                ctx.flush(l_ops);
            };
            if (workers <= 1) {
                work();
            } else {
                std::vector<std::thread> ths;
                ths.reserve(static_cast<size_t>(workers));
                for (int t = 0; t < workers; ++t) ths.emplace_back(work);
                for (auto& th : ths) th.join();
            }
        } else if (b_wt == 3) {
            std::vector<std::pair<int, int>> pairs;
            for (int i = start; i < n - 2; ++i) {
                for (int j = i + 1; j < n - 1; ++j) {
                    pairs.emplace_back(i, j);
                }
            }
            std::atomic<size_t> next_p{0};
            const int workers = std::min<int>(n_threads, static_cast<int>(pairs.size()));
            auto work = [&]() {
                uint64_t l_ops = 0;
                while (!ctx.stopped()) {
                    size_t pid = next_p.fetch_add(1, std::memory_order_relaxed);
                    if (pid >= pairs.size()) break;
                    const int i = pairs[pid].first;
                    const int j = pairs[pid].second;
                    const size_t bi = static_cast<size_t>(i * S);
                    const size_t bj = static_cast<size_t>(j * S);
                    for (int si = 0; si < S && !ctx.stopped(); ++si) {
                        const Vec v1 = col[bi + static_cast<size_t>(si)];
                        for (int sj = 0; sj < S && !ctx.stopped(); ++sj) {
                            const Vec v2 = FieldOps::add(v1, col[bj + static_cast<size_t>(sj)]);
                            for (int k = j + 1; k < n && !ctx.stopped(); ++k) {
                                const size_t bk = static_cast<size_t>(k * S);
                                for (int sk = 0; sk < S; ++sk) {
                                    if (check_vec(FieldOps::add(v2, col[bk + static_cast<size_t>(sk)]))) break;
                                }
                                ctx.tick(l_ops, leaf_cost);
                            }
                        }
                    }
                }
                ctx.flush(l_ops);
            };
            if (workers <= 1) {
                work();
            } else {
                std::vector<std::thread> ths;
                ths.reserve(static_cast<size_t>(workers));
                for (int t = 0; t < workers; ++t) ths.emplace_back(work);
                for (auto& th : ths) th.join();
            }
        } else {  // b_wt == 4
            std::vector<std::pair<int, int>> pairs;
            for (int i = start; i < n - 3; ++i) {
                for (int j = i + 1; j < n - 2; ++j) {
                    pairs.emplace_back(i, j);
                }
            }
            std::atomic<size_t> next_p{0};
            const int workers = std::min<int>(n_threads, static_cast<int>(pairs.size()));
            auto work = [&]() {
                uint64_t l_ops = 0;
                while (!ctx.stopped()) {
                    size_t pid = next_p.fetch_add(1, std::memory_order_relaxed);
                    if (pid >= pairs.size()) break;
                    const int i = pairs[pid].first;
                    const int j = pairs[pid].second;
                    const size_t bi = static_cast<size_t>(i * S);
                    const size_t bj = static_cast<size_t>(j * S);
                    for (int si = 0; si < S && !ctx.stopped(); ++si) {
                        const Vec v1 = col[bi + static_cast<size_t>(si)];
                        for (int sj = 0; sj < S && !ctx.stopped(); ++sj) {
                            const Vec v2 = FieldOps::add(v1, col[bj + static_cast<size_t>(sj)]);
                            for (int k = j + 1; k < n - 1 && !ctx.stopped(); ++k) {
                                const size_t bk = static_cast<size_t>(k * S);
                                for (int sk = 0; sk < S && !ctx.stopped(); ++sk) {
                                    const Vec v3 = FieldOps::add(v2, col[bk + static_cast<size_t>(sk)]);
                                    for (int l = k + 1; l < n && !ctx.stopped(); ++l) {
                                        const size_t bl = static_cast<size_t>(l * S);
                                        for (int sl = 0; sl < S; ++sl) {
                                            if (check_vec(FieldOps::add(v3, col[bl + static_cast<size_t>(sl)]))) break;
                                        }
                                        ctx.tick(l_ops, leaf_cost);
                                    }
                                }
                            }
                        }
                    }
                }
                ctx.flush(l_ops);
            };
            if (workers <= 1) {
                work();
            } else {
                std::vector<std::thread> ths;
                ths.reserve(static_cast<size_t>(workers));
                for (int t = 0; t < workers; ++t) ths.emplace_back(work);
                for (auto& th : ths) th.join();
            }
        }
    }

    out_ops = ctx.total_ops.load();
    int sc = ctx.stop_code.load();
    if (sc == 1) {
        out_low_wt = ctx.found_wt.load();
        return Status::LOW_WEIGHT;
    }
    if (sc == 4 || out_ops > max_ops) {
        return Status::OP_LIMIT;
    }
    return Status::PASS;
}

}  // namespace

int main(int argc, char** argv) {
    int n_threads = 2;
    uint64_t max_ops = kDefaultMaxOps;
    uint64_t max_table = kDefaultMaxTable;

    for (int i = 1; i < argc; ++i) {
        std::string arg = argv[i];
        if (arg == "--threads") {
            if (i + 1 >= argc) {
                std::cout << "FAIL INVALID missing_threads_value\n";
                return 2;
            }
            if (!parse_int_strict(argv[++i], n_threads) || n_threads < 1 || n_threads > 6) {
                std::cout << "FAIL INVALID bad_threads\n";
                return 2;
            }
        } else if (arg == "--max-ops") {
            if (i + 1 >= argc) {
                std::cout << "FAIL INVALID missing_max_ops_value\n";
                return 2;
            }
            if (!parse_u64_dec_strict(argv[++i], max_ops) || max_ops == 0) {
                std::cout << "FAIL INVALID bad_max_ops\n";
                return 2;
            }
        } else if (arg == "--max-table") {
            if (i + 1 >= argc) {
                std::cout << "FAIL INVALID missing_max_table_value\n";
                return 2;
            }
            if (!parse_u64_dec_strict(argv[++i], max_table) || max_table == 0) {
                std::cout << "FAIL INVALID bad_max_table\n";
                return 2;
            }
        } else {
            std::cout << "FAIL INVALID unknown_arg\n";
            return 2;
        }
    }

    std::string magic;
    if (!(std::cin >> magic)) {
        std::cout << "FAIL INVALID empty_input\n";
        return 2;
    }

    uint64_t ops = 0;
    int low_wt = 0;
    uint64_t table_needed = 0;
    std::string inc_reason;
    Status st = Status::PASS;

    int out_n = 0, out_m = 0, out_B = 0, out_mblk = 0, out_d = 0;
    std::string mode_label;

    if (magic == "W14_F4_QT") {
        mode_label = "f4_qt";
        std::string sn, sm, sB, smb, sd;
        if (!(std::cin >> sn >> sm >> sB >> smb >> sd) ||
            !parse_int_strict(sn, out_n) || !parse_int_strict(sm, out_m) ||
            !parse_int_strict(sB, out_B) || !parse_int_strict(smb, out_mblk) ||
            !parse_int_strict(sd, out_d)) {
            std::cout << "FAIL INVALID bad_f4_qt_header\n";
            return 2;
        }
        if (out_n < 2 || out_n > 256 || out_m < 1 || out_m > 32 ||
            out_B < 1 || out_B > out_n || out_mblk < 2 || out_mblk > out_n ||
            static_cast<int64_t>(out_B) * static_cast<int64_t>(out_mblk) > out_n ||
            (out_n - static_cast<int64_t>(out_B) * static_cast<int64_t>(out_mblk)) > 1 ||
            out_d < 1 || out_d > out_n + 1) {
            std::cout << "FAIL INVALID f4_qt_bounds\n";
            return 2;
        }
        std::vector<uint8_t> H(static_cast<size_t>(out_m * out_n), 0);
        for (int idx = 0; idx < out_m * out_n; ++idx) {
            std::string tok;
            int val = -1;
            if (!(std::cin >> tok) || !parse_int_strict(tok, val) || val < 0 || val > 3) {
                std::cout << "FAIL INVALID bad_f4_entry\n";
                return 2;
            }
            H[static_cast<size_t>(idx)] = static_cast<uint8_t>(val);
        }
        std::string extra;
        if (std::cin >> extra) {
            std::cout << "FAIL INVALID trailing_tokens\n";
            return 2;
        }
        std::vector<uint64_t> col(static_cast<size_t>(out_n * 3), 0ULL);
        for (int j = 0; j < out_n; ++j) {
            for (uint8_t s = 1; s <= 3; ++s) {
                uint64_t v = 0ULL;
                for (int r = 0; r < out_m; ++r) {
                    uint8_t prod = kF4Mul[H[static_cast<size_t>(r * out_n + j)]][s];
                    v |= (static_cast<uint64_t>(prod) << (2 * r));
                }
                col[static_cast<size_t>(j * 3 + (s - 1))] = v;
            }
        }
        std::vector<int> anchors;
        for (int b = 0; b < out_B; ++b) anchors.push_back(b * out_mblk);
        for (int j = out_B * out_mblk; j < out_n; ++j) anchors.push_back(j);

        st = run_exact_mitm<OpsU64>(
            out_n, out_d, col, anchors, false,
            n_threads, max_ops, max_table, ops, low_wt, table_needed, inc_reason
        );
    } else if (magic == "W14_F4_ADD") {
        mode_label = "f4_add";
        std::string sn, sr, sd;
        if (!(std::cin >> sn >> sr >> sd) ||
            !parse_int_strict(sn, out_n) || !parse_int_strict(sr, out_m) ||
            !parse_int_strict(sd, out_d)) {
            std::cout << "FAIL INVALID bad_f4_add_header\n";
            return 2;
        }
        if (out_n < 3 || out_n > 256 || out_m < 1 || out_m > 64 || out_d < 1 || out_d > out_n + 1) {
            std::cout << "FAIL INVALID f4_add_bounds\n";
            return 2;
        }
        out_B = 1;
        out_mblk = out_n;
        const uint64_t rmask = (out_m == 64) ? ~0ULL : ((1ULL << out_m) - 1ULL);
        std::vector<uint64_t> sx(static_cast<size_t>(out_n), 0ULL);
        std::vector<uint64_t> sz(static_cast<size_t>(out_n), 0ULL);
        for (int j = 0; j < out_n; ++j) {
            std::string tok;
            uint64_t v = 0ULL;
            if (!(std::cin >> tok) || !parse_u64_hex_strict(tok, v) || (v & ~rmask) != 0ULL) {
                std::cout << "FAIL INVALID bad_sx_entry\n";
                return 2;
            }
            sx[static_cast<size_t>(j)] = v;
        }
        for (int j = 0; j < out_n; ++j) {
            std::string tok;
            uint64_t v = 0ULL;
            if (!(std::cin >> tok) || !parse_u64_hex_strict(tok, v) || (v & ~rmask) != 0ULL) {
                std::cout << "FAIL INVALID bad_sz_entry\n";
                return 2;
            }
            sz[static_cast<size_t>(j)] = v;
        }
        std::string extra;
        if (std::cin >> extra) {
            std::cout << "FAIL INVALID trailing_tokens\n";
            return 2;
        }
        std::vector<uint64_t> col(static_cast<size_t>(out_n * 3), 0ULL);
        for (int j = 0; j < out_n; ++j) {
            col[static_cast<size_t>(j * 3 + 0)] = sx[static_cast<size_t>(j)];
            col[static_cast<size_t>(j * 3 + 1)] = sz[static_cast<size_t>(j)];
            col[static_cast<size_t>(j * 3 + 2)] = sx[static_cast<size_t>(j)] ^ sz[static_cast<size_t>(j)];
        }
        std::vector<int> anchors = {0};
        st = run_exact_mitm<OpsU64>(
            out_n, out_d, col, anchors, true,
            n_threads, max_ops, max_table, ops, low_wt, table_needed, inc_reason
        );
    } else if (magic == "W14_F9_QT") {
        mode_label = "f9_qt";
        std::string sn, sm, sB, smb, sd;
        if (!(std::cin >> sn >> sm >> sB >> smb >> sd) ||
            !parse_int_strict(sn, out_n) || !parse_int_strict(sm, out_m) ||
            !parse_int_strict(sB, out_B) || !parse_int_strict(smb, out_mblk) ||
            !parse_int_strict(sd, out_d)) {
            std::cout << "FAIL INVALID bad_f9_qt_header\n";
            return 2;
        }
        if (out_n < 2 || out_n > 180 || out_m < 1 || out_m > 32 ||
            out_B < 1 || out_B > out_n || out_mblk < 2 || out_mblk > out_n ||
            static_cast<int64_t>(out_B) * static_cast<int64_t>(out_mblk) > out_n ||
            (out_n - static_cast<int64_t>(out_B) * static_cast<int64_t>(out_mblk)) > 1 ||
            out_d < 1 || out_d > out_n + 1) {
            std::cout << "FAIL INVALID f9_qt_bounds\n";
            return 2;
        }
        std::vector<uint8_t> H(static_cast<size_t>(out_m * out_n), 0);
        for (int idx = 0; idx < out_m * out_n; ++idx) {
            std::string tok;
            int val = -1;
            if (!(std::cin >> tok) || !parse_int_strict(tok, val) || val < 0 || val > 8) {
                std::cout << "FAIL INVALID bad_f9_entry\n";
                return 2;
            }
            H[static_cast<size_t>(idx)] = static_cast<uint8_t>(val);
        }
        std::string extra;
        if (std::cin >> extra) {
            std::cout << "FAIL INVALID trailing_tokens\n";
            return 2;
        }
        std::vector<F3Vec> col(static_cast<size_t>(out_n * 8));
        for (int j = 0; j < out_n; ++j) {
            for (uint8_t s = 1; s <= 8; ++s) {
                F3Vec v{0ULL, 0ULL};
                for (int r = 0; r < out_m; ++r) {
                    uint8_t prod = f9_mul(H[static_cast<size_t>(r * out_n + j)], s);
                    int a_trit = prod % 3;
                    int b_trit = prod / 3;
                    int b0 = 2 * r;
                    int b1 = 2 * r + 1;
                    if (a_trit == 1) v.lo |= (1ULL << b0);
                    else if (a_trit == 2) v.hi |= (1ULL << b0);
                    if (b_trit == 1) v.lo |= (1ULL << b1);
                    else if (b_trit == 2) v.hi |= (1ULL << b1);
                }
                col[static_cast<size_t>(j * 8 + (s - 1))] = v;
            }
        }
        std::vector<int> anchors;
        for (int b = 0; b < out_B; ++b) anchors.push_back(b * out_mblk);
        for (int j = out_B * out_mblk; j < out_n; ++j) anchors.push_back(j);

        st = run_exact_mitm<OpsF3>(
            out_n, out_d, col, anchors, false,
            n_threads, max_ops, max_table, ops, low_wt, table_needed, inc_reason
        );
    } else {
        std::cout << "FAIL INVALID bad_magic\n";
        return 2;
    }

    if (st == Status::PASS) {
        std::cout << "PASS W14_MITM mode=" << mode_label
                  << " n=" << out_n
                  << " m=" << out_m
                  << " B=" << out_B
                  << " m_blk=" << out_mblk
                  << " d=" << out_d
                  << " ops=" << ops << "\n";
        return 0;
    }
    if (st == Status::LOW_WEIGHT) {
        std::cout << "FAIL LOW_WEIGHT wt=" << low_wt << "\n";
        return 1;
    }
    if (st == Status::TABLE_LIMIT) {
        std::cout << "FAIL TABLE_LIMIT needed=" << table_needed << " limit=" << max_table << "\n";
        return 3;
    }
    if (st == Status::OP_LIMIT) {
        std::cout << "FAIL OP_LIMIT ops=" << ops << " limit=" << max_ops << "\n";
        return 4;
    }
    std::cout << "FAIL INCONCLUSIVE " << inc_reason << "\n";
    return 5;
}
