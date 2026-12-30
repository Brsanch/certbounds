// Independent Multi-Core C++17 Exact Syndrome-MITM Verifier for Wave 12
// F_4-Hermitian Cyclic, Constacyclic & Construction-X Quantum Codes.
//
// Zero external dependencies (pure C++17 stdlib + pthreads). Zero shared source
// with the hunter. Fail-closed on invalid parameters, non-divisor g(x),
// table-limit overflow (FAIL TABLE_LIMIT), op-limit overflow (FAIL OP_LIMIT),
// or any nonzero codeword of weight <= d_target - 1 (FAIL LOW_WEIGHT).
//
// Mathematical basis:
//   Let n be odd (5 <= n <= 255), lam in F_4^* = {1, 2=w, 3=w^2}, and g(x) in F_4[x]
//   be monic of degree r (1 <= r <= 64, r < n) with g(0) != 0 and g(x) | (x^n - lam).
//   A vector c = (c_0, ..., c_{n-1}) in F_4^n belongs to C(g) iff
//       sum_{j=0}^{n-1} c_j * h_j = 0  in F_4[x]/(g(x)) ~= F_4^r,
//   where h_j = x^j mod g(x).
//   Every codeword c in C(g) of weight w >= 2 transforms under:
//     (1) lam-constacyclic shift x^s * c(x) mod (x^n - lam) (shifts support by +s mod n),
//     (2) F_4-Frobenius c(x)^4 mod (x^n - lam) (maps support j -> 4j mod n, valid because
//         c_j^4 = c_j, g(x) | c(x)^4, g(x) | (x^n - lam), and gcd(4, n) = 1),
//     (3) nonzero F_4^* scalar multiplication (normalizes c'[0] = 1).
//   Partitioning {1..n-1} into <4>-orbits O_0, ..., O_{M-1} with representatives r_i = min(O_i),
//   choosing the ordered pair (u, v) in supp(c) minimizing orb((v - u) mod n) = i gives c' in C(g)
//   with c'[0] = 1, c'[r_i] = alpha in {1,2,3}, and all remaining w - 2 <= d_target - 3 positions
//   lying in pool(i) = { j in {1..n-1}\{r_i} : orb(j), orb(-j), orb(j-r_i), orb(r_i-j) >= i }.
//   Full-pool MITM with L_max + R_max = min(d_target - 3, |pool(i)|) has zero false negatives
//   and zero false positives (any collision produces a nonzero codeword with c'[0]=1, c'[r_i]=alpha
//   and total weight <= 2 + L_max + R_max <= d_target - 1).
//
// CLI:
//   f4_cyclic_mitm_verifier [--threads T] [--max-ops M] [--max-table K]
//
// Stdin:
//   W12_MITM <n> <lam> <r> <d_target>
//   <g_0> <g_1> ... <g_r>
//
// Stdout / Exit codes:
//   0: PASS W12_MITM n=<n> r=<r> lam=<lam> d=<d> ops=<ops>
//   1: FAIL LOW_WEIGHT wt=<w>
//   2: FAIL INVALID <reason>
//   3: FAIL TABLE_LIMIT needed=<need> limit=<limit>
//   4: FAIL OP_LIMIT ops=<ops> limit=<limit>

#include <algorithm>
#include <array>
#include <atomic>
#include <cerrno>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <numeric>
#include <sstream>
#include <string>
#include <thread>
#include <vector>

namespace {

// ---------------------------------------------------------------------------
// Strict CLI & Arithmetic Helpers
// ---------------------------------------------------------------------------

static constexpr uint64_t kDefaultMaxOps = 20000000000ULL;
static constexpr uint64_t kDefaultMaxTable = 60000000ULL;
static constexpr uint64_t kU64Max = std::numeric_limits<uint64_t>::max();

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

static inline uint64_t sat_add(uint64_t a, uint64_t b) {
    return (a > kU64Max - b) ? kU64Max : (a + b);
}

static inline uint64_t sat_mul(uint64_t a, uint64_t b) {
    if (a == 0 || b == 0) return 0;
    if (a > kU64Max / b) return kU64Max;
    return a * b;
}

// Compute sum_{s=1}^{k} C(P, s) * 3^s (saturating at UINT64_MAX).
static uint64_t count_nonempty_combos(int P, int k) {
    if (k <= 0 || P <= 0) return 0;
    if (k > P) k = P;
    uint64_t total = 0;
    uint64_t comb = 1;
    uint64_t pow3 = 1;
    for (int s = 1; s <= k; ++s) {
        // comb = comb * (P - s + 1) / s safely using gcd reduction
        uint64_t num = static_cast<uint64_t>(P - s + 1);
        uint64_t den = static_cast<uint64_t>(s);
        uint64_t g = std::gcd(comb, den);
        comb /= g;
        den /= g;
        num /= den;
        comb = sat_mul(comb, num);
        pow3 = sat_mul(pow3, 3ULL);
        total = sat_add(total, sat_mul(comb, pow3));
    }
    return total;
}

// ---------------------------------------------------------------------------
// F_4 Arithmetic & Bit-Sliced U128 Syndrome (r <= 64)
// ---------------------------------------------------------------------------

static constexpr uint8_t kF4Mul[4][4] = {
    {0, 0, 0, 0},
    {0, 1, 2, 3},
    {0, 2, 3, 1},
    {0, 3, 1, 2},
};

struct U128 {
    uint64_t lo;
    uint64_t hi;

    inline bool is_zero() const { return (lo | hi) == 0ULL; }
    inline bool operator==(const U128& o) const { return lo == o.lo && hi == o.hi; }
    inline bool operator!=(const U128& o) const { return lo != o.lo || hi != o.hi; }
    inline U128 operator^(const U128& o) const { return U128{lo ^ o.lo, hi ^ o.hi}; }
};

static inline U128 f4_scale_u128(const U128& v, uint8_t c) {
    if (c == 0) return U128{0ULL, 0ULL};
    if (c == 1) return v;
    if (c == 2) return U128{v.hi, v.lo ^ v.hi};
    return U128{v.lo ^ v.hi, v.lo};
}

static inline uint64_t pack_u64(const U128& v) {
    // Exact lossless packing when r <= 32 (upper 32 bits of lo and hi are 0).
    return v.lo | (v.hi << 32);
}

// Polynomial divisibility check in F_4[x]: returns true iff g(x) | (x^n - lam).
static bool verify_g_divides_xn_minus_lam(int n, int lam, int r, const std::vector<uint8_t>& g) {
    // Compute x^n mod g(x) via binary exponentiation (or direct degree-n shift since n <= 255).
    std::vector<uint8_t> cur(static_cast<size_t>(r), 0);
    cur[0] = 1;  // x^0 mod g
    for (int step = 0; step < n; ++step) {
        uint8_t top = cur[static_cast<size_t>(r - 1)];
        for (int i = r - 1; i >= 1; --i) {
            cur[static_cast<size_t>(i)] = cur[static_cast<size_t>(i - 1)];
        }
        cur[0] = 0;
        if (top != 0) {
            for (int i = 0; i < r; ++i) {
                uint8_t gi = g[static_cast<size_t>(i)];
                if (gi != 0) {
                    cur[static_cast<size_t>(i)] ^= kF4Mul[top][gi];
                }
            }
        }
    }
    // x^n - lam == x^n + lam == 0 mod g  <=>  cur[0] == lam and cur[1..r-1] == 0
    if (cur[0] != static_cast<uint8_t>(lam)) return false;
    for (int i = 1; i < r; ++i) {
        if (cur[static_cast<size_t>(i)] != 0) return false;
    }
    return true;
}

// Compute h[j] = x^j mod g(x) for j = 0..n-1 as bit-sliced U128.
static std::vector<U128> build_syndrome_columns(int n, int r, const std::vector<uint8_t>& g) {
    U128 g_low{0ULL, 0ULL};
    for (int i = 0; i < r; ++i) {
        if (g[static_cast<size_t>(i)] & 1U) g_low.lo |= (1ULL << i);
        if (g[static_cast<size_t>(i)] & 2U) g_low.hi |= (1ULL << i);
    }
    const uint64_t mask = (r == 64) ? ~0ULL : ((1ULL << r) - 1ULL);
    const U128 g_s[4] = {
        U128{0ULL, 0ULL},
        g_low,
        f4_scale_u128(g_low, 2),
        f4_scale_u128(g_low, 3),
    };

    std::vector<U128> h(static_cast<size_t>(n), U128{0ULL, 0ULL});
    U128 cur{1ULL, 0ULL};  // x^0 = 1
    for (int j = 0; j < n; ++j) {
        h[static_cast<size_t>(j)] = cur;
        uint8_t top = static_cast<uint8_t>(
            (((cur.lo >> (r - 1)) & 1ULL) | (((cur.hi >> (r - 1)) & 1ULL) << 1))
        );
        U128 nxt{(cur.lo << 1) & mask, (cur.hi << 1) & mask};
        if (top != 0) {
            nxt = nxt ^ g_s[top];
        }
        cur = nxt;
    }
    return h;
}

// ---------------------------------------------------------------------------
// Open-Addressed Hash Sets (Zero = Empty Sentinel; Never Inserts Zero)
// ---------------------------------------------------------------------------

static inline uint64_t splitmix64(uint64_t x) {
    x += 0x9e3779b97f4a7c15ULL;
    x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
    x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL;
    return x ^ (x >> 31);
}

static size_t choose_table_cap(uint64_t expected_entries) {
    // Load factor <= ~0.70 (minimum 64 slots)
    uint64_t min_slots = sat_add(sat_mul(expected_entries, 100ULL) / 70ULL, 16ULL);
    size_t cap = 64;
    while (static_cast<uint64_t>(cap) < min_slots) {
        if (cap > (std::numeric_limits<size_t>::max() >> 1)) break;
        cap <<= 1;
    }
    return cap;
}

struct HashSet64 {
    std::vector<uint64_t> slots;
    size_t mask = 0;
    uint64_t count = 0;

    void init(uint64_t expected_entries) {
        size_t cap = choose_table_cap(expected_entries);
        slots.assign(cap, 0ULL);
        mask = cap - 1;
        count = 0;
    }

    inline void insert(uint64_t key) {
        // key MUST be nonzero
        size_t idx = static_cast<size_t>(splitmix64(key)) & mask;
        while (true) {
            uint64_t cur = slots[idx];
            if (cur == 0ULL) {
                slots[idx] = key;
                ++count;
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
    std::vector<U128> slots;
    size_t mask = 0;
    uint64_t count = 0;

    void init(uint64_t expected_entries) {
        size_t cap = choose_table_cap(expected_entries);
        slots.assign(cap, U128{0ULL, 0ULL});
        mask = cap - 1;
        count = 0;
    }

    static inline uint64_t hash128(const U128& k) {
        return splitmix64(k.lo ^ splitmix64(k.hi + 0x517cc1b727220a95ULL));
    }

    inline void insert(const U128& key) {
        size_t idx = static_cast<size_t>(hash128(key)) & mask;
        while (true) {
            const U128& cur = slots[idx];
            if (cur.is_zero()) {
                slots[idx] = key;
                ++count;
                return;
            }
            if (cur == key) return;
            idx = (idx + 1) & mask;
        }
    }

    inline bool contains(const U128& key) const {
        size_t idx = static_cast<size_t>(hash128(key)) & mask;
        while (true) {
            const U128& cur = slots[idx];
            if (cur.is_zero()) return false;
            if (cur == key) return true;
            idx = (idx + 1) & mask;
        }
    }
};

// ---------------------------------------------------------------------------
// Shared Budget & Stop Context
// ---------------------------------------------------------------------------

enum class Status {
    PASS = 0,
    LOW_WEIGHT = 1,
    TABLE_LIMIT = 3,
    OP_LIMIT = 4,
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

// ---------------------------------------------------------------------------
// Templated Exact Full-Pool MITM (64-bit Fast Path for r<=32, U128 for r<=64)
// ---------------------------------------------------------------------------

template <typename KeyT>
struct KeyOps;

template <>
struct KeyOps<uint64_t> {
    using Set = HashSet64;
    static inline uint64_t zero() { return 0ULL; }
    static inline bool is_zero(uint64_t k) { return k == 0ULL; }
    static inline uint64_t xors(uint64_t a, uint64_t b) { return a ^ b; }
    static inline bool eq(uint64_t a, uint64_t b) { return a == b; }
    static inline uint64_t from_u128(const U128& v) { return pack_u64(v); }
};

template <>
struct KeyOps<U128> {
    using Set = HashSet128;
    static inline U128 zero() { return U128{0ULL, 0ULL}; }
    static inline bool is_zero(const U128& k) { return k.is_zero(); }
    static inline U128 xors(const U128& a, const U128& b) { return a ^ b; }
    static inline bool eq(const U128& a, const U128& b) { return a == b; }
    static inline U128 from_u128(const U128& v) { return v; }
};

template <typename KeyT>
struct OrbitMitm {
    using Ops = KeyOps<KeyT>;
    using Set = typename Ops::Set;

    int P = 0;
    int L_max = 0;
    int R_max = 0;
    bool fold_targets = false;
    std::array<KeyT, 3> targets{};
    std::vector<std::array<KeyT, 4>> col{};  // col[idx][1..3] for idx in 0..P-1
    Set hset;
    RunCtx* ctx = nullptr;

    void build_dfs(int start, int depth, int target_w, KeyT acc, uint64_t& local_ops) {
        if (ctx->stopped()) return;
        if (depth == target_w) {
            if (Ops::is_zero(acc)) {
                ctx->signal_low_weight(depth);
                return;
            }
            if (fold_targets) {
                for (int a = 0; a < 3; ++a) {
                    KeyT v = Ops::xors(acc, targets[a]);
                    if (Ops::is_zero(v)) {
                        ctx->signal_low_weight(2 + depth);
                        return;
                    }
                    hset.insert(v);
                }
                ctx->tick(local_ops, 3ULL);
            } else {
                for (int a = 0; a < 3; ++a) {
                    if (Ops::eq(acc, targets[a])) {
                        ctx->signal_low_weight(2 + depth);
                        return;
                    }
                }
                hset.insert(acc);
                ctx->tick(local_ops, 1ULL);
            }
            return;
        }
        const int rem = target_w - depth;
        const int limit = P - rem;
        for (int idx = start; idx <= limit; ++idx) {
            if (ctx->stopped()) return;
            const auto& c = col[static_cast<size_t>(idx)];
            build_dfs(idx + 1, depth + 1, target_w, Ops::xors(acc, c[1]), local_ops);
            if (ctx->stopped()) return;
            build_dfs(idx + 1, depth + 1, target_w, Ops::xors(acc, c[2]), local_ops);
            if (ctx->stopped()) return;
            build_dfs(idx + 1, depth + 1, target_w, Ops::xors(acc, c[3]), local_ops);
        }
    }

    inline void check_right_leaf(const KeyT& acc, int depth, uint64_t& local_ops) const {
        if (Ops::is_zero(acc)) {
            ctx->signal_low_weight(depth);
            return;
        }
        if (fold_targets) {
            if (hset.contains(acc)) {
                ctx->signal_low_weight(2 + L_max + depth);
                return;
            }
            ctx->tick(local_ops, 1ULL);
        } else {
            for (int a = 0; a < 3; ++a) {
                KeyT q = Ops::xors(acc, targets[a]);
                if (Ops::is_zero(q)) {
                    ctx->signal_low_weight(2 + depth);
                    return;
                }
                if (hset.contains(q)) {
                    ctx->signal_low_weight(2 + L_max + depth);
                    return;
                }
            }
            ctx->tick(local_ops, 3ULL);
        }
    }

    void stream_dfs(int start, int depth, int target_w, KeyT acc, uint64_t& local_ops) const {
        if (ctx->stopped()) return;
        const int rem = target_w - depth;
        if (rem == 1) {
            for (int idx = start; idx < P; ++idx) {
                const auto& c = col[static_cast<size_t>(idx)];
                check_right_leaf(Ops::xors(acc, c[1]), target_w, local_ops);
                check_right_leaf(Ops::xors(acc, c[2]), target_w, local_ops);
                check_right_leaf(Ops::xors(acc, c[3]), target_w, local_ops);
                if (ctx->stopped()) return;
            }
            return;
        }
        const int limit = P - rem;
        for (int idx = start; idx <= limit; ++idx) {
            if (ctx->stopped()) return;
            const auto& c = col[static_cast<size_t>(idx)];
            stream_dfs(idx + 1, depth + 1, target_w, Ops::xors(acc, c[1]), local_ops);
            if (ctx->stopped()) return;
            stream_dfs(idx + 1, depth + 1, target_w, Ops::xors(acc, c[2]), local_ops);
            if (ctx->stopped()) return;
            stream_dfs(idx + 1, depth + 1, target_w, Ops::xors(acc, c[3]), local_ops);
        }
    }

    struct StreamTask {
        int start;
        int depth;
        int target_w;
        KeyT acc;
    };

    void run(int n_threads) {
        // 1. Build left table (single-threaded; fail-closed on LOW_WEIGHT or OP_LIMIT)
        uint64_t local_ops = 0;
        if (fold_targets) {
            // Insert s_L = 0 shifted targets (already guaranteed nonzero by weight-2 precheck)
            for (int a = 0; a < 3; ++a) {
                hset.insert(targets[a]);
            }
            ctx->tick(local_ops, 3ULL);
        }
        for (int w = 1; w <= L_max && !ctx->stopped(); ++w) {
            build_dfs(0, 0, w, Ops::zero(), local_ops);
        }
        ctx->flush(local_ops);
        if (ctx->stopped()) return;

        // 2. Stream right side (multi-threaded work queue for R_max >= 2 and n_threads > 1)
        if (n_threads <= 1 || R_max <= 1 || P < 6) {
            uint64_t ops_r = 0;
            for (int w = 1; w <= R_max && !ctx->stopped(); ++w) {
                stream_dfs(0, 0, w, Ops::zero(), ops_r);
            }
            ctx->flush(ops_r);
            return;
        }

        // First handle small weights w = 1 (and w = 2 if R_max >= 4) directly,
        // and split dominant weights across threads cleanly.
        std::vector<StreamTask> tasks;
        uint64_t small_ops = 0;
        for (int w = 1; w <= R_max && !ctx->stopped(); ++w) {
            if (w == 1) {
                stream_dfs(0, 0, 1, Ops::zero(), small_ops);
                continue;
            }
            if (w >= 3 && P >= 12) {
                // Split by first 2 positions for ultra-smooth multi-core load balance
                for (int i0 = 0; i0 <= P - w; ++i0) {
                    const auto& c0 = col[static_cast<size_t>(i0)];
                    for (int a0 = 1; a0 <= 3; ++a0) {
                        for (int i1 = i0 + 1; i1 <= P - w + 1; ++i1) {
                            const auto& c1 = col[static_cast<size_t>(i1)];
                            for (int a1 = 1; a1 <= 3; ++a1) {
                                tasks.push_back(StreamTask{i1 + 1, 2, w, Ops::xors(c0[a0], c1[a1])});
                            }
                        }
                    }
                }
            } else {
                // Split by first position
                for (int i0 = 0; i0 <= P - w; ++i0) {
                    const auto& c0 = col[static_cast<size_t>(i0)];
                    for (int a0 = 1; a0 <= 3; ++a0) {
                        tasks.push_back(StreamTask{i0 + 1, 1, w, c0[a0]});
                    }
                }
            }
        }
        ctx->flush(small_ops);
        if (ctx->stopped() || tasks.empty()) return;

        std::atomic<size_t> next_task{0};
        const int workers = std::min<int>(n_threads, static_cast<int>(tasks.size()));
        std::vector<std::thread> pool_threads;
        pool_threads.reserve(static_cast<size_t>(workers));
        for (int t = 0; t < workers; ++t) {
            pool_threads.emplace_back([this, &tasks, &next_task]() {
                uint64_t t_ops = 0;
                while (!ctx->stopped()) {
                    size_t tid = next_task.fetch_add(1, std::memory_order_relaxed);
                    if (tid >= tasks.size()) break;
                    const StreamTask& st = tasks[tid];
                    stream_dfs(st.start, st.depth, st.target_w, st.acc, t_ops);
                }
                ctx->flush(t_ops);
            });
        }
        for (auto& th : pool_threads) th.join();
    }
};

// ---------------------------------------------------------------------------
// Top-Level Exact Verification Driver
// ---------------------------------------------------------------------------

template <typename KeyT>
static Status verify_exact_typed(
    int n,
    int d_target,
    const std::vector<U128>& h,
    int n_threads,
    uint64_t max_ops,
    uint64_t max_table,
    uint64_t& out_ops,
    int& out_low_wt,
    uint64_t& out_table_needed
) {
    using Ops = KeyOps<KeyT>;

    // Precompute scaled columns h_k[j][a]
    std::vector<std::array<KeyT, 4>> hk(static_cast<size_t>(n));
    for (int j = 0; j < n; ++j) {
        hk[static_cast<size_t>(j)][0] = Ops::zero();
        hk[static_cast<size_t>(j)][1] = Ops::from_u128(h[static_cast<size_t>(j)]);
        hk[static_cast<size_t>(j)][2] = Ops::from_u128(f4_scale_u128(h[static_cast<size_t>(j)], 2));
        hk[static_cast<size_t>(j)][3] = Ops::from_u128(f4_scale_u128(h[static_cast<size_t>(j)], 3));
        if (Ops::is_zero(hk[static_cast<size_t>(j)][1])) {
            out_low_wt = 1;
            out_ops = static_cast<uint64_t>(j + 1);
            return Status::LOW_WEIGHT;
        }
    }

    if (d_target <= 2) {
        out_ops = static_cast<uint64_t>(n);
        return (out_ops > max_ops) ? Status::OP_LIMIT : Status::PASS;
    }

    // Build <4>-orbits on {1..n-1}, sorted by descending size (tie-break: min element)
    struct OrbitInfo {
        int rep;
        std::vector<int> elems;
    };
    std::vector<bool> vis(static_cast<size_t>(n), false);
    std::vector<OrbitInfo> orbits;
    for (int j = 1; j < n; ++j) {
        if (vis[static_cast<size_t>(j)]) continue;
        OrbitInfo oi;
        oi.rep = j;
        int cur = j;
        while (!vis[static_cast<size_t>(cur)]) {
            vis[static_cast<size_t>(cur)] = true;
            oi.elems.push_back(cur);
            if (cur < oi.rep) oi.rep = cur;
            cur = (4 * cur) % n;
        }
        orbits.push_back(std::move(oi));
    }
    std::sort(orbits.begin(), orbits.end(), [](const OrbitInfo& a, const OrbitInfo& b) {
        if (a.elems.size() != b.elems.size()) return a.elems.size() > b.elems.size();
        return a.rep < b.rep;
    });

    std::vector<int> orb_id(static_cast<size_t>(n), -1);
    for (int oi = 0; oi < static_cast<int>(orbits.size()); ++oi) {
        for (int e : orbits[static_cast<size_t>(oi)].elems) {
            orb_id[static_cast<size_t>(e)] = oi;
        }
    }

    RunCtx ctx;
    ctx.max_ops = max_ops;
    ctx.flush_step = std::min<uint64_t>(4096ULL, std::max<uint64_t>(1ULL, max_ops / 8ULL));

    const KeyT h0 = hk[0][1];
    const int W_total = d_target - 3;

    for (int oi = 0; oi < static_cast<int>(orbits.size()); ++oi) {
        if (ctx.stopped()) break;
        const int ri = orbits[static_cast<size_t>(oi)].rep;

        // Weight-2 check: h[0] + alpha * h[ri] == 0
        std::array<KeyT, 3> targets{};
        uint64_t w2_ops = 0;
        for (int a = 1; a <= 3; ++a) {
            targets[static_cast<size_t>(a - 1)] = Ops::xors(h0, hk[static_cast<size_t>(ri)][a]);
            ctx.tick(w2_ops, 1ULL);
            if (Ops::is_zero(targets[static_cast<size_t>(a - 1)])) {
                ctx.flush(w2_ops);
                out_ops = ctx.total_ops.load();
                out_low_wt = 2;
                return Status::LOW_WEIGHT;
            }
        }
        ctx.flush(w2_ops);
        if (ctx.stopped()) break;
        if (W_total <= 0) continue;  // d_target == 3

        // Exact pruned pool(oi)
        std::vector<int> pool;
        pool.reserve(static_cast<size_t>(n));
        for (int j = 1; j < n; ++j) {
            if (j == ri) continue;
            int neg_j = n - j;
            int diff1 = (j - ri + n) % n;
            int diff2 = (ri - j + n) % n;
            if (orb_id[static_cast<size_t>(j)] >= oi &&
                orb_id[static_cast<size_t>(neg_j)] >= oi &&
                orb_id[static_cast<size_t>(diff1)] >= oi &&
                orb_id[static_cast<size_t>(diff2)] >= oi) {
                pool.push_back(j);
            }
        }
        const int P = static_cast<int>(pool.size());
        if (P == 0) continue;

        const int W_eff = std::min(W_total, P);
        if (W_eff == 1) {
            // Direct weight-3 check (zero hash table needed)
            uint64_t w3_ops = 0;
            for (int j : pool) {
                for (int b = 1; b <= 3; ++b) {
                    KeyT cj = hk[static_cast<size_t>(j)][b];
                    for (int a = 0; a < 3; ++a) {
                        if (Ops::eq(cj, targets[static_cast<size_t>(a)])) {
                            ctx.flush(w3_ops);
                            out_ops = ctx.total_ops.load();
                            out_low_wt = 3;
                            return Status::LOW_WEIGHT;
                        }
                    }
                    if (!ctx.tick(w3_ops, 3ULL)) break;
                }
                if (ctx.stopped()) break;
            }
            ctx.flush(w3_ops);
            continue;
        }

        // Choose (L_max, R_max) respecting max_table and max_ops
        int L_max = W_eff / 2;
        int R_max = W_eff - L_max;
        uint64_t nL = count_nonempty_combos(P, L_max);
        bool shrank = false;
        while (L_max > 1 && nL > max_table) {
            --L_max;
            R_max = W_eff - L_max;
            nL = count_nonempty_combos(P, L_max);
            shrank = true;
        }
        if (nL > max_table) {
            out_ops = ctx.total_ops.load();
            out_table_needed = nL;
            return Status::TABLE_LIMIT;
        }
        uint64_t nR = count_nonempty_combos(P, R_max);
        if (shrank && nR > max_ops) {
            // Shrinking L_max due to max_table pushed right-stream past max_ops -> table-limited
            out_ops = ctx.total_ops.load();
            out_table_needed = count_nonempty_combos(P, W_eff / 2);
            return Status::TABLE_LIMIT;
        }

        uint64_t folded_entries = sat_mul(3ULL, sat_add(1ULL, nL));
        bool fold = (L_max < R_max) &&
                    (folded_entries <= max_table) &&
                    (folded_entries <= 12000000ULL) &&
                    (folded_entries < nR);

        OrbitMitm<KeyT> mitm;
        mitm.P = P;
        mitm.L_max = L_max;
        mitm.R_max = R_max;
        mitm.fold_targets = fold;
        mitm.targets = targets;
        mitm.ctx = &ctx;
        mitm.col.resize(static_cast<size_t>(P));
        for (int idx = 0; idx < P; ++idx) {
            mitm.col[static_cast<size_t>(idx)] = hk[static_cast<size_t>(pool[static_cast<size_t>(idx)])];
        }
        mitm.hset.init(fold ? folded_entries : nL);
        mitm.run(n_threads);
    }

    out_ops = ctx.total_ops.load();
    int sc = ctx.stop_code.load();
    if (sc == 1) {
        out_low_wt = ctx.found_wt.load();
        return Status::LOW_WEIGHT;
    }
    if (sc == 4) {
        return Status::OP_LIMIT;
    }
    if (out_ops > max_ops) {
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
            if (!parse_u64_strict(argv[++i], max_ops) || max_ops == 0) {
                std::cout << "FAIL INVALID bad_max_ops\n";
                return 2;
            }
        } else if (arg == "--max-table") {
            if (i + 1 >= argc) {
                std::cout << "FAIL INVALID missing_max_table_value\n";
                return 2;
            }
            if (!parse_u64_strict(argv[++i], max_table) || max_table == 0) {
                std::cout << "FAIL INVALID bad_max_table\n";
                return 2;
            }
        } else {
            std::cout << "FAIL INVALID unknown_arg\n";
            return 2;
        }
    }

    std::string magic, s_n, s_lam, s_r, s_d;
    if (!(std::cin >> magic >> s_n >> s_lam >> s_r >> s_d) || magic != "W12_MITM") {
        std::cout << "FAIL INVALID bad_header\n";
        return 2;
    }

    int n = 0, lam = 0, r = 0, d_target = 0;
    if (!parse_int_strict(s_n, n) || !parse_int_strict(s_lam, lam) ||
        !parse_int_strict(s_r, r) || !parse_int_strict(s_d, d_target)) {
        std::cout << "FAIL INVALID non_int_header\n";
        return 2;
    }
    if (n < 5 || n > 255 || (n % 2) == 0) {
        std::cout << "FAIL INVALID bad_n\n";
        return 2;
    }
    if (lam < 1 || lam > 3) {
        std::cout << "FAIL INVALID bad_lam\n";
        return 2;
    }
    if (r < 1 || r > 64 || r >= n) {
        std::cout << "FAIL INVALID bad_r\n";
        return 2;
    }
    if (d_target < 1 || d_target > n) {
        std::cout << "FAIL INVALID bad_d_target\n";
        return 2;
    }

    std::vector<uint8_t> g(static_cast<size_t>(r + 1), 0);
    int g_wt = 0;
    for (int i = 0; i <= r; ++i) {
        std::string tok;
        int val = -1;
        if (!(std::cin >> tok) || !parse_int_strict(tok, val) || val < 0 || val > 3) {
            std::cout << "FAIL INVALID bad_g_coeff\n";
            return 2;
        }
        g[static_cast<size_t>(i)] = static_cast<uint8_t>(val);
        if (val != 0) ++g_wt;
    }
    std::string extra;
    if (std::cin >> extra) {
        std::cout << "FAIL INVALID trailing_tokens\n";
        return 2;
    }
    if (g[static_cast<size_t>(r)] != 1 || g[0] == 0) {
        std::cout << "FAIL INVALID non_monic_or_zero_const\n";
        return 2;
    }

    // Independently verify g(x) | (x^n - lam) over F_4
    if (!verify_g_divides_xn_minus_lam(n, lam, r, g)) {
        std::cout << "FAIL INVALID g_not_divisor\n";
        return 2;
    }

    if (d_target == 1) {
        std::cout << "PASS W12_MITM n=" << n << " r=" << r << " lam=" << lam << " d=1 ops=0\n";
        return 0;
    }
    if (g_wt < d_target) {
        std::cout << "FAIL LOW_WEIGHT wt=" << g_wt << "\n";
        return 1;
    }

    std::vector<U128> h = build_syndrome_columns(n, r, g);

    uint64_t ops = 0;
    int low_wt = 0;
    uint64_t table_needed = 0;
    Status st = (r <= 32)
        ? verify_exact_typed<uint64_t>(n, d_target, h, n_threads, max_ops, max_table, ops, low_wt, table_needed)
        : verify_exact_typed<U128>(n, d_target, h, n_threads, max_ops, max_table, ops, low_wt, table_needed);

    if (st == Status::PASS) {
        std::cout << "PASS W12_MITM n=" << n << " r=" << r << " lam=" << lam << " d=" << d_target << " ops=" << ops << "\n";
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
    std::cout << "FAIL OP_LIMIT ops=" << ops << " limit=" << max_ops << "\n";
    return 4;
}
