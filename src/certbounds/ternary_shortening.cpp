// SPDX-License-Identifier: MIT
// Exhaustive distance-five test for ternary (11,2). See docs/design/ternary_shortening.md.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

namespace {
using namespace std;
using U = uint64_t;
using Words = vector<U>;
using Frame = array<int, 8>;
void require(bool ok) {
    if (!ok)
        throw runtime_error("incomplete ternary shortening replay");
}

// Labels 1..26 encode nonzero signed crosses as base-three triples.
// The collision-free index of a sorted multiset is its combinatorial rank.
int choose[35][9];
unsigned char classes[14000000];
int crossval[27][27], dot3[27][27], negative[27], sum3[27][27];
int triple(int a, int b, int c) { return 9 * (a % 3) + 3 * (b % 3) + c % 3; }
int index_of(Frame p) {
    sort(p.begin(), p.end());
    int rank = 0;
    for (int i = 0; i < 8; i++) {
        require(p[i] > 0 && p[i] < 27);
        rank += choose[p[i] + i - 1][i + 1];
    }
    return rank;
}

void init_tables() {
    for (int i = 0; i < 35; i++) {
        choose[i][0] = 1;
        if (i)
            for (int j = 1; j <= 8; j++)
                choose[i][j] = choose[i - 1][j - 1] + choose[i - 1][j];
    }
    for (int i = 0; i < 27; i++)
        for (int j = 0; j < 27; j++) {
            int a = i / 9, b = i / 3 % 3, c = i % 3, x = j / 9, y = j / 3 % 3, z = j % 3;
            crossval[i][j] = triple(b * z + 6 - c * y, c * x + 6 - a * z, a * y + 6 - b * x);
            dot3[i][j] = (a * x + b * y + c * z) % 3;
            negative[i] = triple(3 - a, 3 - b, 3 - c);
            sum3[i][j] = triple(a + x, b + y, c + z);
        }
}

// This is only a speed heuristic. Any permutation gives a valid choice
// of the earliest frame among all three-site shortenings of a pure code.
constexpr int order[] = {
    4,  0,  3,  6,  5,  8,  1,  7,  11, 83, 2,  15, 9,  17, 16, 78, 80, 10, 18, 19, 36,
    28, 58, 74, 30, 77, 52, 22, 84, 50, 29, 33, 20, 31, 75, 46, 38, 53, 51, 40, 39, 37,
    73, 99, 55, 56, 72, 79, 82, 61, 13, 12, 25, 24, 21, 86, 62, 65, 81, 14, 54, 66, 100,
    34, 67, 32, 98, 23, 89, 49, 26, 41, 87, 57, 76, 45, 85, 44, 48, 90, 59, 42, 91, 96,
    88, 27, 64, 35, 97, 47, 60, 68, 95, 43, 63, 92, 69, 70, 94, 71, 93,
};
struct Frames {
    vector<Frame> pure, impure;
    void visit(Frame p, int size, int sum) {
        if (size < 7) {
            for (int x = size ? p[size - 1] : 1; x < 27; x++) {
                p[size] = x;
                visit(p, size + 1, sum3[sum][x]);
            }
            return;
        }
        p[7] = negative[sum]; // force isotropy
        if (p[7] < p[6] || classes[index_of(p)])
            return;
        int multiplicity[27] = {}, largest = 0;
        for (int x : p)
            largest = max(largest, ++multiplicity[min(x, negative[x])]);
        if (largest >= 7)
            return; // rank-one site cases handled separately
        auto &dest = largest <= 3 ? pure : impure;
        int id = largest <= 3 ? int(pure.size()) + 1 : 255;
        dest.push_back(p);
        Frame least = p;
        for (int a = 1; a <= 26; a++)
            for (int b = 1; b <= 26; b++)
                for (int c = 1; c <= 26; c++) {
                    if (!dot3[crossval[a][b]][c])
                        continue;
                    Frame q;
                    for (int j = 0; j < 8; j++)
                        q[j] = triple(dot3[p[j]][a], dot3[p[j]][b], dot3[p[j]][c]);
                    int key = index_of(q);
                    require(!classes[key] || classes[key] == id);
                    classes[key] = id;
                    if (key < index_of(least))
                        least = q;
                }
        dest.back() = least;
    }
    int position[101] = {};
    Frames() {
        init_tables();
        visit({}, 0, 0);
        require(pure.size() == 101 && impure.size() == 32 && size(order) == 101);
        // The processing permutation refers to increasing least multiset rank.
        vector<int> ids;
        for (int i = 0; i < 101; i++)
            ids.push_back(i);
        sort(ids.begin(), ids.end(),
             [&](int a, int b) { return index_of(pure[a]) < index_of(pure[b]); });
        for (int j = 0; j < 101; j++) {
            require(order[j] >= 0 && order[j] < 101);
            int id = ids[order[j]];
            require(!position[id]);
            position[id] = j + 1;
        }
    }
};

// A word has two bit planes, one for each nonzero trit. Site X and Z
// coordinates occupy slots 0..7 and 16..23. Slot 8 is used when lifting.
U flip(U x) { return (x << 32) | (x >> 32); }
U add(U x, U y) {
    U a = x & 0xffffffff, b = x >> 32, c = y & 0xffffffff, d = y >> 32;
    U u = ~(a | b), v = ~(c | d);
    return ((a & v) | (c & u) | (b & d)) | (((b & v) | (d & u) | (a & c)) << 32);
}
U unit(int i, int x) { return (U(x & 1) << i) | (U(x >> 1) << (32 + i)); }
int val(U x, int i) { return int(x >> i & 1) + 2 * int(x >> (32 + i) & 1); }
int form(U x, U y) {
    constexpr U mask = 0xffff0000ffffULL;
    U z = (y >> 16 & mask) | flip((y & mask) << 16);
    return (18 + __builtin_popcountll(x & z) - __builtin_popcountll(x & flip(z))) % 3;
}
int wt(U x) { return __builtin_popcount((x | (x >> 16) | (x >> 32) | (x >> 48)) & 65535); }
Words span(const Words &g) {
    Words v{0};
    for (U x : g) {
        int s = v.size();
        for (U y : {x, flip(x)})
            for (int i = 0; i < s; i++)
                v.push_back(add(v[i], y));
    }
    return v;
}
struct Basis {
    U piv[32] = {};
    bool insert(U x) {
        for (int i = 0; i < 32; i++)
            if (piv[i] && val(x, i))
                x = add(x, val(x, i) == 1 ? flip(piv[i]) : piv[i]);
        if (!x)
            return false;
        int i = __builtin_ctz(unsigned(x | (x >> 32)));
        piv[i] = val(x, i) == 1 ? x : flip(x);
        return true;
    }
};
Words generators(const Frame &p, int exceptional) {
    Words g(3);
    for (int i = 0; i < 8; i++) {
        if (!p[i]) {
            require(i == 7 && exceptional);
            g[exceptional == 1 ? 0 : 2] |= unit(i, 1);
            continue;
        }
        bool placed = false;
        for (int x = 1; x < 27 && !placed; x++)
            for (int y = 1; y < 27 && !placed; y++)
                if (crossval[x][y] == p[i]) {
                    int d = 9;
                    for (int j = 0; j < 3; j++, d /= 3)
                        g[j] |= unit(i, x / d % 3) | unit(i + 16, y / d % 3);
                    placed = true;
                }
        require(placed);
    }
    for (U x : g)
        for (U y : g)
            require(!form(x, y));
    return g;
}

// Eliminate the three pairings with S on the ambient unit vectors,
// tracking their lifts, then retain only independent rows modulo S.
Words quotient(const Words &g) {
    U lift[3] = {};
    Basis base;
    Words result;
    for (U x : g)
        require(base.insert(x));
    for (int i = 0; i < 16; i++) {
        U x = unit(i / 2 + (i % 2) * 16, 1);
        for (int j = 0; j < 3; j++) {
            int s = form(x, g[j]);
            if (!s)
                continue;
            if (!lift[j]) {
                lift[j] = s == 1 ? x : flip(x);
                x = 0;
                break;
            }
            x = add(x, s == 1 ? flip(lift[j]) : lift[j]);
        }
        if (base.insert(x))
            result.push_back(x);
    }
    require(result.size() == 10);
    return result;
}

// In the nine-site lift, shorten at each original site. Two lifted
// rows can be zeroed there by additions from S. One row of S remains.
struct Neighbors {
    U subtable[8][9] = {}, zeros[8] = {};
    explicit Neighbors(const Words &s) {
        for (int i = 0; i < 8; i++) {
            for (U x : s) {
                int k = val(x, i) * 3 + val(x, 16 + i);
                if (!k && x)
                    zeros[i] = x;
                subtable[i][k] = flip(x);
            }
        }
    }
    static U product(U a, U b) {
        U lo = ((a & b) ^ ((a & b) >> 32)) & 0xffffffff;
        U hi = (((a >> 32) & b) ^ ((b >> 32) & a)) & 0xffffffff;
        return lo | (hi << 32);
    }
    static U det(U a, U b) {
        constexpr U mask = 0x01ff000001ffULL;
        return add(product(a, (b >> 16) & mask), flip(product(b, (a >> 16) & mask))) & mask;
    }
    int identify(U v, U z, int i) const {
        U a = zeros[i], b = add(v, subtable[i][val(v, i) * 3 + val(v, i + 16)]),
          c = add(z, subtable[i][val(z, i) * 3 + val(z, i + 16)]);
        U x = det(b, c), y = det(c, a), w = det(a, b);
        Frame p;
        for (int j = 0, k = 0; j < 9; j++)
            if (j != i)
                p[k++] = val(x, j) * 9 + val(y, j) * 3 + val(w, j);
        int r = classes[index_of(p)];
        require(r >= 1 && r <= 101);
        return r - 1;
    }
};
using Counts = array<uint64_t, 5>;
int addr(U x) { return (x & 1023) | ((x >> 32) << 10); }
struct Vertex {
    int a, b;
};
// Simultaneously evaluate both plane pairings on 64 candidates.
// Each word packs 32 ternary values. Equality of the low five
// coordinates' contribution with the negative high contribution
// gives the mask of all planes perpendicular to a given point.
struct Bits {
    U m[4];
    Bits operator+(const Bits &b) const {
        Bits z;
        for (int i = 0; i < 4; i++)
            z.m[i] = add(m[i], b.m[i]);
        return z;
    }
    Bits negated() const {
        Bits z;
        for (int i = 0; i < 4; i++)
            z.m[i] = flip(m[i]);
        return z;
    }
    U eq(const Bits &b) const {
        U x = (m[0] ^ b.m[0]) | (m[1] ^ b.m[1]), y = (m[2] ^ b.m[2]) | (m[3] ^ b.m[3]);
        return ~(((x | x >> 32) & 0xffffffff) | ((y | y << 32) & 0xffffffff00000000ULL));
    }
};

constexpr int NWORD = 16;
struct Miss {
    U m[NWORD];
    bool shares(const Miss &b) const {
        for (int i = 0; i < NWORD; i++)
            if (m[i] & b.m[i])
                return true;
        return false;
    }
};
Counts search(const Words *low, const Words &pts, const Words &cc, const vector<Vertex> &edges,
              const Words &lookup) {
    const int m = edges.size();
    const int ww = (low[3].size() + 63) / 64;
    require(ww <= NWORD);
    const int N = pts.size();
    vector<Miss> miss(N), vtx(m);
    for (int i = 0; i < N; i++) {
        U a = lookup[addr(pts[i])];
        for (int j = 0; j < int(low[3].size()); j++)
            if (!form(a, lookup[addr(low[3][j])]))
                miss[i].m[j / 64] |= 1ULL << (j % 64);
    }
    for (int i = 0; i < m; i++)
        for (int j = 0; j < ww; j++)
            vtx[i].m[j] = miss[edges[i].a].m[j] & miss[edges[i].b].m[j];
    auto perpendicular = [&](int i, int j) { return !form(lookup[addr(pts[i])], lookup[addr(pts[j])]); };
    vector<array<unsigned char, 10>> co(N);
    for (int i = 0; i < N; i++)
        for (int l = 0; l < 10; l++)
            co[i][l] = form(lookup[addr(pts[i])], cc[l]);
    // first 5 and last 5 coordinates, coefficients indexed by base 3
    vector<int> a5(N), b5(N);
    for (int i = 0; i < N; i++) {
        for (int l = 4; l >= 0; l--) {
            a5[i] = 3 * a5[i] + val(pts[i], l);
            b5[i] = 3 * b5[i] + val(pts[i], 5 + l);
        }
    }
    // Keep orthogonal pairs with no commonly missed weight-three point.
    vector<vector<int>> adj(m);
    long long np = 0, ne = 0, tr = 0, sol = 0;
    constexpr int B = 8;
    vector<array<U, B>> per(N);
    for (int st = 0; st < m; st += B * 64) {
        int end = min(m, st + B * 64);
        for (int l = 0; l < B; l++) {
            Bits lo[243], hi[243], basis[10] = {};
            lo[0] = {};
            hi[0] = {};
            for (int j = st + l * 64; j < min(end, st + (l + 1) * 64); j++) {
                int r = j - st - l * 64;
                for (int h = 0; h < 10; h++) {
                    basis[h].m[(r / 32) * 2] |= unit(r % 32, co[edges[j].a][h]);
                    basis[h].m[(r / 32) * 2 + 1] |= unit(r % 32, co[edges[j].b][h]);
                }
            }
            for (int h = 0, z = 1; h < 5; h++, z *= 3) {
                Bits x = basis[h], y = basis[h + 5];
                for (int i = 0; i < z; i++) {
                    lo[z + i] = lo[i] + x;
                    lo[2 * z + i] = lo[i] + x.negated();
                    hi[z + i] = hi[i] + y.negated();
                    hi[2 * z + i] = hi[i] + y;
                }
            }
            U valid = (st + (l + 1) * 64 <= end)
                          ? ~0ULL
                          : (st + l * 64 >= end ? 0 : ((1ULL << (end - st - l * 64)) - 1));
            for (int i = 0; i < N; i++)
                per[i][l] = lo[a5[i]].eq(hi[b5[i]]) & valid;
        }
        for (int i = 0; i < end; i++) {
            const auto &a = per[edges[i].a];
            const auto &b = per[edges[i].b];
            for (int j = 0; j < B; j++) {
                U z = a[j] & b[j];
                int base = st + j * 64;
                if (i >= base) {
                    if (i >= base + 63)
                        continue;
                    z &= (~0ULL) << (i + 1 - base);
                }
                np += __builtin_popcountll(z);
                while (z) {
                    int k = base + __builtin_ctzll(z);
                    require(k < m);
                    z &= z - 1;
                    if (vtx[i].shares(vtx[k]))
                        continue;
                    adj[i].push_back(k);
                    ne++;
                }
            }
        }
    }
    // Intersect forward neighborhoods and check weight four on each triangle.
    auto test = [&](int i, int j) {
        return perpendicular(edges[i].a, edges[j].a) && perpendicular(edges[i].a, edges[j].b) &&
               perpendicular(edges[i].b, edges[j].a) && perpendicular(edges[i].b, edges[j].b);
    };
    for (int i = 0; i < m; i++) {
        for (int j : adj[i]) {
            require(test(i, j));
            for (int k : adj[j]) {
                if (!binary_search(adj[i].begin(), adj[i].end(), k))
                    continue;
                tr++;
                bool ok = true;
                for (auto p : low[4]) {
                    bool seen = false;
                    for (int h : {i, j, k})
                        for (int x : {edges[h].a, edges[h].b})
                            if (form(lookup[addr(p)], lookup[addr(pts[x])]))
                                seen = true;
                    if (!seen) {
                        ok = false;
                        break;
                    }
                }
                if (ok)
                    sol++;
            }
        }
    }
    return {uint64_t(m), uint64_t(np), uint64_t(ne), uint64_t(tr), uint64_t(sol)};
}
Counts check(const Frames &catalog, const Frame &frame, int position, int exceptional = 0) {
    auto g = generators(frame, exceptional), cc = quotient(g);
    auto s = span(g), all = span(cc);
    Words e, good, low[9], lookup(1 << 20);
    for (int i = 0; i < 10; i++)
        e.push_back(unit(i, 1));
    Words pts = span(e);
    vector<unsigned char> distance(1 << 20);
    for (int i = 0; i < int(pts.size()); i++) {
        U u = pts[i], v = all[i];
        lookup[addr(u)] = v;
        if (u >= flip(u))
            continue;
        int d = 8;
        for (U x : s)
            d = min(d, wt(add(v, x)));
        require(d > 0);
        distance[addr(u)] = distance[addr(flip(u))] = d;
        low[d].push_back(u);
        if (d >= 4)
            good.push_back(u);
    }
    require(low[1].size() == size_t(exceptional == 2));
    low[2].insert(low[2].end(), low[1].begin(), low[1].end());
    require(low[2].size() <= 128);
    sort(good.begin(), good.end());
    Neighbors neighbors(s);
    vector<Vertex> planes;
    vector<array<U, 2>> missed(good.size());
    Words reps;
    for (int i = 0; i < int(good.size()); i++) {
        U x = lookup[addr(good[i])];
        reps.push_back(x);
        for (int j = 0; j < int(low[2].size()); j++)
            if (!form(x, lookup[addr(low[2][j])]))
                missed[i][j / 64] |= U(1) << (j % 64);
    }
    // The first two points in each projective plane uniquely generate it.
    for (int i = 0; i < int(good.size()); i++)
        for (int j = i + 1; j < int(good.size()); j++) {
            if ((missed[i][0] & missed[j][0]) || (missed[i][1] & missed[j][1]))
                continue;
            U a = good[i], b = good[j], c = add(a, b), d = add(a, flip(b));
            if (min(c, flip(c)) <= b || min(d, flip(d)) <= b || distance[addr(c)] < 4 ||
                distance[addr(d)] < 4)
                continue;
            int pairing = form(reps[i], reps[j]);
            if (!pairing)
                continue;
            if (position) {
                U v = reps[i] | unit(8, 1), z = reps[j] | unit(24, 3 - pairing);
                bool earliest = true;
                for (int r = 0; r < 8; r++)
                    if (catalog.position[neighbors.identify(v, z, r)] < position) {
                        earliest = false;
                        break;
                    }
                if (!earliest)
                    continue;
            }
            planes.push_back({i, j});
        }
    return search(low, good, cc, planes, lookup);
}

void emit(const Counts &row) {
    for (auto count : row)
        cout << count << " ";
    cout << endl;
    require(row.back() == 0);
}
} // namespace

int main() {
    Frames catalog;
    for (int i = 0; i < 101; i++)
        emit(check(catalog, catalog.pure[i], catalog.position[i]));
    for (auto p : catalog.impure)
        emit(check(catalog, p, 0));
    // Rank-one site in the last position. Other directions have
    // multiplicities 7, 4+3, or 3+3+1. Signs are forced up to negation.
    emit(check(catalog, {9, 9, 9, 9, 9, 18, 18, 0}, 0, 1));
    emit(check(catalog, {3, 3, 3, 9, 9, 18, 18, 0}, 0, 2));
    emit(check(catalog, {3, 3, 6, 9, 9, 18, 24, 0}, 0, 2));
}
