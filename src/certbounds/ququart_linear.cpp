// SPDX-License-Identifier: MIT
// Exhaust the F4-linear Singleton cases. See docs/design/ququart_linear.md.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <exception>
#include <stdexcept>
#include <vector>

using namespace std;
using Byte = uint8_t;
using Word = uint64_t;
using Column = array<int, 4>;
constexpr int I = 65; // 2 by 2 matrix in row-major, low digit first
constexpr int f[4][4] = {{0, 0, 0, 0}, {0, 1, 2, 3}, {0, 2, 3, 1}, {0, 3, 1, 2}};
int pack(int a, int b, int c, int d) {
    return a | b << 2 | c << 4 | d << 6;
}
int digit(int a, int i) {
    return (a >> (2 * i)) & 3;
}
int scalar(int a) {
    return a * I;
}
Byte det[256], inv[256], adj[256], sq[256], mul[256][256], fields[256];
vector<int> gl, extension;

void tables() {
    for (int x = 0; x < 256; x++) {
        int a = digit(x, 0), b = digit(x, 1), c = digit(x, 2), d = digit(x, 3);
        adj[x] = pack(d, b, c, a);
        det[x] = f[a][d] ^ f[b][c];
        if (det[x])
            gl.push_back(x);
        sq[x] = pack(f[a][a], f[b][b], f[c][c], f[d][d]);
        for (int y = 0; y < 256; y++) {
            int u = digit(y, 0), v = digit(y, 1), w = digit(y, 2), z = digit(y, 3);
            mul[x][y] =
                pack(f[a][u] ^ f[b][w], f[a][v] ^ f[b][z], f[c][u] ^ f[d][w], f[c][v] ^ f[d][z]);
            if (mul[x][y] == I)
                inv[x] = y;
        }
    }
    // Each nonscalar element of an embedded field generates it over F4.
    int count = 0;
    for (int x : gl) {
        if (fields[x] || x == scalar(digit(x, 0)))
            continue;
        vector<int> span;
        for (int a = 0; a < 4; a++)
            for (int b = 0; b < 4; b++) {
                int y = scalar(a) ^ mul[scalar(b)][x];
                if (det[y])
                    span.push_back(y);
            }
        if (span.size() != 15)
            continue;
        if (++count > 6)
            throw logic_error("field count");
        for (int y : span)
            fields[y] |= 1 << (count - 1);
        extension = span;
    }
    if (count != 6 || gl.size() != 180)
        throw logic_error("bad arithmetic");
}

int pair_action(int u, int x) {
    return (f[u & 3][digit(x, 0)] ^ f[u >> 2][digit(x, 2)]) |
           ((f[u & 3][digit(x, 1)] ^ f[u >> 2][digit(x, 3)]) << 2);
}

int weight(Word x) {
    x |= x >> 2;
    return __builtin_popcountll((x | (x >> 1)) & 0x1111111111111111ULL);
}

long long points, lifts;
// Extend a systematic, weighted r-block code by two rows and one site.
// A single projective point at distance >= m from the code is necessary.
void check_lift(int r, const Column *tail, int m, const int *w) {
    Word row[8] = {};
    for (int i = 0; i < r; i++)
        for (int b = 0; b < 2; b++) {
            row[2 * i + b] = Word(1) << (4 * i + 2 * b);
            for (int j = 0; j < m; j++) {
                int x = mul[tail[j][i]][pack(w[j], 0, 0, 1)];
                int value = pair_action(1 << (2 * b), x);
                // The systematic coordinate has determinant sum_j w_j det(M_ij).
                row[2 * i + b] |= Word(value) << (4 * (r + j));
            }
            int d = 0;
            for (int j = 0; j < m; j++)
                d ^= f[w[j]][det[tail[j][i]]];
            if (!d)
                throw logic_error("zero axis weight");
            if (!b)
                row[2 * i] ^= Word(1 ^ d) << (4 * i);
        }
    // Independently check the weighted rows and every kernel generator.
    auto require_orthogonal = [&](Word x) {
        for (int i = 0; i < 2 * r; i++) {
            int value = 0;
            for (int j = 0; j < 2 * (r + m); j++)
                value ^= f[(x >> (2 * j)) & 3][(row[i] >> (2 * (j ^ 1))) & 3];
            if (value)
                throw logic_error("nonorthogonal vector");
        }
    };
    for (int i = 0; i < 2 * r; i++)
        require_orthogonal(row[i]);
    // Orthogonal vectors zero on all r information sites.
    int a[8][24] = {};
    for (int i = 0; i < 2 * r; i++)
        for (int j = 0; j < 2 * m; j++)
            a[i][j] = (row[i] >> (4 * r + 2 * (j ^ 1))) & 3;
    for (int i = 0; i < 2 * r; i++) {
        int p = i;
        while (p < 2 * r && !a[p][i])
            ++p;
        if (p == 2 * r)
            throw logic_error("singular tail");
        swap(a[i], a[p]);
        int t = f[a[i][i]][a[i][i]];
        for (int &v : a[i])
            v = f[v][t];
        for (int h = 0; h < 2 * r; h++)
            if (h != i) {
                t = a[h][i];
                for (int j = i; j < 2 * m; j++)
                    a[h][j] ^= f[t][a[i][j]];
            }
    }
    auto multiples = [](Word x) {
        array<Word, 4> out{};
        for (int i = 0; i < 32; i++)
            for (int t = 1; t <= 3; t++)
                out[t] |= Word(f[t][(x >> (2 * i)) & 3]) << (2 * i);
        return out;
    };
    vector<Word> code{0};
    for (int i = 0; i < 2 * r; i++) {
        auto v = multiples(row[i]);
        int n = code.size();
        for (int t = 1; t <= 3; t++)
            for (int j = 0; j < n; j++)
                code.push_back(code[j] ^ v[t]);
    }
    for (size_t i = 1; i < code.size(); i++)
        if (weight(code[i]) <= m)
            throw logic_error("non-MDS weighted arc");
    vector<Word> basis_span{0};
    for (int j = 2 * r; j < 2 * m; j++) {
        Word x = Word(1) << (4 * r + 2 * j);
        for (int i = 0; i < 2 * r; i++)
            x |= Word(a[i][j]) << (4 * r + 2 * i);
        require_orthogonal(x);
        auto v = multiples(x);
        int n = basis_span.size();
        for (int t = 1; t <= 3; t++)
            for (int h = 0; h < n; h++) {
                Word u = basis_span[h] ^ v[t];
                basis_span.push_back(u);
                if (t != 1)
                    continue; // last nonzero free coefficient normalized to one
                ++points;
                bool good = true;
                for (Word c : code)
                    if (weight(c ^ u) < m) {
                        good = false;
                        break;
                    }
                if (good)
                    throw logic_error("surviving lift point");
            }
    }
    ++lifts;
}

long long arcs[18], weighted[18], solutions[18];
// Off-diagonal isotropy equations over F4. Keep the axes nonzero too.
void weights(int r, const Column *tail, int m) {
    int a[24][13] = {}, h = 0;
    for (int i = 0; i < r; i++)
        for (int j = 0; j < i; j++) {
            for (int k = 0; k < m; k++) {
                int x = mul[tail[k][i]][adj[tail[k][j]]];
                for (int b = 0; b < 4; b++)
                    a[h + b][k] = digit(x, b);
            }
            h += 4;
        }
    int w[13] = {}, pivot[13], rank = 0, free_col[13], nf = 0;
    for (int j = 0; j < m; j++) {
        int p = rank;
        while (p < h && !a[p][j])
            ++p;
        if (p == h) {
            free_col[nf++] = j;
            continue;
        }
        pivot[rank] = j;
        swap(a[rank], a[p]);
        int t = f[a[rank][j]][a[rank][j]];
        for (int k = j; k < m; k++)
            a[rank][k] = f[t][a[rank][k]];
        for (int i = 0; i < h; i++)
            if (i != rank && a[i][j]) {
                t = a[i][j];
                for (int k = j; k < m; k++)
                    a[i][k] ^= f[t][a[rank][k]];
            }
        ++rank;
    }
    if (!nf)
        return;
    bool hit = false;
    auto visit = [&](auto &&self, int depth) -> void {
        if (depth < nf) {
            for (int v = 1; v <= (depth ? 3 : 1); v++) {
                w[free_col[depth]] = v;
                self(self, depth + 1);
            }
            return;
        }
        for (int i = 0; i < rank; i++) {
            int v = 0;
            for (int j = 0; j < nf; j++)
                v ^= f[a[i][free_col[j]]][w[free_col[j]]];
            if (!v)
                return;
            w[pivot[i]] = v;
        }
        for (int i = 0; i < r; i++) {
            int v = 0;
            for (int j = 0; j < m; j++)
                v ^= f[w[j]][det[tail[j][i]]];
            if (!v)
                return;
        }
        ++solutions[r + m];
        if (!hit)
            ++weighted[r + m];
        hit = true;
        if (m != 7)
            throw logic_error("unexpected symplectic arc");
        check_lift(r, tail, m, w);
    };
    visit(visit, 0);
}

// Normalize on the coordinate axes and the all-identity column. In rank
// three the entries are arbitrary blocks, in rank four they are in F16.
template <int R> struct Search {
    Column tail[13]{};
    vector<Column> cols;
    vector<int> orbit;
    vector<vector<int>> gen;
    vector<vector<Byte>> compatible;
    vector<Column> pool;
    int common(const Column &x) {
        int mask = 63;
        for (int i = 1; i < R; i++)
            mask &= fields[x[i]];
        return mask;
    }
    int index(Column x) {
        auto it = lower_bound(cols.begin(), cols.end(), x);
        if (it == cols.end() || *it != x)
            throw logic_error("missing image");
        return it - cols.begin();
    }
    void generate() {
        const auto &alphabet = R == 3 ? gl : extension;
        Column x{I};
        auto visit = [&](auto &&self, int i) -> void {
            if (i == R) {
                cols.push_back(x);
                return;
            }
            for (int y : alphabet) {
                bool ok = true;
                for (int j = 0; j < i; j++)
                    if (!det[y ^ x[j]])
                        ok = false;
                if (ok) {
                    x[i] = y;
                    self(self, i + 1);
                }
            }
        };
        visit(visit, 1);
        sort(cols.begin(), cols.end());
        // Generators of the frame symmetries. Every orbit has a first
        // member. Pick a tail column in the least orbit and move it there.
        auto add = [&](auto transform) {
            vector<int> images;
            for (Column c : cols)
                images.push_back(index(transform(c)));
            gen.push_back(images);
        };
        for (int i = 1; i < R; i++)
            add([i](Column c) {
                swap(c[i - 1], c[i]);
                int u = inv[c[0]];
                for (int &x : c)
                    x = mul[x][u];
                return c;
            });
        add([](Column c) {
            for (int i = 1; i < R; i++)
                c[i] ^= I;
            return c;
        });
        if constexpr (R == 3) {
            for (int g : gl)
                if (det[g] == 1)
                    add([g](Column c) {
                        for (int &x : c)
                            x = mul[mul[g][x]][inv[g]];
                        return c;
                    });
            add([](Column c) {
                for (int &x : c)
                    x = sq[x];
                return c;
            });
        } else
            add([](Column c) {
                for (int &x : c)
                    x = mul[x][x];
                return c;
            });
        orbit.assign(cols.size(), -1);
        for (int i = 0; i < int(cols.size()); i++)
            if (orbit[i] < 0) {
                orbit[i] = i;
                vector<int> q{i};
                for (size_t j = 0; j < q.size(); j++)
                    for (const auto &g : gen) {
                        int y = g[q[j]];
                        if (orbit[y] == -1) {
                            orbit[y] = i;
                            q.push_back(y);
                        }
                    }
            }
    }
    static int slope(const Column &x, const Column &o) {
        return mul[x[2] ^ o[2]][inv[x[1] ^ o[1]]];
    }
    // Any two extra columns and any two block rows.
    static bool pair_ok(const Column &x, const Column &y) {
        int ratio[R] = {I};
        for (int i = 1; i < R; i++) {
            ratio[i] = mul[inv[x[i]]][y[i]];
            for (int j = 0; j < i; j++)
                if (!det[ratio[i] ^ ratio[j]])
                    return false;
        }
        return true;
    }
    // Test three columns on all triples of rows. In the scalar case
    // the slope test on rows (0,i,j) leaves just rows (1,2,3).
    static bool triple(const Column &x, const Column &y, const Column &z) {
        if constexpr (R == 3)
            return det[slope(x, z) ^ slope(y, z)];
        for (int i = 1; i < R; i++)
            for (int j = i + 1; j < R; j++)
                if (mul[x[i] ^ z[i]][y[j] ^ z[j]] == mul[x[j] ^ z[j]][y[i] ^ z[i]])
                    return false;
        int a = mul[z[1]][inv[x[1]]], b = mul[z[1]][inv[y[1]]];
        return mul[mul[a][x[2]] ^ z[2]][mul[b][y[3]] ^ z[3]] !=
               mul[mul[a][x[3]] ^ z[3]][mul[b][y[2]] ^ z[2]];
    }
    static bool four(const Column &x, const Column &y, const Column &z, const Column &w) {
        int a = x[1] ^ w[1], b = x[2] ^ w[2], c = x[3] ^ w[3];
        int d = y[1] ^ w[1], e = y[2] ^ w[2], g = y[3] ^ w[3];
        int h = z[1] ^ w[1], i = z[2] ^ w[2], j = z[3] ^ w[3];
        return (mul[a][mul[e][j] ^ mul[g][i]] ^ mul[b][mul[d][j] ^ mul[g][h]] ^
                mul[c][mul[d][i] ^ mul[e][h]]) != 0;
    }
    bool extend(const Column &x, const Column &y, int m) {
        for (int j = 2; j < m; j++)
            if (!triple(x, y, tail[j]))
                return false;
        if constexpr (R == 4)
            for (int i = 1; i < m; i++)
                for (int j = 0; j < i; j++)
                    if (!four(x, y, tail[i], tail[j]))
                        return false;
        return true;
    }
    void dfs(const vector<int> &ids, int m, int mask) {
        int n = m + R;
        if constexpr (R == 3) {
            if (n >= 9 && !mask) {
                ++arcs[n];
                if (n == 12)
                    throw logic_error("nonfield length 12");
                weights(R, tail, m);
            }
            if (n == 12)
                return;
        } else {
            if (n >= 10) {
                ++arcs[n];
                weights(R, tail, m);
            }
            if (n == 16)
                return;
        }
        vector<int> next;
        for (size_t u = 0; u < ids.size(); u++) {
            int x = ids[u];
            tail[m] = pool[x];
            next.clear();
            for (size_t v = u + 1; v < ids.size(); v++) {
                int y = ids[v];
                if (compatible[x][y] && extend(pool[x], pool[y], m))
                    next.push_back(y);
            }
            dfs(next, m + 1, mask & common(pool[x]));
        }
    }
    void run() {
        generate();
        for (int i = 0; i < R; i++)
            tail[0][i] = I;
        int roots = 0;
        for (int a = 0; a < int(cols.size()); a++)
            if (orbit[a] == a) {
                ++roots;
                tail[1] = cols[a];
                pool.clear();
                for (int b = a + 1; b < int(cols.size()); b++) {
                    const auto &x = cols[b];
                    if (orbit[b] < a || !pair_ok(tail[1], x) || !triple(tail[0], tail[1], x))
                        continue;
                    // Also allow rechoosing the all-identity column in the frame.
                    Column y = x;
                    for (int i = 1; i < R; i++)
                        y[i] = mul[inv[tail[1][i]]][x[i]];
                    if (orbit[index(y)] < a)
                        continue;
                    pool.push_back(x);
                }
                int p = pool.size();
                compatible.assign(p, vector<Byte>(p));
                vector<int> ids;
                for (int i = 0; i < p; i++) {
                    ids.push_back(i);
                    for (int j = 0; j < i; j++)
                        compatible[j][i] = pair_ok(pool[i], pool[j]) &&
                                           triple(pool[i], pool[j], tail[0]) &&
                                           triple(pool[i], pool[j], tail[1]);
                }
                dfs(ids, 2, common(tail[1]));
            }
        printf("%d %zu %d %lld %lld\n", R, cols.size(), roots, lifts, points);
        for (int n = R == 3 ? 9 : 10; n <= (R == 3 ? 12 : 16); n++)
            printf("%d %lld %lld %lld\n", n, arcs[n], weighted[n], solutions[n]);
        fflush(stdout);
        for (int n = 9; n <= 16; n++)
            arcs[n] = weighted[n] = solutions[n] = 0;
        lifts = points = 0;
    }
};
int main() {
    try {
        tables();
        Search<3>().run();
        Search<4>().run();
    } catch (const exception &e) {
        fprintf(stderr, "%s\n", e.what());
        return 1;
    }
}
