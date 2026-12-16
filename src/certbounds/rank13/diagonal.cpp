// Seven exterior sites. Compute maximum clique size for all transverse classes.

#ifdef NDEBUG
#error "Assertions are required"
#endif
// Encode W as six points of F3^2, first point implicitly zero.
// x takes successive values 0 through 6.  Represent W/<x> by dropping the
// low trit after subtracting the unique multiple of x which makes it zero.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <utility>
#include <vector>
using namespace std;
constexpr int R = 177147, W = 3 * R;
constexpr int x = 1 + 9 * (2 + 9 * (3 + 9 * (4 + 9 * (5 + 9 * 6))));
int plus4[81][81], minusW[W];
unsigned char distanceW[W];
int smallsum(int a, int b, int k) {
    int r = 0;
    for (int p = 1; p < k; p *= 3)
        r += p * ((a / p % 3 + b / p % 3) % 3);
    return r;
}
inline int sum(int a, int b) {
    return plus4[a % 81][b % 81] +
           81 * (plus4[a / 81 % 81][b / 81 % 81] + 81 * plus4[a / 6561][b / 6561]);
}
int lift(int a, int k) { return sum(3 * a, k == 0 ? 0 : k == 1 ? x : minusW[x]); }
int proj(int a) { return sum(a, minusW[lift(0, a % 3)]) / 3; }
void setup() {
    for (int i = 0; i < 81; i++)
        for (int j = 0; j < 81; j++)
            plus4[i][j] = smallsum(i, j, 81);
    for (int a = 0; a < W; a++) {
        minusW[a] = sum(a, a);
        assert(sum(a, minusW[a]) == 0);
        int count[9] = {};
        for (int i = 0, v = a; i < 7; i++, v /= 9)
            count[v % 9]++;
        distanceW[a] = 7 - *max_element(count, count + 9);
    }
    for (int a = 0; a < W; a++)
        assert(lift(proj(a), a % 3) == a);
    assert(distanceW[x] == 6);
}
// Stabilize the two omitted points 7,8 by an affine transformation fixing
// 6 with linear part sending (1,0) to (a,0) and (0,1) to (b,c).
int label(int y) {
    int best = W;
    int point[7] = {};
    for (int i = 1, v = y; i < 7; i++, v /= 9)
        point[i] = v % 9;
    for (int a : {1, 2})
        for (int b : {0, 1, 2})
            for (int c : {1, 2}) {
                auto L = [=](int v) {
                    return (a * (v % 3) + b * (v / 3)) % 3 + 3 * (c * (v / 3) % 3);
                };
                int p[7], check[7];
                for (int i = 0; i < 7; i++) {
                    int j = sum(6, L(sum(i, 3)));
                    assert(j < 7);
                    p[j] = L(point[i]);
                    check[j] = L(i);
                }
                int z = 0;
                for (int i = 6; i >= 1; i--) {
                    assert(sum(check[i], minusW[check[0]]) == i);
                    z = 9 * z + sum(p[i], minusW[p[0]]);
                }
                best = min(best, min(z, minusW[z]));
            }
    return best;
}
struct Axis {
    int a, r, id;
    vector<int> transverse;
};
struct Vertex {
    int a, b;
};
bool adjacent(Vertex i, Vertex j) {
    int b = sum(i.b, minusW[j.b]);
    for (int va : {0, i.a, minusW[i.a]})
        for (int vb : {0, j.a, minusW[j.a]}) {
            int e = sum(va, vb);
            if ((e || va || vb) && distanceW[e] < 5)
                return false;
            if (distanceW[sum(e, b)] < 5)
                return false;
        }
    return true;
}
void verify_vertex(int y, int t, Vertex v) {
    int base[5] = {x, y, 3 * t, v.a, v.b}, words[243] = {};
    for (int i = 0, n = 1; i < 5; i++, n *= 3) {
        for (int j = 0; j < 2 * n; j++) {
            words[n + j] = sum(words[j], base[i]);
            assert(distanceW[words[n + j]] >= 4);
        }
    }
    assert(adjacent({x, 0}, v) && adjacent({y, 3 * t}, v));
}
bool triangle_or_more(const vector<vector<int>> &graph, const vector<int> &indices, int k) {
    if (!k)
        return true;
    for (int i = k - 1; i < int(indices.size()); i++) {
        vector<int> left;
        for (int j = 0; j < i; j++)
            if (graph[indices[i]][indices[j]])
                left.push_back(indices[j]);
        if (triangle_or_more(graph, left, k - 1))
            return true;
    }
    return false;
}
unsigned char good4[R], mask5[R], masks[R], valid[R], shifted[3][8];
int main() {
    setup();
    vector<int> base_candidates;
    for (int v = 0; v < R; v++) {
        good4[v] = 1;
        for (int k = 0; k < 3; k++) {
            int d = distanceW[lift(v, k)];
            if (d < 4)
                good4[v] = 0;
            if (d >= 5)
                mask5[v] |= 1 << k;
        }
        if (mask5[v] == 7)
            base_candidates.push_back(v);
    }
    for (int j = 0; j < 3; j++)
        for (int i = 0; i < 8; i++)
            for (int k = 0; k < 3; k++)
                if (i & (1 << ((k + j) % 3)))
                    shifted[j][i] |= 1 << k;
    vector<Axis> choices;
    long long transverse_count = 0;
    for (int a = 0; a < W; a++)
        if (distanceW[a] == 6 && a < minusW[a] && mask5[proj(a)] == 7) {
            Axis u{a, proj(a), label(a), {}};
            for (int v : base_candidates) {
                int p = sum(v, u.r), q = sum(v, minusW[u.r]);
                if (v < p && v < q && mask5[p] == 7 && mask5[q] == 7)
                    u.transverse.push_back(v);
            }
            transverse_count += u.transverse.size();
            choices.push_back(std::move(u));
        }
    printf("axes %zu transverse %lld\n", choices.size(), transverse_count);
    fflush(stdout);
    assert(choices.size() == 3888);
    long long anchors = 0, graphs = 0, vertices = 0, edges = 0, maxVertices = 0, maxEdges = 0,
              maxClique = 0;
    for (auto &y : choices)
        if (y.id == y.a) {
            anchors++;
            // valid[v] iff d(v+<x,y>)>=4.  masks[v] bit k requires this
            // AND d(v+k*x+<y>)>=5.
            for (int v = 0; v < R; v++) {
                int p = sum(v, y.r), q = sum(v, minusW[y.r]);
                valid[v] = good4[v] && good4[p] && good4[q];
                masks[v] = valid[v] ? mask5[v] & shifted[y.a % 3][mask5[p]] &
                                          shifted[minusW[y.a] % 3][mask5[q]]
                                    : 0;
            }
            vector<int> ts;
            for (int v : y.transverse) {
                int opposite = minusW[v];
                if (v < min({opposite, sum(opposite, y.r), sum(opposite, minusW[y.r])}))
                    ts.push_back(v);
            }
            assert(ts.size() * 2 == y.transverse.size());
            vector<vector<Vertex>> nodes(ts.size());
            // Only restrict the orbit order relative to x.  No (y,u) swapping
            // or comparison of its label with (x,y) is needed.
            for (auto &u : choices)
                if (u.id >= y.a && ((masks[u.r] >> (u.a % 3)) & 1)) {
                    vector<array<int, 3>> hs;
                    for (int h : u.transverse) {
                        int p = sum(h, u.r), q = sum(h, minusW[u.r]);
                        if (valid[h] && valid[p] && valid[q])
                            hs.push_back({h, p, q});
                    }
                    for (int i = 0; i < int(ts.size()); i++) {
                        int t = ts[i], s = minusW[t];
                        if (!valid[sum(t, u.r)] || !valid[sum(s, u.r)])
                            continue;
                        for (const auto &h : hs) {
                            // Test pair and triple conditions on h-t+beta*u,
                            // restoring all three choices of x coefficient at once.
                            int m = masks[sum(h[0], s)] & shifted[u.a % 3][masks[sum(h[1], s)]] &
                                    shifted[minusW[u.a] % 3][masks[sum(h[2], s)]];
                            if (!m || !valid[sum(h[0], t)] || !valid[sum(h[1], t)] ||
                                !valid[sum(h[2], t)])
                                continue;
                            for (int k = 0; k < 3; k++)
                                if (m & (1 << k)) {
                                    Vertex v{u.a, lift(h[0], k)};
                                    verify_vertex(y.a, t, v);
                                    nodes[i].push_back(v);
                                }
                        }
                    }
                }
            for (auto &c : nodes) {
                graphs++;
                vertices += c.size();
                maxVertices = max(maxVertices, (long long)c.size());
                vector<int> ids;
                vector<vector<int>> g(c.size(), vector<int>(c.size()));
                long long e = 0;
                for (int i = 0; i < int(c.size()); i++) {
                    ids.push_back(i);
                    for (int j = 0; j < i; j++)
                        if (adjacent(c[i], c[j])) {
                            g[i][j] = 1;
                            e++;
                        }
                }
                maxEdges = max(maxEdges, e);
                edges += e;
                while (triangle_or_more(g, ids, maxClique + 1))
                    maxClique++;
                assert(maxClique < 5);
            }
            if (anchors % 40 == 1) {
                printf("anchor %lld graphs %lld vertices %lld maxEdges %lld maxClique %lld\n",
                       anchors, graphs, vertices, maxEdges, maxClique);
                fflush(stdout);
            }
        }
    printf("anchors %lld graphs %lld vertices %lld edges %lld maxVertices %lld maxEdges %lld "
           "maxClique %lld\n",
           anchors, graphs, vertices, edges, maxVertices, maxEdges, maxClique);
}
