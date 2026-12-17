// Included once by four.cpp. See docs/design/ternary_rank7.md.
#pragma once
namespace offsets {
constexpr int Q = 729, N = 168, R = 19;
using Mask = uint64_t;
int add(int a, int b) {
    return a || b ? (a + b) % 3 + 3 * add(a / 3, b / 3) : 0;
}
int inv[Q], s[Q][Q], id[Q], pt[N];
int sites;
int y[R], z[R], order[R], cnt[7][R], cand[7][R][243];
long long visits[R + 1];
// Test differences in H / span(y_i,y_j). Discard classes meeting
// a base space (sentinel 63), pair opposite classes, and store
// the two classes removed by each other direction in drop.
struct Quot {
    unsigned char q[Q];
    int rep[64];
    Mask basal;
    Mask drop[N];
};
Quot proj[N][N];
Quot *quot[R][R];
Mask allow[R][R];
Mask bit[64];
void init() {
    int n = 0;
    fill(id, id + Q, -1);
    for (int i = 0; i < Q; i++) {
        inv[i] = add(i, i);
        for (int j = 0; j < Q; j++)
            s[i][j] = add(i, j);
        int a = i % 9, b = i / 9 % 9, c = i / 81;
        if (i >= inv[i] || !a || !b || !c || a == b || a == c || b == c)
            continue;
        assert(n < N);
        pt[n] = i;
        id[i] = id[inv[i]] = n++;
    }
    assert(n == N);
    for (int i = 0; i < 64; i++)
        bit[i] = Mask(1) << i;
    for (int i = 0; i < N; ++i)
        for (int j = i + 1; j < N; j++) {
            auto &p = proj[i][j];
            // Label an entire nine-element class in one operation.
            auto assign = [&](int u, int h) {
                for (int a : {0, pt[i], inv[pt[i]]})
                    for (int b : {0, pt[j], inv[pt[j]]}) {
                        int v = s[s[u][a]][b];
                        assert(p.q[v] == 255 || p.q[v] == h);
                        p.q[v] = h;
                    }
            };
            fill(p.q, p.q + Q, 255);
            for (int k = 0; k < 9; k++)
                for (int u : {k, 9 * k, 81 * k, 91 * k})
                    assign(u, 63);
            int m = 0;
            for (int k = 1; k < Q; k++)
                if (p.q[k] == 255) {
                    assert(m <= 60);
                    p.rep[m] = k;
                    assign(k, m++);
                    p.rep[m] = inv[k];
                    assign(inv[k], m++);
                }
            p.basal = bit[m] - 1;
            for (int k = 0; k < N; k++)
                p.drop[k] = bit[p.q[pt[k]]] | bit[p.q[inv[pt[k]]]];
        }
}
// Failure to exclude even a partial assignment at depth six
// invalidates the certificate. Specialize the loops by depth.
template <int d> bool go() {
    ++visits[d];
    if constexpr (d == 6)
        return true;
    else {
        int r = d;
        for (int k = d + 1; k < sites; k++)
            if (cnt[d][order[k]] < cnt[d][order[r]])
                r = k;
        swap(order[r], order[d]);
        int a = order[d];
        for (int j = 0; j < cnt[d][a]; ++j) {
            int b = z[a] = cand[d][a][j];
            int *diff = s[inv[b]];
            // For the new pair (a,u), also forbid z_a-z_p plus each
            // multiple of y_p for every earlier p, modulo the pair.
            int base[3 * d];
            for (int h = 0; h < d; h++) {
                int p = order[h], c = s[b][inv[z[p]]];
                base[h * 3] = c;
                base[h * 3 + 1] = s[c][y[p]];
                base[h * 3 + 2] = s[c][inv[y[p]]];
            }
            bool ok = true;
            for (int k = d + 1; k < sites; k++) {
                int u = order[k];
                auto q = quot[a][u]->q;
                Mask m = allow[a][u];
                for (int h = 0; h < 3 * d; h++)
                    m &= ~(Mask(1) << q[base[h]]);
                int n = 0, *out = cand[d + 1][u];
                for (int t = 0; t < cnt[d][u]; ++t) {
                    int v = cand[d][u][t];
                    out[n] = v;
                    n += (m >> q[diff[v]]) & 1;
                }
                if (!n) {
                    ok = false;
                    break;
                }
                cnt[d + 1][u] = n;
            }
            if (ok && go<d + 1>())
                return true;
        }
        swap(order[r], order[d]);
        return false;
    }
}
// At a fix zero. At b take one representative per opposite
// pair of allowed classes. Elsewhere keep all three representatives
// of each allowed class modulo that site's own direction.
// Additional points in H (e.g. on a fifth base site) also remove classes.
bool check(int count, const std::vector<int> &extra = {}) {
    assert(count >= 6 && count <= R);
    sites = count;
    int low = 100, a = -1, b = -1, idx[R];
    for (int k = 0; k < sites; ++k) {
        assert(y[k] > 0 && y[k] < Q && id[y[k]] >= 0);
        idx[k] = id[y[k]];
    }
    for (int i = 0; i < sites; i++)
        for (int j = i + 1; j < sites; j++) {
            int v = idx[i], w = idx[j];
            assert(v != w);
            auto &p = proj[min(v, w)][max(v, w)];
            quot[i][j] = quot[j][i] = &p;
            Mask blocked = 0;
            for (int k = 0; k < sites; k++)
                blocked |= p.drop[idx[k]];
            for (int x : extra) {
                assert(x > 0 && x < Q && id[x] >= 0);
                blocked |= p.drop[id[x]];
            }
            Mask m = p.basal & ~blocked;
            allow[i][j] = allow[j][i] = m;
            int n = __builtin_popcountll(m);
            if (!n)
                return false;
            if (n < low) {
                low = n;
                a = i;
                b = j;
            }
        }
    z[a] = 0;
    order[0] = a;
    order[1] = b;
    int n = 0;
    auto &p = *quot[a][b];
    for (auto m = allow[a][b] & 0x5555555555555555ULL; m; m &= m - 1)
        cand[1][b][n++] = p.rep[__builtin_ctzll(m)];
    assert(2 * n == low);
    cnt[1][b] = n;
    int t = 2;
    for (int k = 0; k < sites; k++)
        if (k != a && k != b) {
            order[t++] = k;
            n = 0;
            auto q = quot[a][k];
            for (auto m = allow[a][k]; m; m &= m - 1) {
                int v = q->rep[__builtin_ctzll(m)];
                cand[1][k][n++] = v;
                cand[1][k][n++] = s[v][y[a]];
                cand[1][k][n++] = s[v][inv[y[a]]];
            }
            cnt[1][k] = n;
        }
    return go<1>();
}
} // namespace offsets
