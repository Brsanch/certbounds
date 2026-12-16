// Enumerate normalized arrays of twelve skew lines with spanning triples.

#ifdef NDEBUG
#error "Assertions are required"
#endif
#include <array>
#include <bitset>
#include <cassert>
#include <iostream>
#include <vector>
using namespace std;
using Vec = array<int, 5>;
Vec add(Vec u, Vec v, int a = 1) {
    for (int i = 0; i < 5; i++)
        u[i] = (u[i] + a * v[i]) % 3;
    return u;
}
int pt(Vec v) {
    int a = 0, b = 0;
    for (int z : v) {
        if (!a && z)
            a = z;
        b = 3 * b + a * z % 3;
    }
    assert(a);
    return b;
}
using Mask = bitset<243>;
struct Line {
    Mask pts, hyp;
    Vec u, v;
    Line(Vec x, Vec y) : u(x), v(y) {
        pts.set(pt(x));
        pts.set(pt(y));
        pts.set(pt(add(x, y)));
        pts.set(pt(add(x, y, 2)));
        for (int r = 1; r < 243; r++) {
            int t = r, a = 0, b = 0;
            for (int j = 0; j < 5; j++) {
                a += (t % 3) * x[j];
                b += (t % 3) * y[j];
                t /= 3;
            }
            if (!(a % 3) && !(b % 3))
                hyp.set(r);
        }
        assert(pts.count() == 4 && hyp.count() == 26);
    }
};
struct State {
    Mask pts, once, twice;
    bool ok(const Line &l) const { return (pts & l.pts).none() && (twice & l.hyp).none(); }
    State grow(const Line &l) const { return {pts | l.pts, once | l.hyp, twice | (once & l.hyp)}; }
};
using Rows = array<vector<Line>, 9>;
array<long long, 10> nodes{};
array<int, 9> code;
int image(int p, int c, int d) { return (p % 3 + (p / 3) * c) % 3 + 3 * ((p / 3) * d % 3); }
int canonical(int i) {
    int best = 99;
    for (int c = 0; c < 3; c++)
        for (int d = 1; d < 3; d++)
            best = min(best, 8 * (image(i / 8 + 1, c, d) - 1) + image(i % 8 + 1, c, d) - 1);
    return best;
}
void walk(const Rows &rows, int n, State t, int low) {
    nodes[n]++;
    if (n == 9) {
        for (int i : code)
            cout << i << " ";
        cout << "\n";
        return;
    }
    for (int i = 0; i < 64; i++) {
        const Line &l = rows[n][i];
        if (!t.ok(l))
            continue;
        if (n == 0 && i != canonical(i))
            continue;
        if (n > 0 && canonical(i) < low)
            continue;
        code[n] = i;
        walk(rows, n + 1, t.grow(l), n ? low : i);
    }
}
int main() {
    Rows rows;
    Line A({1, 0, 0, 0, 0}, {0, 1, 0, 0, 0}), B({0, 0, 1, 0, 0}, {0, 0, 0, 0, 1}),
        C({0, 0, 0, 1, 0}, {1, 0, 0, 0, 1});
    State t = State{}.grow(A).grow(B).grow(C);
    for (int a = 0; a < 3; a++)
        for (int b = 0; b < 3; b++)
            for (int p = 1; p < 9; p++)
                for (int q = 1; q < 9; q++) {
                    Vec u = {p % 3, p / 3, 1, 0, a}, v = {(q + b) % 3, q / 3, 0, 1, b};
                    rows[3 * a + b].emplace_back(u, v);
                    assert(t.ok(rows[3 * a + b].back()) == (p >= 3 || q >= 3));
                }
    walk(rows, 0, t, 0);
    assert(nodes[9] == 352);
}
