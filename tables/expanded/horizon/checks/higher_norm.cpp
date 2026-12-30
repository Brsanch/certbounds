// Exact higher norm exclusion. See research/logical_reference/NORMS.md.
// One process per witness. Arithmetic and counters belong to this field only.
#include "norm_factors.hpp"
#include <array>
#include <cstdint>
#include <iostream>
#include <string>

namespace {
using namespace factor;
using Row = array<int, 12>;
int X[12], Y[12], R[12], degree, bound, h, length_code;
vector<pair<int, int>> pairs;
bool three_pair_sextic = false;
Poly P(9);
int nrm(int x) { return product[x][conjtable[x]]; }
int ev(const Poly &z, int x) {
    int r = 0;
    for (int i = int(z.size()) - 1; i >= 0; --i)
        r = sum[product[r][x]][z[i]];
    return r;
}
#include "norm_cover.hpp"

int64_t kept, polys, projected, tuples;
int selected, take;
void submit(Poly f, Poly w) {
    trim(f);
    trim(w);
    // With fewer interpolation points, the homogeneous space may contain
    // W = 0. A complete unequal pair rules this out for an actual word.
    if (three_pair_sextic && w.empty())
        return;
    assert(!w.empty());
    int alpha = recip[w.back()];
    for (int &a : f)
        a = product[a][alpha];
    for (int &a : w)
        a = product[a][alpha];
    int lower[12], upper[12];
    for (int i = 0; i < h; ++i) {
        int s = ev(f, X[i]), v = ev(w, X[i]);
        int t = product[2 * q][product[Y[i]][v]];
        lower[i] = product[R[i]][nrm(sum[s][neg[t]])];
        upper[i] = nrm(sum[s][t]);
    }
    // One missed site can spoil at most one pair. Keep just the first
    // eligible subset. W may vanish at an unselected abscissa.
    int used = 0, first = 0;
    for (int j = 0; j < int(pairs.size()); ++j) {
        auto [a, b] = pairs[j];
        if (ev(w, X[a]) && lower[a] == lower[b]) {
            if (used < take)
                first |= 1 << j;
            ++used;
        }
    }
    if (used < int(pairs.size()) - (bound - degree) || first != selected)
        return;
    ++kept;
    Poly g = times(f, f), z = times(times(P, w), w);
    g.resize(max(g.size(), z.size()));
    for (size_t i = 0; i < z.size(); ++i)
        g[i] = enc(g[i] - 4 * nu * z[i], 0);
    trim(g);
    assert(int(g.size()) == 1 + 2 * max(int(f.size()) - 1, int(w.size()) + 3));
    int l = g.back();
    for (const Poly &K : lifts(normalize(g))) {
        ++polys;
        int pass = 0;
        Poly B = bar(K);
        for (int i = 0; i < h; ++i)
            if (l * nrm(ev(K, X[i])) % q == lower[i] && R[i] * l * nrm(ev(B, X[i])) % q == upper[i])
                ++pass;
        if (pass >= h - bound + degree) {
            ++projected;
            if (degree != bound || projected > (three_pair_sextic ? 2 : 1))
                throw runtime_error("Unresolved projection");
            physical::exclude(f, w, K, l);
        }
    }
}

// Unknowns are the coefficients of Psi followed by those of W.
// Restrict an initially free basis by two equations for each interpolation.
int n;
struct Basis {
    Row rows[12]{};
    int size = 0;
    void impose(const Row &eq) {
        int piv = -1, scale = 0;
        for (int i = 0; i < size; ++i) {
            int v = 0;
            for (int j = 0; j < n; ++j)
                v += rows[i][j] * eq[j];
            v %= q;
            if (!v)
                continue;
            if (piv < 0) {
                piv = i;
                scale = recip[v];
                continue;
            }
            v = (q - v) * scale % q;
            for (int j = 0; j < n; ++j)
                rows[i][j] = (rows[i][j] + v * rows[piv][j]) % q;
        }
        if (piv >= 0) {
            --size;
            rows[piv] = rows[size];
        }
    }
    void lines(Row x, int i, bool used) const {
        if (i == size) {
            if (!used)
                return;
            submit(Poly(x.begin(), x.begin() + degree + 1), Poly(x.begin() + degree + 1, x.begin() + n));
            return;
        }
        for (int j = 0; j < (used ? q : 2); ++j) {
            if (j)
                for (int c = 0; c < n; ++c)
                    x[c] = (x[c] + rows[i][c]) % q;
            lines(x, i + 1, used || j);
        }
    }
};
struct Eq {
    Row first{}, second{};
};
vector<Eq> system_rows[6];
void equations() {
    for (int j = 0; j < int(pairs.size()); ++j) {
        auto [a, b] = pairs[j];
        int t = X[a], c = product[Y[a]][2 * q];
        system_rows[j].clear();
        for (int z = 0; z < order; ++z) {
            if (R[a] * nrm(sum[z][neg[c]]) % q != R[b] * nrm(sum[z][c]) % q)
                continue;
            Eq eq;
            int y = 1;
            for (int k = 0; k < n; ++k) {
                if (k == degree + 1)
                    y = neg[z];
                eq.first[k] = y % q;
                eq.second[k] = y / q;
                y = product[y][t];
            }
            system_rows[j].push_back(eq);
        }
        assert(system_rows[j].size() == size_t(q + 1));
    }
}
void solve(const Basis &V, int j) {
    while (j >= 0 && !(selected >> j & 1))
        --j;
    if (j < 0) {
        ++tuples;
        if (V.size)
            V.lines({}, 0, false);
        return;
    }
    for (const auto &eq : system_rows[j]) {
        Basis next = V;
        next.impose(eq.first);
        next.impose(eq.second);
        solve(next, j - 1);
    }
}
int read_int(int lo, int hi) {
    int a;
    if (!(cin >> a) || a < lo || a > hi)
        throw runtime_error("Invalid input");
    return a;
}
void read_input() {
    int p = read_int(11, 19);
    int v = read_int(2, 3);
    init(p, v);
    h = read_int(6, 12);
    bound = read_int(5, 7);
    length_code = 2 * q + 2 + 2 * h;
    assert(2 * bound < q && length_code <= 60 && h > bound);
    for (auto &a : P)
        a = read_int(0, q - 1);
    int opposite = 0;
    for (int j = 0; j < h; ++j) {
        int a = read_int(0, q - 1), b = read_int(1, q / 2);
        int c = read_int(0, q - 1), d = read_int(0, q - 1);
        X[j] = enc(a, b);
        Y[j] = enc(c, d);
        R[j] = read_int(2, q - 1);
        assert(Y[j] && ev(P, X[j]) == product[Y[j]][Y[j]]);
        for (int k = 0; k < j; ++k)
            if (X[k] == X[j]) {
                assert(Y[k] == neg[Y[j]]);
                ++opposite;
                if (R[k] != R[j])
                    pairs.emplace_back(k, j);
            }
    }
    if (three_pair_sextic) {
        if ((q != 13 && q != 17) || h != 9 || bound != 6 || opposite != 3 || pairs.size() != 3)
            throw runtime_error("Invalid three-pair sextic domain");
    } else if (pairs.size() < size_t(bound - 2) || pairs.size() > 6) {
        throw runtime_error("Invalid opposite pair count");
    }
    for (int j = 0; j < 2 * q + 2; ++j)
        physical::weights[j] = read_int(1, q - 1);
    physical::matrix.resize(length_code);
    for (auto &row : physical::matrix)
        for (int j = 0; j < 2 * length_code; ++j)
            row[j] = read_int(0, q - 1);
    cin >> ws;
    assert(cin.eof());
}
void stage() {
    tuples = kept = polys = projected = 0;
    selected = take = 0;
    if (degree == 4) {
        for (int i = 0; i < q * q * q * q * q; ++i) {
            ++tuples;
            int b = i;
            Poly f(5);
            for (int &a : f) {
                a = b % q;
                b /= q;
            }
            submit(f, {1});
        }
    } else {
        n = 2 * degree - 2;
        take = min(degree - 1, int(pairs.size()) - (bound - degree));
        assert(three_pair_sextic ? take == degree - 3 : 2 * take > degree);
        equations();
        Basis V;
        V.size = n;
        for (int i = 0; i < n; ++i)
            V.rows[i][i] = 1;
        for (selected = 1; selected < (1 << pairs.size()); ++selected)
            if (__builtin_popcount(selected) == take)
                solve(V, int(pairs.size()) - 1);
    }
    cout << "NORM " << degree << " " << tuples << " " << kept << " " << polys << " " << projected
         << endl;
}
} // namespace
int main(int argc, char **argv) try {
    three_pair_sextic = argc == 2 && string(argv[1]) == "--three-pair-sextic";
    if (argc != 1 && !three_pair_sextic)
        throw runtime_error("Invalid checker mode");
    read_input();
    for (degree = 4; degree <= bound; ++degree)
        stage();
    cout << "COVER " << physical::masks << " " << physical::restrictions << " " << physical::lines
         << endl;
    return 0;
} catch (const std::exception &error) {
    std::cerr << error.what() << std::endl;
    return 1;
}
