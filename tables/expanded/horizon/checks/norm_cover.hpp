// Physical exclusions for top-degree residuals. Included by higher_norm.cpp.
namespace physical {
using Vec = array<int, 120>;
using Rows = vector<Vec>;
Rows matrix;
int weights[40];
int64_t masks, restrictions, lines;

void add_row(Vec &a, const Vec &b, int c) {
    for (int j = 0; j < 2 * length_code; ++j)
        a[j] = (a[j] + c * b[j]) % q;
}

// Replace a basis by a basis for its intersection with a X + b Z = 0.
void constrain(Rows &rows, int pos, int a, int b) {
    auto value = [&](const Vec &x) { return enc(x[2 * pos] * a + b * x[2 * pos + 1], 0); };
    int k = 0;
    while (k < int(rows.size()) && !value(rows[k]))
        ++k;
    if (k == int(rows.size()))
        return;
    int inv = recip[value(rows[k])];
    for (int j = 0; j < int(rows.size()); ++j)
        if (j != k) {
            int c = value(rows[j]);
            if (c)
                add_row(rows[j], rows[k], neg[inv * c % q]);
        }
    rows.erase(rows.begin() + k);
}
void zero(Rows &rows, int pos) {
    constrain(rows, pos, 1, 0);
    constrain(rows, pos, 0, 1);
}

void scan(const Rows &rows, int index, Vec word, bool seen) {
    if (index < int(rows.size())) {
        for (int c = 0; c < (seen ? q : 2); ++c) {
            if (c)
                add_row(word, rows[index], 1);
            scan(rows, index + 1, word, seen || c);
        }
        return;
    }
    if (!seen)
        return;
    ++lines;
    int weight = 0;
    for (int j = 0; j < 2 * length_code; j += 2)
        if ((word[j] || word[j + 1]) && ++weight >= q + bound)
            return;
    throw runtime_error("Low-weight physical word");
}

// Visit each possible zero subset once. Neighboring subsets share pivots.
void restrict_group(const Rows &rows, int first, int end, int need) {
    if (!need) {
        ++restrictions;
        scan(rows, 0, {}, false);
        return;
    }
    for (int pos = first; pos <= end - need; ++pos) {
        Rows sub = rows;
        zero(sub, pos);
        restrict_group(sub, pos + 1, end, need - 1);
    }
}

// At the top defect all h blocks are singletons. Some disjoint group
// contains at most floor(limit/groups) of the old nonzero symbols.
void exclude(const Poly &psi, const Poly &w, const Poly &K, int lead) {
    if (!three_pair_sextic && !((q == 13 && h == 10 && bound == 6) || (q == 17 && h == 12 && bound == 7)))
        throw runtime_error("Unsupported physical cover");
    int old = 2 * q + 2;
    int phase = 0;
    for (int x = 0; x < q && !phase; ++x)
        for (int y = 0; y < q && !phase; ++y)
            if (nrm(enc(x, y)) == lead)
                phase = enc(x, y);
    assert(phase);
    // Python verifies stability of the physical span under i. Multiplication
    // by c carries phase a to a*c/bar(c) and preserves every physical zero.
    for (int a = 1; a < order; ++a)
        if (nrm(a) == lead) {
            bool reached = false;
            for (int c = 1; c < order; ++c)
                if (product[a][c] == product[phase][conjtable[c]]) {
                    reached = true;
                    break;
                }
            assert(reached);
        }
    Rows V = matrix;
    int j = 0;
    for (int x = 0; x < q; ++x)
        for (int y = 1; y < q; ++y) {
            if (ev(P, x) != y * y % q)
                continue;
            assert(j < old - 2);
            int z = product[phase][ev(K, x)], r = z % q, t = z / q;
            int u = ev(psi, x), v = -2 * y * ev(w, x);
            // (r+it)(X-iZ/weight) = (u+iv)(X+iZ/weight).
            constrain(V, j, weights[j] * (r - u), -nu * (t + v));
            constrain(V, j, weights[j] * (t - v), -r - u);
            ++j;
        }
    assert(j == old - 2);
    int groups = three_pair_sextic ? 2 : 3;
    int width = old / groups, limit = q + bound - 1 - h;
    for (int mask = 0; mask < (1 << h); ++mask) {
        Rows R = V;
        for (int k = 0; k < h; ++k)
            zero(R, old + 2 * k + ((mask >> k) & 1));
        ++masks;
        for (int g = 0; g < groups; ++g)
            restrict_group(R, g * width, (g + 1) * width, width - limit / groups);
    }
}
} // namespace physical
