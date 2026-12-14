// SPDX-License-Identifier: MIT
// Exact column ranks for all t-site supports. See docs/design/ternary_supports.md.
#include <cstdint>
#include <iostream>
#include <string>

struct Column {
    uint32_t one = 0, two = 0;
    Column negate() const { return {two, one}; }
    Column add(Column b) const {
        const uint32_t az = ~(one | two), bz = ~(b.one | b.two);
        return {(one & bz) | (az & b.one) | (two & b.two),
                (two & bz) | (az & b.two) | (one & b.one)};
    }
};

Column columns[60], pivots[30];
int n;
uint64_t checked = 0;

// Only the newly occupied pivot changes. Its first nonzero entry is one.
int insert(Column x) {
    while (x.one | x.two) {
        int i = __builtin_ctz(x.one | x.two);
        if ((x.two >> i) & 1)
            x = x.negate();
        if (!pivots[i].one) {
            pivots[i] = x;
            return i;
        }
        x = x.add(pivots[i].negate());
    }
    return -1;
}

bool visit(int start, int left) {
    for (int j = start; j <= n - left; ++j) {
        int a = insert(columns[2*j]);
        int b = insert(columns[2*j+1]);
        if (a < 0 || b < 0)
            return false;
        if (left == 1)
            ++checked;
        else if (!visit(j+1, left-1))
            return false;
        pivots[b] = {};
        pivots[a] = {};
    }
    return true;
}

int main() {
    int r, t;
    if (!(std::cin >> n >> r >> t) || n < 2 || n > 30 || t < 1 || t > 11 || r < 2*t || r > n)
        return 2;
    std::string row;
    for (int i = 0; i < r; ++i) {
        if (!(std::cin >> row) || row.size() != static_cast<size_t>(2*n))
            return 2;
        for (int j = 0; j < 2*n; ++j) {
            if (row[j] == '1')
                columns[j].one |= uint32_t(1) << i;
            else if (row[j] == '2')
                columns[j].two |= uint32_t(1) << i;
            else if (row[j] != '0')
                return 2;
        }
    }
    if (std::cin >> row)
        return 2;
    if (!visit(0, t))
        return 1;
    std::cout << checked << '\n';
}
