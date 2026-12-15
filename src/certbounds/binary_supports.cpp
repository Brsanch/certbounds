// SPDX-License-Identifier: MIT
// Exhaustive binary ranks on whole sites. See docs/design/cut_rank.md.
#include <cstdint>
#include <iostream>
#include <string>

namespace {
using Word = std::uint64_t;
Word columns[120]{}, pivots[60]{};
std::uint64_t checked = 0;
int n, width;

// Each insertion changes only the formerly empty pivot it occupies.
// A dependent prefix has a dependent completion, so we can stop at once.
bool visit(int start, int left) {
    for (int site = start; site <= n - left; ++site) {
        int added[4];
        for (int j = 0; j < width; ++j) {
            Word v = columns[width * site + j];
            while (v != 0) {
                const int i = __builtin_ctzll(v);
                if (pivots[i] == 0) {
                    pivots[i] = v;
                    added[j] = i;
                    break;
                }
                v ^= pivots[i];
            }
            if (v == 0) return false;
        }
        if (left == 1) ++checked;
        else if (!visit(site + 1, left - 1)) return false;
        for (int j = 0; j < width; ++j) pivots[added[j]] = 0;
    }
    return true;
}
}  // namespace

int main() {
    int r, t;
    if (!(std::cin >> n >> r >> t >> width) || n < 2 || n > 30 ||
        (width != 2 && width != 4) || t < 1 || t > 11 ||
        r < width * t || r > width * n / 2) return 2;
    std::string row;
    for (int i = 0; i < r; ++i) {
        if (!(std::cin >> row) || row.size() != static_cast<std::size_t>(width * n)) return 2;
        for (int j = 0; j < width * n; ++j) {
            if (row[j] == '1') columns[j] |= Word{1} << i;
            else if (row[j] != '0') return 2;
        }
    }
    if (std::cin >> row) return 2;
    if (!visit(0, t)) return 1;
    std::cout << checked << '\n';
}
