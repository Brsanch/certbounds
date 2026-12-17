// SPDX-License-Identifier: MIT
// Seven sites spanning ten dimensions with every five pairs independent.
// See docs/design/ternary_rank11.md for the kernel normalization.
#ifdef NDEBUG
#error "rank-eleven replay requires assertions"
#endif
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <map>
#include <utility>
#include <vector>

namespace {
constexpr int size = 59049;     // 9^5 cosets
using Map = std::array<int, 9>; // values on a + 3b for (a,b) in F_3^2
using Mask = std::uint64_t;
int plus[243][243]; // addition on five trits
int minus[size];

int add(int x, int y) { return plus[x % 243][y % 243] + 243 * plus[x / 243][y / 243]; }

// A-B must have trivial kernel.
bool separate(const Map& a, const Map& b) {
    for (int x = 1; x < 9; ++x)
        if (a[x] == b[x])
            return false;
    return true;
}

int maximum(Mask choices, const std::vector<Mask>& adjacent) {
    int best = 0;
    while (__builtin_popcountll(choices) > best) {
        int i = __builtin_ctzll(choices);
        choices &= choices - 1;
        int n = 1 + maximum(choices & adjacent[i], adjacent);
        if (n > best)
            best = n;
    }
    return best;
}

int syndrome[7][9];
unsigned char depth[size];

void visit(int first, int weight, int value) {
    if (depth[value] > weight)
        depth[value] = weight;
    if (weight == 4)
        return;
    for (int i = first; i < 7; ++i)
        for (int x = 1; x < 9; ++x)
            visit(i + 1, weight + 1, add(value, syndrome[i][x]));
}

using Frame = std::array<Map, 5>;
std::map<std::pair<int, int>, int> counts;

void check(const Frame& maps) {
    // Subtract the kernel word (u,v,u+M_0(v),...,u+M_4(v))
    // clearing the first two sites. Encode the last five in base nine.
    for (int x = 0; x < 9; ++x) {
        syndrome[0][x] = syndrome[1][x] = 0;
        int place = 1;
        for (int i = 0; i < 5; ++i, place *= 9) {
            syndrome[0][x] += place * minus[x];
            syndrome[1][x] += place * minus[maps[i][x]];
            syndrome[i + 2][x] = place * x;
        }
    }
    for (auto& d : depth)
        d = 5;
    visit(0, 0, 0);

    std::vector<int> points;
    for (int x = 1; x < size; ++x)
        if (depth[x] == 5 && x < minus[x])
            points.push_back(x);
    int n = static_cast<int>(points.size());
    assert(n < 64);
    std::vector<Mask> adjacent(n);
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < i; ++j) {
            int x = points[i], y = points[j];
            if (depth[add(x, y)] < 4 || depth[add(x, minus[y])] < 4)
                continue;
            adjacent[i] |= Mask{1} << j;
            adjacent[j] |= Mask{1} << i;
        }
    int best = maximum((Mask{1} << n) - 1, adjacent);
    assert(best <= 12);
    ++counts[{n, best}];
}

void extend(Frame& frame, int next, const std::vector<Map>& maps, int first) {
    if (next == 5) {
        check(frame);
        return;
    }
    for (int i = first; i < static_cast<int>(maps.size()); ++i) {
        int j = 0;
        while (j < next && separate(maps[i], frame[j]))
            ++j;
        if (j == next) {
            frame[next] = maps[i];
            extend(frame, next + 1, maps, i + 1);
        }
    }
}
} // namespace

int main() {
    for (int x = 0; x < 243; ++x)
        for (int y = 0; y < 243; ++y)
            for (int p = 1; p < 243; p *= 3)
                plus[x][y] += ((x / p + y / p) % 3) * p;
    for (int x = 0; x < size; ++x)
        minus[x] = add(x, x);

    Frame frame{};
    for (int x = 0; x < 9; ++x)
        frame[0][x] = x;
    std::vector<Map> maps;
    for (int a = 1; a < 9; ++a)
        for (int b = 1; b < 9; ++b) {
            if (b == a || b == minus[a])
                continue;
            int u[] = {0, a, minus[a]}, v[] = {0, b, minus[b]};
            Map m{};
            for (int x = 0; x < 9; ++x)
                m[x] = add(u[x % 3], v[x / 3]);
            maps.push_back(m);
        }
    assert(maps.size() == 48);
    extend(frame, 1, maps, 0);
    for (auto [key, count] : counts)
        std::printf("points %d clique %d frames %d\n", key.first, key.second, count);
}
