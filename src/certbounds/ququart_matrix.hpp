// SPDX-License-Identifier: MIT
#pragma once

#include <array>
#include <cstdint>
#include <stdexcept>
#include <vector>

namespace spectrum {

// Four binary rows packed low to high. The bit (i,j) is at 4*i+j.
using Mat = std::uint16_t;
using Row = std::array<Mat, 9>;
inline constexpr Mat I = 0x8421;

inline void require(bool ok) {
    if (!ok) throw std::runtime_error("ququart spectrum invariant failed");
}

inline Mat tr(Mat a) {
    Mat b = 0;
    for (int i = 0; i < 4; ++i)
        for (int j = 0; j < 4; ++j)
            b |= ((a >> (4*i + j)) & 1) << (4*j + i);
    return b;
}

inline std::uint8_t right_action[65536][16];
inline Mat inv[65536];
inline std::vector<Mat> units, candidates;

inline Mat mul(Mat a, Mat b) {
    const auto& r = right_action[b];
    return r[a & 15] | (r[(a >> 4) & 15] << 4)
        | (r[(a >> 8) & 15] << 8) | (r[a >> 12] << 12);
}

inline void init_matrices() {
    for (unsigned a = 0; a < 65536; ++a) {
        // Invertibility is equivalent to no nonzero row mapping to zero.
        Mat b = 0;
        bool singular = false;
        for (unsigned x = 1; x < 16; ++x) {
            unsigned y = right_action[a][x & (x-1)] ^ ((a >> (4*__builtin_ctz(x))) & 15);
            right_action[a][x] = y;
            if (!y) singular = true;
            else if (!(y & (y-1))) b |= x << (4*__builtin_ctz(y));
        }
        if (!singular) {
            inv[a] = b;
            units.push_back(a);
        }
    }
    // Products require the complete right-action table, including inverses.
    for (Mat a : units) {
        require(mul(a,inv[a]) == I && mul(inv[a],a) == I);
        if (inv[a ^ I]) candidates.push_back(a);
    }
    require(units.size() == 20160 && candidates.size() == 5824);
}

}  // namespace spectrum
