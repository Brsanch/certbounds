// SPDX-License-Identifier: MIT
#pragma once
#include "ququart_matrix.hpp"

#include <algorithm>
#include <map>
#include <utility>

namespace spectrum {

// Ordered list of sites. Positions 0,1 are the horizontal and vertical
// axes, respectively. The remaining sites are graphs, starting with I.
using Frame = std::array<Mat,11>;
using Frames = std::vector<Frame>;

inline Mat conjugate(Mat p, Mat m) {
    require(inv[p]);
    return mul(mul(p,m),inv[p]);
}

// Re-root a frame with a horizontal and b vertical. For a finite
// slope X use coordinates ((X+B)u,(X+A)u). For an infinite root
// replace the corresponding factor by I. The old vertical has slope I
// when neither new root is vertical.
inline Mat slope(const Frame& f, int a, int b, int j) {
    require(a != b && j != a && j != b);
    if (j == 1) return I;
    Mat top = b == 1 ? I : f[j] ^ f[b];
    Mat bottom = a == 1 ? I : f[j] ^ f[a];
    require(inv[top] && inv[bottom]);
    return mul(bottom, inv[top]);
}

// Similarity classes speed up searches for changes of coordinates.
// to_rep[x] lists all P carrying X to the class representative.
struct Similarity {
    std::array<Mat,65536> rep{};
    std::vector<std::vector<Mat>> to_rep{65536};
    std::array<unsigned,65536> colour{};

    Similarity() {
        for (Mat a : candidates) if (!rep[a]) {
            for (Mat p : units) {
                Mat x = conjugate(inv[p], a);
                rep[x] = a;
                to_rep[x].push_back(p);
            }
        }
        std::map<Mat,unsigned> labels;
        for (Mat a : candidates) {
            Mat id = std::min({rep[a], rep[a^I], rep[inv[a]], rep[inv[a]^I],
                               rep[inv[a^I]], rep[inv[a^I]^I]});
            require(id);
            colour[a] = labels.emplace(id, labels.size()).first->second;
        }
        require(labels.size() == 3);
    }
};

// Histograms of four-site types are only a filter. No frame is
// discarded until an actual linear equivalence is found.
using Signature = std::array<std::array<unsigned,3>,11>;

inline Signature signature(const Frame& f, int n, const Similarity& sim) {
    Signature counts{};
    for (int a = 0; a < n; ++a)
        for (int b = a+1; b < n; ++b)
            for (int c = b+1; c < n; ++c) {
                Mat normalize = inv[slope(f,a,b,c)];
                for (int d = c+1; d < n; ++d) {
                    Mat ratio = mul(normalize, slope(f,a,b,d));
                    require(inv[ratio] && inv[ratio^I]);
                    for (int j : {a,b,c,d}) ++counts[j][sim.colour[ratio]];
                }
            }
    return counts;
}

struct Marked {
    Frame sites;
    Signature counts;
};

inline bool equivalent(const Marked& src, const Marked& dst, int n, const Similarity& sim) {
    // Test all possible ordered images of the two axes and diagonal.
    // After rooting, conjugate the fourth slope, then test every other
    // slope under the SAME invertible change of basis.
    const auto& mark = dst.counts;
    const Mat x = src.sites[3];
    for (int a = 0; a < n; ++a) if (mark[a] == src.counts[0])
    for (int b = 0; b < n; ++b) if (b != a && mark[b] == src.counts[1])
    for (int c = 0; c < n; ++c) if (c != a && c != b && mark[c] == src.counts[2]) {
        const Mat normal = inv[slope(dst.sites,a,b,c)];
        Frame rooted{};
        for (int j = 0; j < n; ++j) if (j != a && j != b)
            rooted[j] = mul(normal, slope(dst.sites,a,b,j));
        for (int d = 0; d < n; ++d) {
            Mat y = rooted[d];
            if (mark[d] != src.counts[3] || sim.rep[x] != sim.rep[y]) continue;
            for (Mat change : sim.to_rep[y]) {
                Mat p = mul(inv[change], sim.to_rep[x].front());
                bool match = true;
                for (int j = 2; j < n && match; ++j) {
                    Mat image = conjugate(p, src.sites[j]);
                    match = std::find(rooted.begin(), rooted.begin()+n, image) != rooted.begin()+n;
                }
                if (match) return true;
            }
        }
    }
    return false;
}

inline Frames grow(const Frames& parents, int n, const Similarity& sim) {
    std::map<Signature,std::vector<Marked>> index;
    Frames next;
    for (Frame f : parents) {
        for (Mat x : candidates) {
            if (std::any_of(f.begin()+3, f.begin()+n-1, [x](Mat a){ return !inv[x^a]; }))
                continue;
            f[n-1] = x;
            Marked child{f,signature(f,n,sim)};
            auto key = child.counts;
            std::sort(key.begin(), key.begin()+n);
            auto& bucket = index[key];
            if (std::none_of(bucket.begin(), bucket.end(), [&](const Marked& rep) {
                    return equivalent(child, rep, n, sim);
                })) {
                bucket.push_back(child);
                next.push_back(f);
            }
        }
    }
    return next;
}

}  // namespace spectrum
