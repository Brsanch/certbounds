# Two upper bounds from disjoint syndrome lines

The L2 profile `ternary_partial_spread_v1` excludes additive ternary
codes with (n,k,d) equal to (29,24,3) or (30,23,4), including distance
larger than d. Both proofs allow degeneracy. The checker reconstructs
two LP cases and verifies integer duals for both.

## Removing degeneracies

The syndrome map of a ternary stabilizer S has target S* of dimension
r = n−k. Each site supplies two columns. A dependency on fewer than d
sites gives a nonzero normalizer word there. The distance condition places
that word in S. Take a maximal collection of s nonzero words in S of
weight below d with pairwise disjoint supports. They are independent.
Off their union, syndromes annihilate those s words and lie in a space of
dimension at most r−s. Every set of at most d−1 remaining sites has all
its columns independent, since another dependency would enlarge the
collection.

Discard the union and project out the columns of t = d−3 further sites.
There are enough remaining sites even using s ≤ r, since
n−(d−1)r ≥ t+2 in both cases. The projection removes exactly 2t
dimensions. The L sites left define pairwise disjoint two-dimensional
spaces in dimension at most r−s−2t = 5−s. This uses the independence
of the t pivots together with any two further sites. In particular s ≤ 5.
We only need linear projection. No inherited commutation is assumed.

If s ≥ 1 then each of the L spaces consumes eight nonzero vectors
in dimension at most four. The simultaneous inequalities are

    s ≤ 5,    −(d−1)s − L ≤ −29,    8L ≤ 80.

Use multipliers 8(d−1), 8, 1. Their sum after multiplication has left
side zero and right side 40(d−1)−232+80, strictly negative in both cases.

## Incidences in the pure case

If s = 0 then L = 29. In a ternary five-space let hⱼ count projective
hyperplanes containing j of these lines. A hyperplane has 40 points
and meets each line in at least one. Each contained line adds three
further points. Thus 29+3j ≤ 40, or j ≤ 3. There are 121 hyperplanes.
Each line lies in 13 by taking the quotient by that line. Consequently

    Σ hⱼ = 121,    Σ j hⱼ = 377.

Three times the first equation minus the second has nonnegative
coefficients and right side −14. This proves the contradiction.

The profile uses the standard integer-row encoding for each leaf, with
a unit variable for normalization. The outer profile, both parameter
values n and k, the distance threshold and the ordered coefficient
arrays bind the two leaves to the artifact. Run
`.venv/bin/python scripts/certify_frobenius.py` to regenerate the proofs.
Earlier general upper bounds remain in the cell histories.
