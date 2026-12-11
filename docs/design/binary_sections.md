# The binary length-13 ceiling

The L2 profile `binary_sections_v1` excludes additive [[13,5,d]] codes
with d ≥ 4. The geometric starting point is
[arXiv:0908.1348, Sections 2–5](https://arxiv.org/abs/0908.1348).
We give a finite section test and an integral shadow argument.
The [binary stabilizer rows](binary_stabilizer_cases.md) already
exclude both impure cases and the even pure case by exact duals.

## From a pure code to a section

Each of the 13 sites supplies a pair of syndrome columns in V = GF(2)^8.
Write its line as the three nonzero vectors a,b,a+b. Every three lines
span six dimensions. A dependency would give a nonidentity normalizer
word on at most three sites. Commutation gives sum a∧b = 0, where the
wedge is the upper triangle of abᵀ+baᵀ. Every basis for a line gives
the same wedge over GF(2).

A nonzero linear functional on V indexes a nonzero stabilizer. Its
weight equals 13 minus the number h of whole lines in its kernel H.
The other 13−h crossing lines meet H in single points p. In coordinates
V = H ⊕ GF(2), write each crossing line as

```
(p,0), (y,1), (y+p,1).
```

The last column of the commutation equation gives sum p = 0. The
rest requires sum p∧y equal to the wedge sum of the h whole lines.
No point in H from one site can be a sum of points from two others.
In particular the singletons are distinct.

## Whole lines of rank seven

Suppose h ≥ 5 and the whole lines span H. Take three as coordinate
lines, using bit pairs (1,2), (4,8), (16,32). Choose a fourth leaving
their span. Its intersection with the span has nonzero components on
all three coordinate lines. Choose the first basis vector on each line
to be that component, giving 1+4+16 = 21, then use an outside point of
the fourth as the last basis vector 64. The fourth line is (21,64,85).

Enumerate further lines in increasing order. All three new points
must avoid the pair sums of the existing points, which include every
existing point. We may prune under permutations of the three coordinate
lines, changes of the second basis vector on each by addition of the
first, and the change 64 to 85. These are invertible and preserve the
first four lines. At each step keep the symmetries fixing the chosen
extra lines individually. For any completion take its lexicographically
least ordered list of extra lines under the group. A symmetry fixing
the prefix cannot send its next line lower, or the sorted image would
be smaller. The same reasoning applies to the sorted singleton list.

Enumerate the singletons from the remaining points. Reject a new pair
whose sum equals a point already used, and fix the last singleton by
the zero-sum condition. For a lift we may take the first y to be zero
by changing the basis vector outside H. For every other singleton p
keep one of y and y+p, representing the same line. Sums of outside points
on distinct crossing lines must avoid zero and **every** occupied point
in H. Equality at a third site violates three-line independence, and
equality at either contributing site would make the two lines intersect.

The recursion in `src/certbounds/sections.py` checks all four sums for
each pair and the wedge equation. After each choice, the residual wedge
must lie in the span of p∧e_i for the remaining singletons and the seven
coordinate vectors. Binary elimination rejects only residuals outside
that span. The final residual must vanish.

| Whole lines | Prefixes | Singleton lists tested for lifts | Surviving lifts |
| --- | ---: | ---: | ---: |
| 5 | 6 | 3985 | 0 |
| 6 | 123 | 360 | 0 |
| 7 | 154 | 0 | 0 |
| 8 | 0 | 0 | 0 |

A larger spanning configuration would contain an eight-line prefix
of rank seven. The counts are reproducibility checks. Replay repeats
the enumeration, rejecting any surviving lift or eight-line prefix.

## Rank six and the weight enumerator

Suppose instead that h ≥ 5 whole lines span a six-space W. Modulo
two lines, every other whole line projects bijectively onto the
two-dimensional quotient of W. At a fixed nonzero quotient value,
the points of these other lines have pairwise distinct components on
the first line. Otherwise two would sum to zero or a point of the
second line. There are only four components, so h ≤ 6. For h = 6
they exhaust the possibilities. No singleton lies in W, since at
quotient zero it lies in the span of two lines and at nonzero quotient
it would repeat a component. But seven points outside W in H cannot
sum to zero in H/W. This excludes h = 6.

Thus h ≤ 5. Each occurrence of h = 5 has a six-dimensional span W
contained in exactly three hyperplanes. All three contain precisely
those five lines, so A_8 is divisible by three. It is ≤ 42 or ≥ 45.
The parity coset has at most one singleton since its minimum pairwise
distance is four. If there is one, there is no weight-two member.
For each of these two shadow cases and each side of the A_8 split
the checker verifies a Farkas contradiction with A_1 through A_7 zero.
Together with the three initial duals this covers all additive codes.

The trusted L2 reduction comprises this argument, the section enumeration
and the integer row and dual checks. Regenerate the certificates with
`.venv/bin/python scripts/certify_short_codes.py` and replay with
`./certify verify-diff`.
