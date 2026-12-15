# Additive ququart Singleton exclusions

The L2 checker `ququart_additive_spectrum_v1` lowers 27 upper bounds by one.
The scope is unassisted binary-additive ququart stabilizers. For positive
$k$ we allow degenerate codes. At $k=0$ the distance is the minimum nonzero
stabilizer weight. Independent lower certificates meet 16 of the ceilings.
The proof uses no assumption of linearity over a larger field.

Put $n=g+t$ and $k=g-t$. In each row the new bound is $d\le t$. The
first value of $t$ in the row suffices by shortening. The last value
limits the registry profile to the improved cells.

| $g$ | $t$ in this profile | First excluded $(n,k,d)$ | Reason |
|---:|---:|---|---|
| 6 | 4 | (10,2,5) | Insufficient extensions of three rows |
| 7 | 5–7 | (12,2,6) | Alternating system has zero kernel |
| 8 | 5 | (13,3,6) | Five-row evaluation supports |
| 9 | 5–9 | (14,4,6) | Five-row evaluation supports |
| 10 | 4–6 | (14,6,5) | Four-row evaluation supports |
| 11 | 7–11 | (18,4,8) | Too many points on the line |
| 12 | 5–7 | (17,7,6) | Five-row evaluation supports |
| 13 | 5–10 | (18,8,6) | Too many points on the line |

## Reduction including degeneracy

A symbol is a binary four-vector with a nondegenerate alternating pairing.
For Pauli labels $(a,b)$ over $\mathbb F_4$ the pairing is the binary trace
of $ab'+a'b$. The stabilizer label space $S$ is isotropic for the sum of
these pairings. It has binary dimension $2(n-k)=4t$ since each independent
binary check halves the dimension of the code space.

Suppose $d\ge t+1$. Let $r(D)$ be the rank of restriction of $S$ to
a set $D$ of $t$ sites. The subspace of $S^\perp$ supported on $D$ has
dimension $4t-r(D)$ by nondegeneracy. For $k=0$ it vanishes by the distance
condition and self-duality. For $k>0$ every such word lies in $S$ because
the distance bounds the weight in $S^\perp\setminus S$. Isotropy gives the
reverse inclusion on that support. Counting the kernel of restriction to
$D^c$ now gives $r(D)=r(D^c)$.

Disjoint $t$-sets $D,E$ have equal rank by monotonicity applied to both
complements. For $k>0$ and any $j$ outside $D$, choose $E$ disjoint from
$D\cup\{j\}$, possible since $n\ge 2t+1$. Then
$r(D)\le r(D\cup\{j\})\le r(E^c)=r(E)=r(D)$.
Thus every other generator column lies in the span of those on $D$.
Its rank is $4t$ in both distance conventions.

Consequently each projection to $t$ sites is bijective. Restricting one
symbol to zero and deleting it preserves isotropy and gives bijective
projections onto each $t-1$ of the remaining sites. This reduces $n,t$ by
one and preserves $g$. Below we work only at the first $t$ for each $g$.

## Covering the binary arrays

Take a generator in systematic form $[I\mid A]$, where $A$ has $t$ rows
and $g$ columns of four-by-four binary blocks. Every square block subarray
is invertible, since adding the systematic sites of the omitted rows
makes a projection onto $t$ sites. We may change the basis of any site.
For row symbols the change $x\mapsto xQ$ replaces the local form $K$
by $Q^{-1}KQ^{-\mathsf T}$. We allow every nonsingular alternating form
throughout. We may also change the generator row basis. Right-normalize
each graph column by the inverse of its first block. Left-normalize each
block row by its new first block inverse and compensate on its systematic
site. This leaves identity blocks on both borders. With the ordered sites
fixed, the only remaining transformations act by simultaneous conjugation.
Indeed preservation of systematic sites forces block row changes $P_i$
and column changes $Q_j$, and the identity borders give $P_i Q_1=P_1 Q_j=I$.

### Two rows and the choice of axes

In the generator column space take the quotient by the sum $U$ of $t-2$
chosen systematic four-spaces. The $g+2$ surviving four-spaces are pairwise
complementary in binary dimension eight. Any ordered triple can be made
horizontal, vertical and diagonal. The other spaces are graphs $(x,M_j x)$
with invertible slopes and invertible pairwise differences. Include the
diagonal as $M_1=I$.

`ququart_spreads.hpp` grows such sets one member at a time in these
coordinates. Starting with three sites, it tries every invertible binary
matrix with invertible difference from all existing finite slopes.
Of the 65,536 matrices, 20,160 are invertible and 5,824 also differ
invertibly from $I$. Removing a site and then extending a representative
of the smaller set covers every orbit, since any linear equivalence of
the smaller set carries a possible extension with it.

A discarded set must match a retained set by an actual linear map.
For new finite axes of slopes $A,B$ use
$(x,y)\mapsto(y+Bx,y+Ax)$. This sends the graph of $A$ to horizontal
and $B$ to vertical. For a vertical root replace the component vanishing
on it by $x$. Make the chosen third graph diagonal by multiplying the
second component by its slope inverse. Finally check that one simultaneous
conjugation matches the entire set. The histogram filter only selects
pairs for comparison. Even missed matches would merely retain extra sets.

For an actual array, fix an isomorphism onto the chosen representative.
**Use the original sites mapping to the representative's two axes** as
the first two systematic sites. Their sum complements $U$, so the given
quotient isomorphism extends on that complement, with separate bases for
the summands of $U$. This step needs no transitivity on pairs. Parametrize
each graph by its first component. Its top blocks are now $I,M_j$.
Normalize the lower rows on the diagonal graph as above. The resulting
lower rows all share exactly the same graph labels.

### Lifts and pairs

For each list of slopes $M$, `ququart_spectrum.cpp` enumerates labelled
third rows $N$ with $N_1=I$. A new graph column must be independent of
every earlier pair of base sites in the first three rows. For finite
indices $i,k$ eliminate their first two blocks from column $j$. The
remaining third block is

$$
 R_N(j)=N_j+N_i+(N_i+N_k)(M_i+M_k)^{-1}(M_i+M_j).
$$

Use $M_i=N_i=0$ for the horizontal site. For a vertical site paired with
a finite site $k$, the residual is $N_j+N_k$. The first three base sites
force invertible differences from $0,I,M_j$. Bit sets intersect these
tests and all further pair tests. Only identical ordered prefixes reuse
results.

Two rows $N,P$ can coexist only if every four base sites still sum
directly. Eliminate the first two of the four in the same way. On the
last two sites the slopes $R_P(j)R_N(j)^{-1}$ must differ invertibly.
Selections involving an added systematic site reduce to the tests on
fewer rows. Equal lower rows would already violate a two-row minor.
Thus the $t-2$ extra rows give a clique. We only need this necessary
condition, even where a larger minor has yet to be checked.

The first four levels of size 4 through 7 retain 3, 22, 341 and 3,731
sets. The rest of the replay gives the following totals.

| $g$ | Retained sets | Nonempty lists | Rows | Edges | Triangles |
|---:|---:|---:|---:|---:|---:|
| 6 | 9,372 | 435 | 80,931 | skipped | skipped |
| 7 | 5,663 | 214 | 48,648 | 1,190 | 580 |
| 8 | 1,777 | 7 | 12,682 | 175 | 175 |
| 9 | 817 | 4 | 8,416 | 60 | 80 |

## Two local obstructions

Write $K_i$ for the form at graph site $i$ and $D_a$ for the form at
axis $a$. The $(a,b)$ block of the zero Gram matrix requires

$$
 \sum_i A_{ai}K_i A_{bi}^{\mathsf T}=\delta_{ab}D_a .
$$

Off-diagonal blocks give homogeneous equations in six binary variables
per graph site, one per upper-triangular entry above the diagonal. The
diagonal blocks determine the axis forms. For $g=7$ each of the 580
triangles gives five rows. Every system has rank 42, forcing all seven
graph forms to vanish. The order of the last three rows only permutes
the equations or transposes blocks.

For $g=6$ test each of the 80,931 third rows. Across their off-diagonal
kernels, 611,306 assignments are tested. Only 3,413 have all six graph
forms and all three forced axis forms nonsingular. Fix one of these.
On the nine old sites the first twelve binary rows form $[I_{12}\mid A]$.
A linear combination of the four proposed new rows restricts there to
$(0,x)$, with the six graph symbols $x$ orthogonal to the old rows.
The kernel of $A\,\mathrm{diag}(K_i)$ on $x^{\mathsf T}$ has dimension 12.
The graph part of a nonzero combination must be nonzero since each
block in the new row is invertible.

On **every** four of the old sites the projected sixteen rows must be
independent. Thus $(0,x)$ must avoid the projected old span on each of
the 126 choices. `ququart_local.hpp` computes four parity checks for that
span and eliminates all 12-bit kernel coordinates annihilated by all four
checks on any choice. The 15 nonzero combinations would require 15
distinct survivors. The numbers of assignments with 0, 1, 2 and 3
survivors are 3,397, 0, 8 and 8. None has more.

## From small arrays to evaluation codes

For $g=8$ check every triangle and for $g=9$ check every edge. In each
case the binary span of the second-row blocks is checked to be a field
of order 16 under matrix operations, including identity, commutativity,
closure and inverses. The four-dimensional binary symbol space has
dimension one over this field. All extra blocks belong to the same field.
Writing the blocks as scalars, the checker verifies
$A_{ij}^{-1}=1+u_i v_j$ with $v_j=M_j^{-1}+1$, $u_1=0$, $u_2=1$ and
distinct factors computed from the second column.

Here is the scalar criterion used to extend this check. In a normalized
scalar array the matrix of **entrywise** reciprocals has rank two exactly
when it has the form above. Subtract the first row of ones to obtain the
rank-one remainder. Nonzero two-row minors force distinct $u_i$ and
distinct $v_j$, as inversion of the four entries preserves nonvanishing
of a two-by-two determinant. Thus the systematic points $p_i=(u_i,1)$
and graph points $q_j=(1,v_j)$ on the projective line are all distinct.
The cross determinants $[p_i,q_j]=1+u_i v_j$ are nonzero.

Evaluate homogeneous polynomials of degree $t-1$ on these points.
The polynomial $\prod_{\ell\ne i}[p_\ell,X]$ vanishes on every other
systematic point. Dividing by its value at $p_i$ gives the systematic
interpolation basis. Its value at $q_j$ is the product of a row factor,
a column factor and $1/[p_i,q_j]$. Independent site multipliers absorb
the factors, giving the required projective generalized Reed–Solomon
(GRS) array. Conversely this calculation works for any ordering of
the evaluation points. Bilinearity of determinants gives reciprocal rank
at most two and a nonzero two-by-two minor gives equality.

For $t\ge4$ and $g\ge9$ select any four rows and nine graph columns,
including rows 1 and 2 and columns 1 through 5. The smaller normalized
array inherits the minor conditions, hence is equivalent to GRS by the
edge check. Reorder its evaluation points to match the given ordered
sites and normalize systematically over the field. By the identity-border
argument the blocks of the original selection lie in one conjugate of
the multiplication field. Its reciprocal rank is two.

All these selections share five distinct blocks in row 2. At least one
generates the entire field algebra over the binary field, since all proper
subfields are contained in the field of order four. This one fixed matrix
therefore generates the same field in every selection. They cover all
entries. Each reciprocal minor on rows $1,2,i$ and columns $1,2,j$ vanishes
in such a selection. Elimination using the nonsingular leading two-by-two
minor proves global reciprocal rank two. The whole array is GRS, requiring
at most 17 points. This already excludes the two length-18 base cases.

## Alternating forms on the line

`ququart_moments.py` uses the field defined by $z^4+z+1$. At every
point evaluate the degree $t-1$ monomials, each multiplied by each of the
four binary basis elements. This gives $4t$ binary generator rows. For each
pair of rows impose zero total pairing, again with six unknown bits per
site. In the equation from symbols $x,y$ the coefficient at bit $i<j$
is $x_i y_j+x_j y_i$. Of 64 local forms, 28 have zero radical. Site
multipliers can be absorbed in the forms by congruence.

For $t=5$ use all 17 points and assign zero forms at deleted sites.
For $t=4$ at length 14 a projectivity carries the three omitted points
to infinity, zero and one. Indeed the first two representatives give a
basis and both coordinates of the third are nonzero, so rescale the
basis. Substitution preserves the polynomial space, with changes of
point representatives absorbed in local multipliers.

Both binary kernels have dimension 16. Enumerate all 65,536 vectors in
each, retaining only forms that are zero or nonsingular at each site.
Count by the number of nonsingular sites.

| Rows | Evaluation points | Support size and multiplicity |
|---:|---:|---|
| 5 | 17 | 0 × 1, 16 × 170 |
| 4 | 14 | 0 × 1, 11 × 200, 12 × 150, 13 × 360 |

This excludes support sizes 13, 14 and 17 for five rows and 14 for four
rows. With the local obstructions and shortening, this covers the table.

## Replay and trust

Run `.venv/bin/pytest -q tests/test_ququart_spectrum.py tests/test_ququart_moments.py`
to check the finite proof, all 27 certificates and failure cases.
`.venv/bin/python scripts/certify_ququart_spectrum.py` generates the
integer duals and installs stricter bounds, retaining the earlier
Singleton proofs in history. The profile binds the excluded distance
$t+1$ to an additional general exact LP contradiction for $d\ge t+2$.
The certificate digest of the LP rows covers this latter system. The
finite computation runs separately and is required for acceptance.

The replay uses the mathematical reductions above, Python, the existing
finite-field and exact dual checkers, and a GCC or Clang C++17 compiler
named `c++`. It regenerates all lists from binary arithmetic without
external data and caches a successful replay per process. Census totals
are regression checks. Each obstruction is checked directly on the
enumerated objects. The L2 result carries no claim of Lean verification
or priority.
