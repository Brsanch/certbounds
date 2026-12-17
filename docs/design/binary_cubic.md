# Seven binary additive distance bounds from cubic signs

The profile `binary_cubic_v1` applies to unassisted binary additive
stabilizers, including degenerate codes. Write $m=n-k$ for the binary
dimension of the stabilizer. Each row excludes **every** distance at
least $d$. The result concerns additive stabilizers only.

| $n$ | $k$ | $m$ | excluded from $d$ | upper bound |
|---:|---:|---:|---:|---:|
| 25 | 11 | 14 | 6 | 5 |
| 25 | 13 | 12 | 5 | 4 |
| 26 | 9 | 17 | 7 | 6 |
| 26 | 12 | 14 | 6 | 5 |
| 26 | 14 | 12 | 5 | 4 |
| 27 | 10 | 17 | 7 | 6 |
| 28 | 11 | 17 | 7 | 6 |

## Replay and scope

[The entry point](../../src/certbounds/binary_cubic.py) checks the
parameters, replays the weighted inequalities for every weight, checks the
finite alternatives below, and hashes a canonical JSON transcript of the
profile, parameters, integer multipliers, coefficient residuals and finite
comparisons. It caches successful results by parameters and multiplier file
contents in the current process. The
[replay modules and multiplier files](../../src/certbounds/cubic/) use
Python integers and exact fractions. They require no solver, external
data or network access. The mathematical reductions in this document
are part of the argument. The replay checks their finite arithmetic.

For example, from the repository with the package installed, run

```python
from certbounds.binary_cubic import TARGETS, census_sha256

for target in TARGETS:
    print(target, census_sha256(*target))
```

### Character equations

Suppose the distance is at least the threshold in the table. Let $S$ be
the stabilizer in $n$ binary symplectic planes, $N=2^m$, and let $A_i$
and $B_i$ count the words of Pauli weight $i$ in $S$ and $S^\perp$.
Isotropy and distance give $D_j=B_j-A_j=0$ for $j<d$, allowing
nonzero stabilizers at those weights. Write $L=\sum_{1\le j<d}A_j$.
Whenever we obtain $L=0$, the perpendicular has minimum weight at least
$d$. We call this purity through the threshold.

Pairing an error with $S$ gives its syndrome in $S^*$. The parity
$p(s)=\operatorname{wt}(s)\bmod 2$ is linear on $S$, since the polar of the nonzero indicator at one site is the
symplectic form. Write $C_j$ for the number of weight-$j$ errors with
syndrome $p$. We distinguish even checks ($p=0$) and mixed parity
($p\ne0$, equivalently $C_0=0$). Define

$$
K_j(i)=[z^j](1+3z)^{n-i}(1-z)^i.
$$

At a zero site the three single-error character signs sum to three,
and elsewhere they sum to minus one. Multiplying over sites gives
$K_j(i)$ as the character sum over weight-$j$ errors on a check of
weight $i$. Summing over $S$ selects the zero syndrome. Inserting the
sign of $p$ selects syndrome $p$. Thus

$$
N B_j=\sum_i A_i K_j(i),\qquad N C_j=\sum_i (-1)^i A_i K_j(i).
$$

Put $f(s)=\lfloor\operatorname{wt}(s)/2\rfloor\bmod 2$ and define

$$
U_j=\sum_i A_i (-1)^{\lfloor i/2\rfloor}K_j(i),\qquad
V_j=\sum_i A_i (-1)^{i+\lfloor i/2\rfloor}K_j(i).
$$

For a Boolean function $g$ write $F_g(\lambda)=\sum_s(-1)^{g(s)+\lambda(s)}$.
Then $U_j$ sums the Walsh values of $f$ over all weight-$j$ error
syndromes with multiplicity, and $V_j$ uses their translates by $p$.
In mixed parity, $(U_j+V_j)/N$ and $(U_j-V_j)/N$ sum the **normalized**
signed averages over the even and odd halves respectively. On an affine
space, translating the origin multiplies each Walsh value by a sign.
The normalized transform divides by the domain size. Its squared
magnitudes sum to one by character orthogonality. Its value at zero,
the bias, is one minus twice the relative weight.

### Integer certificates

The files `n{n}k{k}.json` supply one dictionary of multipliers per case.
[duals.py](../../src/certbounds/cubic/duals.py) builds $N$ times each
coefficient of $A_i$ using the character equations. Constants multiply
$A_0=1$. Equality rows have unrestricted multipliers. All multipliers
on nonnegative rows must be nonnegative. These include the $C_j$, except
that mixed parity may use $C_0=0$ as an equality. The row `even` counts
odd checks and vanishes in the even branch. A `level` row fixes the
specified bias or moment by equality.

For six cells [characters.py](../../src/certbounds/cubic/characters.py)
specifies a target $T$ and tests every coefficient of

$$
\text{den}\,T - c A_0 - \sum_r b_r R_r \ \ge\ 0
$$

with $c$ given by the entry `A0`, positive denominator `den`, and the
remaining entries $b_r$ on rows $R_r$. Thus $T\ge c/\text{den}$.
For a count to be bounded above, the target uses its negative.
For $(25,13)$, [twelve.py](../../src/certbounds/cubic/twelve.py) instead
adds the negation of each required integer conclusion to its hypotheses.
Each combination of rows has nonpositive coefficients and a strictly
negative coefficient at $A_0$, which is impossible. The checker generates
the cases and allowed hypotheses itself. The data only give multipliers.

## Common reductions

### Cubics of small weight

The function $f$ has Boolean degree at most three. Modulo four a binary
linear form is the sum of the selected input bits minus twice the sum
of their pair products, by expanding XOR. Each site with bits $x,y$
contributes $x+y-xy$ as an integer. Products of the quadratic terms
drop out modulo four. Subtract the analogous lift of the parity bit.
The resulting multilinear polynomial has even coefficients by uniqueness
of multilinear interpolation modulo two. Division by two gives $f$.

For a quadratic of polar rank $2t$, split the alternating form into
$t$ paired products and radical variables. Translate the paired bits
to remove their linear terms. A nonconstant radical character balances
the function, otherwise the absolute bias is $2^{-t}$ by multiplication.
This applies after any linear twist. The Walsh support consists of
frequencies agreeing with the radical character, an affine space of
dimension $2t$. The normalized sum of absolute Walsh values is $2^t$.
In particular the only positive quadratic relative weight below $3/8$
is $1/4$, a product of two independent affine bits.

Let $g$ be any Boolean cubic (degree at most three) of positive weight
$w<M/4$ on $M$ points. We use this result only on at least six bits.
Its period group has size $R$ dividing $w$. Counting ordered pairs
with opposite values shows that the weights of all derivatives
$g(s)+g(s+t)$ sum to $2w(M-w)$. This is strictly below
$(M-R)3M/8$. Indeed $R\le w$ for $w\le M/8$, while for $M/8<w<M/4$
the power of two $R$ divides $M/4-w$. Substitution gives the strict
inequality in both intervals. Some positive derivative is therefore
a product $uv$ of two affine bits on the quotient by its direction.
Taking $x$ along that direction gives

$$
g=xuv+h(u,v,z),\qquad
w=M/8+2\big(\operatorname{wt} h_{00}+\operatorname{wt} h_{01}
                      +\operatorname{wt} h_{10}\big).
$$

The four $z$-slices of $h$ share a cubic part and have affine sum, the
coefficient of $uv$. We may add this sum to $x$, making the fourth
slice equal to the sum of the first three.

A nonzero cubic of relative weight below $3/16$ is the indicator of an
affine subspace of codimension three. In fact every nonzero derivative
has relative weight below $3/8$ by the triangle inequality, hence exactly
$1/4$. On quotienting by periods, let $a$ be the weight on $Q$ points.
Then $8a(Q-a)=Q(Q-1)$, so $(Q-2a)^2=Q(Q+1)/2$. As $Q>1$ is a power of
two, $Q+1$ is an odd square. The two positive even factors of $Q$
differing by two must be 2 and 4. Thus $Q=8$, $a=1$.
In particular any nonzero cubic has relative weight at least $1/8$.

The first three slice weights, normalized separately, sum to less than
$1/2$. This leaves two forms.

* If one slice is zero, all are quadratic, so at most one of the three
  is nonzero. Call it $q$, allowing $q=0$. Select the exceptional point
  (any of the three when $q=0$) and $(1,1)$ by an affine bit $\beta=1$.
  Choose another affine bit $\gamma$ equal to zero and one respectively
  there. Then $g=\beta(x\gamma+q)=\beta Q_0$, with $Q_0$ independent of
  $\beta$. On $\beta=1$ the weight is below half. Hence in affine
  coordinates $Q_0$ is a sum of $t\ge1$ paired products. The function
  uses $r=1+2t$ bits, with $w=M/4-M/2^{t+2}$. At the linear part of
  $\beta$ the Walsh magnitude is $2w$. At every other nonzero frequency
  it is at most $M/2^{t+1}$, by splitting over $\beta$.
* Otherwise a smallest slice has relative weight below $3/16$, so it is
  a point indicator on three bits of $z$. Every other displayed slice
  has weight below $1/4$. In an unused direction its derivative is affine,
  since the cubic part is shared, and too small to be nonzero. Thus
  all three are point indicators on the same three bits. Translate
  those bits by an affine function of $(u,v)$ to bring the three
  points to zero. This is possible because three distinct points in
  the affine plane form an affine basis. Absorb the new affine slice
  sum into $x$. Now $g$ is a sum of two zero indicators on independent
  three-bit blocks, after complementing bits in $xuv$. Its weight is
  $7M/32$, it uses six bits, and its nonzero-frequency magnitudes are
  at most $3M/16$. Indeed one signed indicator has normalized transform
  $3/4$ at zero and $-1/4$ elsewhere, and the transforms multiply.

We also allow the zero function. For a function of $r$ affine bits
the transform vanishes outside the span of their linear parts by
summation over the common kernel. [common.py](../../src/certbounds/cubic/common.py)
generates these possibilities.

### Packing single syndromes

If the perpendicular has no nonzero word of weight at most four,
all errors of weights zero through two have distinct syndromes.
Let $X$ be the $3n$ single syndromes. Unordered pairs of distinct
elements of $X$ give precisely the single and double syndromes, each
once. A same-site pair gives the third symbol and a different-site pair
specifies a unique double. Thus any affine $r$-space contains at most
$h(r)$ members of $X$, where $h$ is the greatest integer satisfying
$\binom h2\le 2^r-1$.

We will also use the sharper bounds 9 in dimension six and 13 in
dimension seven. If there were 10 or 14 points respectively, translate
one to zero. Dependencies on the remaining columns form a binary
linear code of length 9 or 13, dimension at least 3 or 6, and distance
at least five. A three-column dependency would repeat a pair sum using
zero. Removing the support of a minimum word of weight $b$ loses one
dimension, as it is the only nonzero word supported there. The residual
distance is at least $\lceil b/2\rceil$, since two lifts differing by
that word have combined weight $b$ plus twice their residual weight.
Iterating requires $5+3+2>9$ positions in the first case. In the
second, distance six or greater needs at least $6+3+2+1+1+1>13$.
Distance five leaves eight positions, dimension at least five and
distance at least three. The disjoint radius-one balls require
$32\cdot9>256$ words.

### A forbidden shortening

Suppose a ten-dimensional stabilizer on 24 sites projects onto every
three sites and its nonzero weights belong to $16,18,20,22$. In general
an $m$-dimensional space on $n$ sites projecting onto every $t$ sites
has nonzero weight counts $a_i$ satisfying

$$
\sum_i a_i\binom{n-i}{j}=\binom nj(2^{m-2j}-1),\qquad 0\le j\le t.
$$

This counts nonidentity checks with $j$ marked zeros. The first
four equations uniquely determine the four counts by polynomial
interpolation on distinct weights. Shortening at a site means keeping
the checks zero there, then deleting that site. The resulting space
has dimension eight and projects onto every two remaining sites.
Fixing its last count $b$ leaves three independent equations for three
unknowns. Substitution gives

| sites | 16 | 18 | 20 | 22 |
|---:|---:|---:|---:|---:|
| 24 | 459 | 168 | 324 | 72 |
| 23 | $159-b$ | $24+3b$ | $72-3b$ | $b$ |

Here $0\le b\le24$. On the original space $f$ has weight 240, so the
small cubic classification gives $\beta Q_0$ of quadratic rank eight
on a nine-dimensional hyperplane $\beta=1$. Each shortening has cubic
weight $24+4b>0$, so intersects that hyperplane in dimension seven or
eight. Restricting an alternating form loses at most two ranks per lost
dimension. The quadratic weight is therefore at least 48, with equality
only in dimension seven at rank four. But the average is
$(168\cdot6+72\cdot2)/24=48$ by counting additional zeros. Every
intersection must attain equality. Each direction space contains
the radical line of $Q_0$, since otherwise its image in the nonsingular
eight-dimensional quotient is a hyperplane of rank six. This gives
a nonzero direction vanishing at every site, a contradiction.

## The first-moment arguments

### Length 26, dimension 14

Here $N=4096$. The four coefficient tests give

$$
1689L\le468,\qquad -V_0\ge2144,\qquad
5U_1\ge32448,\qquad U_1\ge10880\quad\text{if }V_0=-2304.
$$

Thus $L=0$ and single syndromes obey the packing bound. Put $g=f+p+1$.
Its weight is at most 976 since $F_g(0)=-V_0$. Also $g(0)=1$.
We have $U_1=-\sum_{a\in X} F_g(p+a)$. Zero frequency contributes
nonpositively. In the product case at most $h(r)$ terms are nonzero
by packing in the translated support space. Hence the upper bound is
$2w+(h(r)-1)N/2^{t+1}$. In the two-indicator case use $h(6)3N/16$.

| Form | $w$ | $r$ | $h(r)$ | upper bound on $U_1$ |
|---|---:|---:|---:|---:|
| $t=1$ | 512 | 3 | 4 | 4096 |
| $t=2$ | 768 | 5 | 8 | 5120 |
| $t=3$ | 896 | 7 | 16 | 5632 |
| $t=4$ | 960 | 9 | 32 | 5888 |
| two indicators | 896 | 6 | 11 | 8448 |

The product bounds violate the third inequality. The last row has
$V_0=-2304$ and violates the fourth.

### Length 26, dimension 12

Here $N=16384$. For even checks put
$P(i)=(i-16)(i-18)(i-20)(i-22)(26-i)$. Direct expansion gives

$$
NP(i)=\sum_{j=0}^5 c_j K_j(i),\qquad
c=(3294720,817920,304128,66432,14592,1920).
$$

Thus $\sum_i A_i(P(i)-c_i)=0$ by $B_j=A_j$ through five, extending
$c_i$ by zeros. At even weights the differences are nonnegative,
zero only at $0,16,18,20,22,26$. Hence $L=0$. Every five sites project
fully, since a failed projection would have a nonzero annihilator
in $S^\perp$ supported there. Shortening on two sites therefore gives
dimension ten with all three-site projections full, and removes weight
26. This is the forbidden shortening.

For mixed parity, the first test gives $1595L\le1150$, again proving
purity. Errors of syndrome $p$ differ in at least six sites. At most
one has weight at most two, excluding weight three if present.
Distinct triples have disjoint supports. Thus the row
$8(1-C_1-C_2)-C_3$ is nonnegative. With $W=\operatorname{wt}(f)$,
the three further bounds give $25W\le95904$ and

$$
V_1\ge\max\left(4W+15616+25728C_1/17,
                 (68W-58624+37504C_1)/5\right).
$$

In particular $W\le3836$. The sum $V_1=\sum_{a\in X} F_f(p+a)$
has exactly $C_1$ zero frequencies. For $W>0$ let $M_1,M_2$ be the
two magnitude bounds at nonzero frequencies from the small cubic
lemma (equal for two indicators). An upper bound is
$C_1(N-2W)+M_1+(h(r)-C_1-1)M_2$. At $W=0$ use $C_1N$.

| $W$ | $r$ | $C_1=0$ upper | $C_1=1$ upper |
|---:|---:|---:|---:|
| 0 | 0 | 0 | 16384 |
| 2048 | 3 | 16384 | 24576 |
| 3072 | 5 | 20480 | 28672 |
| 3584 | 7 | 22528 | 30720 |
| 3584 | 6 | 33792 | 39936 |

All ten upper bounds are strictly below the corresponding lower bounds.

### Length 25, dimension 11

Here $N=16384$. Both parity cases give $-L>-1$, hence purity.
The same triple packing row as for length 26, dimension 12 applies,
since $\lfloor25/3\rfloor=8$. For even checks write $G_j=U_j$.
For mixed parity use $G_j=U_j+V_j$ and $H_j=U_j-V_j$.
The remaining coefficient tests give the following constraints.

| Parity | Hypothesis | Conclusion |
|---|---|---|
| even | always | $5/8<G_0/N<1$ |
| even | $G_0/N=3/4$ | $G_1/N<-1$ |
| mixed | always | $G_0/N>9/16$ |
| mixed | $G_0/N=1$ or $3/4$ | $H_1/N<-3$ |
| mixed | $G_0/N=5/8$ | $1/8<G_1/N<1/4$ |

In the even case the small cubic classification gives only bias $3/4$.
At most four single syndromes lie in the three-dimensional support
space, each normalized magnitude at most $1/4$. This contradicts
the first-moment constraint.

In mixed parity, restricting $f$ to the even subspace gives bias
$1,3/4$ or $5/8$. At $5/8$ the product has $t=2$ and all normalized
Walsh values are multiples of $1/8$ by splitting over $\beta$.
This contradicts the strict interval. At either remaining bias the
function becomes quadratic on each half selected by some affine bit,
using any nonconstant bit for the zero function. Translating from
even to odd changes a cubic by at most a quadratic, so the same
split works on the odd half. On each resulting slice the quadratic
has some polar rank $2a$ and normalized Walsh magnitudes either zero
or $2^{-a}$. Its support lifts to an affine space of dimension $2a+2$
in $S^*$, because the slice has codimension two. At most $3\cdot2^a$
singles lie there by the pair bound. Averaging over the two slices
gives $|H_1/N|\le3$, again impossible.

## Length 25, dimension 13

Here $N=4096$. We detail the forty contradictions and the remaining
geometric alternatives of [twelve.py](../../src/certbounds/cubic/twelve.py).

### Purity and boundary

The first contradiction excludes $L\ge1$ before any packing input.
Now every four-site projection is onto, and $X$ has 75 elements
with the pair property. Let `bad` count nonzero even checks outside
weights $16,18,20,22$. For even parity the second contradiction
excludes a positive such count. Shortening at any one site gives
the forbidden space on 24 sites.

For mixed parity let $E,O$ denote the unnormalized sign sums of $f$
over even and odd checks respectively. Write $e,o$ for the corresponding
sums weighted by $K_1(i)=75-4i$ and $y$ for the odd sum weighted
by $K_1+K_2$. Thus $e,o$ sum the transforms over $X$, while $y$ uses
all single and double syndromes. The two lifts of a frequency on the
even direction space differ by $p$. Their even transforms coincide
and their odd transforms have opposite signs.

Use mode 1 when $C_1=1$, mode 2 when $C_2=1$, and mode 0 otherwise.
At most one error of weight at most two has syndrome $p$. Triples
of this syndrome cannot share any site-symbol pair by purity. Mode 1
excludes triples. Mode 2 forces them to avoid both sites of the double,
since an overlap would make the difference weigh at most four.
Hence $C_3\le25-25C_1-2C_2$.

The three `bias` contradictions exclude $O\le1023$. The three
`boundary` contradictions at $O=1024$ force mode 1 and no bad even
checks. Shorten at the site of the single of syndrome $p$. All
remaining checks are even because that single pairs trivially with
them. This again gives the forbidden space. Hence $O>1024$ and the
odd restriction has relative weight below $1/4$ on eleven bits.

### Products

First suppose the odd cubic is a product $\beta Q_0$ with polar rank
$2t$ on ten free bits, including the zero function as $t=0$ using any
nonconstant $\beta$. Write $m_t=1024/2^t$, so $O=1024+m_t$ for
$0\le t\le5$. Under translation between parity halves the functions
differ by at most a quadratic. The two $\beta$ slices of the even
function are therefore quadratic. Their polar ranks $2a,2b$, ordered
with $a\le b$, satisfy $b-a\le t\le b+a$ because the sum of the polars
has rank $2t$. Indeed the restrictions of the quadratic difference
to the two slices have the same polar.

The first slice has nonzero Walsh magnitudes $1024/2^a$ supported
in a lifted affine space of dimension $2a+2$ meeting $X$ in at most
$3\cdot2^a$ points, and likewise for the second. Thus $e\le6144$.
For $t>0$ the odd transform has magnitudes $O$ at projected zero,
$1024-m_t$ at the linear part of $\beta$ and at most $m_t$ elsewhere.
At most $h=\min(75,h(2t+2))$ singles are in the lifted support.
Both lifts, if present, cancel. The single and double syndromes
together supply at most one net term per projected character.
The zero projection can occur only through $p$. Consequently

$$
-o\le h m_t+1024-2m_t+1024C_1,
$$
$$
-y\le(2^{2t+1}-2)m_t+1024-m_t+(C_1+C_2)O.
$$

These are the `E1`, `O1`, `O12` bounds in the product systems,
with only `E1` used for $t=0$. Of 18 choices of mode and $t$,
13 are excluded outright. Two contradictions for each remaining
choice give

| Mode | $t$ | $E$ | $e$ |
|---:|---:|---:|---:|
| 0 | 3 | $>640$ | $\ge5440$ |
| 2 | 3 or 4 | $>640$ | $\ge5440$ |
| 1 | 2 | $>768$ | $\ge5904$ |
| 1 | 3 | $>768$ | $\ge5984$ |

If $a\ge1$, the bound $E\le1024(2^{-a}+2^{-b})$ forces $a=1$ and
$b\le2$. At $b=2$, the four- and six-dimensional caps give
$e\le6\cdot512+9\cdot256=5376$. At $b=1$ we need $t\le2$, leaving
only mode 1 and $t=2$. Both supports contain zero, since $E>768$.
The two polar images intersect trivially since the sum has rank four.
Hence the lifted supports intersect exactly in the plane $J$ spanned
by $p$ and the linear part of $\beta$ (extended to $S$).

Both supports need six singles or $e\le11\cdot512$. Their 15 pair
sums fill each four-space away from zero. Thus the unique pair giving
$p$ lies in $J$. Together with $p$ it forms a whole site. On the
slice where the linear part of $\beta$ is one, the lift of that part
and $p$ have opposite signs, since the slice consists of even checks.
The required positive contributions cannot all occur.

If $a=0$, then $b=t$. The affine slice must contribute at zero by
the bound on $E$, so its lifted support is $J$. All three nonzero
members must be singles with positive signs or $e\le2048+3072$.
This forces mode 1. At $t=2$ the other slice contributes at most
$9\cdot256$. At $t=3$ the other lifted support has dimension eight,
holding at most 23 singles. If through zero, it contains $J$ and
the opposite slice forces cancellation on that site. Otherwise it
is disjoint from $J$ since its direction space contains $J$. Three
pair sums are then reserved by the site in $J$, leaving room for
at most 22 singles since $\binom{23}2>255-3$. Either way
$e\le3072+22\cdot128=5888$. This excludes the product cases.

### Two indicators

The remaining odd function in affine coordinates is
$g=\delta_0(u)+\delta_0(v)$ on independent three-bit blocks, where
$\delta_0$ indicates zero. Thus $O=1152$. The frequencies lift to a
seven-space $H$ containing $p$. At the 14 nonzero projected frequencies
on just one block, the transform is $-384$ times a character from
the odd affine origin. At the 49 mixed frequencies it is $+128$
times that character. Hence

$$
-y\le14\cdot384+49\cdot128+(C_1+C_2)1152.
$$

With this constraint the nine `exception` systems exclude mode 0,
force $E<1152$ in both remaining modes and give the following bounds.

| Mode | Additional condition | Conclusion |
|---:|---|---|
| 1 | none | $E>768$ |
| 1 | $E=896$ | $e\ge6144$ |
| 2 | $E\le768$ | $-o\ge3584$, $-y\ge11008$ |
| 2 | $E\ge896$ | $-o\ge3328$, $-y\ge12544$ |

If $E>768$, the even function uses only the same six bits. Indeed
a nonzero derivative in an unused direction would be affine since
the two functions differ by a quadratic. A constant one forces balance.
Otherwise the derivative cancels the sign sum off its zero hyperplane.
The cubic part survives on that hyperplane. A constraint involving
unused bits leaves all six coordinates free. A constraint on the
blocks alone can be changed by invertible linear maps within each
block to fixing one coordinate or the sum of one coordinate from
each block. In either case a cubic monomial survives substitution,
since the two monomials involve disjoint blocks. The restricted
function has relative weight at least $1/8$, giving $E\le1024\cdot3/4$.

On the six bits the even function differs from $g$ by a quadratic.
Translations within each block remove all within-block pair terms,
because translating the degree-three monomial adds an arbitrary
combination of its three pairs. Separate invertible linear changes
preserve the zero indicators and diagonalize the mixed quadratic to
$r$ matched pairs. Up to a linear twist and constant the sign
function thus comes from

$$
g+\sum_{j=1}^r u_jv_j,\qquad 0\le r\le3.
$$

The replay computes all four 64-entry Walsh spectra, scaled by 32
for unused bits. The only magnitude strictly between 768 and 1152
is 896, occurring once for $r=1$ at the frequency using both matched
positions. Thus $E>768$ gives $E=896$, with this frequency now at
projected zero. Outside projected zero, two magnitudes are 640.
These and the magnitudes 384 lie precisely in the two translated
coordinate spaces away from their intersection. The intersection
and all remaining frequencies have magnitude 128.

In mode 1 the single $p$ contributes 896 to $e$. At most twelve
other singles meet $H$ by the seven-dimensional cap. At most eleven
have magnitude 384 or 640. Indeed each translated coordinate space
lifts to an affine four-space holding at most six singles. Six in
each away from their intersection would force pair sums covering
$p$ in both, placing its unique pair in the intersection of small
magnitude. At most three singles have magnitude 640, since duplicating
both projected frequencies repeats the pair sum $p$. Consequently
$e\le896+3\cdot640+8\cdot384+128=6016$, a contradiction.

In mode 2 let $a,b$ count singles with odd transform $-384$ on the
respective blocks. Each group lies in a three-space. The character
from the odd origin must be positive, selecting one lift per
frequency since its value on $p$ is negative. Thus $a,b\le4$.
There are at most thirteen singles in $H$, with $p$ absent. Hence
$-o\le128(13+2(a+b))$. Each of the $ab$ cross sums has transform
$+128$ at a mixed frequency since the character is multiplicative.
They are distinct single or double syndromes. They remain distinct
after projection since opposite lifts have opposite signs. Even if
the opposite lift is also present, each such sum reduces the maximum
negative contribution at that projected frequency by at least 128.
Thus $-y\le12800-128ab$. For $E\le768$ the cuts require $a+b\ge8$
and $ab\le14$. For $E=896$ they require $a+b\ge7$ and $ab\le2$.
Neither is possible.

## Rank seventeen

Here $N=131072$. The arguments use third moments, with arithmetic in
[seventeen.py](../../src/certbounds/cubic/seventeen.py).

### Length 28, dimension 11

The first cut gives $2095L\le1340$, so $L=0$. At most one error of
syndrome $p$ weighs at most three, since two such errors would differ
on at most six sites. This justifies the row $1-C_0-C_1-C_2-C_3$,
also when $p=0$. No restriction on weight four is needed.
The bounds are $U_0\ge72448$, $-U_3\ge3542016$. Thus $f$ has weight
at most 29312, so it uses at most seven bits by the small cubic
classification. Weight-three syndromes are distinct. Cauchy–Schwarz
and Parseval give $|U_3|\le\sqrt{128}N<3542016$, impossible.

### Length 26, dimension 9

The first three cuts give $C_0<1$, $L<2$, $\sum_{i=1}^5 A_i<1$.
Thus parity is mixed and at most one nonzero short stabilizer remains,
necessarily of weight six. We exclude it by projection parity.

Choose an error $a$ of syndrome $p$, possible by nondegeneracy of the
ambient pairing. The parity of $\operatorname{wt}(a+s)$ is independent
of $s\in S$ by polarization. Write the number of zeros as $e+2r_s$
with fixed $e\in\{0,1\}$. Then

$$
\sum_s (1+z)^{e+2r_s}=(1+z)^e\sum_h g_h z^h(2+z)^h,
\qquad g_h=\sum_s\binom{r_s}h.
$$

For $i\le6$ the coefficient of $z^i$ counts checks with $i$ marked
zeros after translation. Each $i$-set of projection rank $r$ gives
zero or $2^{17-r}$ solutions, and full projections always contribute.
Dividing the coefficient by $2^{17-2i}$ therefore gives the count
of full projections modulo two.

Inductively $2^{17-3i}$ divides $g_i$ through $i=5$. The diagonal
term is $2^i g_i$. Every term with $h<i$ is divisible by at least
$2^{17-3h+2h-i}$ by expanding $(2+z)^h$, thus by $2^{18-2i}$.
At $i=6$ these earlier terms and the diagonal term are all divisible
by 64. The number of full six-site projections is even. A single
weight-six stabilizer would spoil exactly one six-set by the
annihilator criterion and $D_j=0$ through six. Since $\binom{26}6$
is even, this is impossible. Purity follows.

The row $T=1-C_1-C_2-C_3$ is now nonnegative. Distinct weight-four
errors of syndrome $p$ cannot share a site-symbol, so there are
at most $\lfloor78/4\rfloor=19$. A single or double of this syndrome
excludes them all. A triple permits only quartets avoiding its three
sites, leaving at most $\lfloor69/4\rfloor=17$. Thus the packing row
is $19T+17C_3-C_4\ge0$.

Set $G_j=V_j-U_j$. The four remaining tests give

$$
A_7\le2,\qquad A_{11}\le26,\qquad
G_0/N>0.47,\qquad -G_3/N>40.
$$

On the odd half let $g=1+f$, whose bias is $G_0/N$.
No affine hyperplane of that half can consist of zeros of $g$.
Indeed the identity

$$
32(15-i)(19-i)(23-i)=96-12K_1(i)+3K_3(i)
$$

has mean 96 on $S$ by purity. Averaging over a codimension-two coset
adds three signed character averages, one per nonzero character of its
annihilator. This follows by expanding the coset indicator by character
orthogonality. Each such syndrome occurs at most once among errors of
weight at most three, so each contribution is at least $-12$.
On a zero hyperplane all weights would be 3 modulo four. Only 7
and 11 can contribute to the sum, with weight three absent. But
$32(2\cdot1536+26\cdot384)<(N/4)(96-3\cdot12)$.

The restriction argument below gives a normalized Walsh absolute
sum at most 16 on this half. Each character of its direction space
can occur at most twice from the distinct weight-three syndromes
on $S$. Hence $|G_3|/N\le32$, contradicting the cut.

### Length 27, dimension 10

In mixed parity the cuts give $L<1$ and, for $G_j=U_j+V_j$,
$G_0/N>0.59$, $-G_3/N>36$. No packing row is needed. The even
restriction of $f$ has bias $G_0/N$ and hence uses at most five
bits by the small cubic lemma. Weight-three syndromes are distinct
by purity and restrict with multiplicity at most two. Thus
$|G_3|/N\le2\sqrt{32}$, impossible.

For even checks the tests give

$$
L\le3,\quad A_2=0,\quad A_4\le1,\quad A_8\le9,\quad A_{12}\le120,
\quad U_0/N>0.414,\quad -U_3/N>35.
$$

If $A_4\ge1$, the extra row $A_4-A_0\ge0$ gives $U_0/N>0.55$.
The short perpendicular words can have weight four or six.
No affine hyperplane consists of zeros of $f$. To see this use

$$
32(16-i)(20-i)(24-i)=87-9K_1(i)+3K_2(i)+3K_3(i).
$$

There is no nonzero perpendicular word of weight at most three.
The mean over $S$ is 87. For a nonzero syndrome at most $1+L\le4$
errors have weights one through three in total, by subtracting any
one representative from each. Thus the additional signed character
average on a hyperplane is at least $-4\cdot9$. On a zero hyperplane
all weights would be multiples of four, and only 0, 4, 8 and 12 could
contribute. This gives the contradiction

$$
32(7680+3840+9\cdot1536+120\cdot384)<(N/2)(87-4\cdot9).
$$

Let $m(\lambda)$ count errors of weight three with syndrome $\lambda$.
Ordered distinct pairs of the same syndrome differ by a weight-four
or weight-six stabilizer. For a fixed weight-six difference there
are 20 ordered partitions into triples. For a weight-four difference
the triples may agree at one outside site and partition the support,
giving $\binom42\cdot23\cdot3$ choices. Otherwise they overlap on two
of the four sites with distinct symbols, giving $\binom42\cdot2\cdot4$
choices. Consequently

$$
\sum_\lambda m(\lambda)(m(\lambda)-1)=462A_4+20A_6.
$$

At $A_4=1$ the stronger bias and the small cubic lemma give at most
seven bits. The sum of $m^2$ over the Walsh support is bounded by
$128+2(462+3\cdot20)<35^2$, using $m^2\le1+2m(m-1)$.
At $A_4=0$ the restriction argument below gives at most ten bits
or normalized Walsh absolute sum at most 25. In the former case the
analogous bound is $1024+2\cdot60<35^2$. Cauchy–Schwarz and Parseval
in both cases contradict $-U_3/N>35$. In the latter case the first
occurrence of each syndrome contributes at most 25 in total after
normalization. The excess multiplicities have squared sum at most
60 by the pair identity, so $|U_3|/N\le25+\sqrt{60}<35$.

### Restriction argument for the two larger cubic weights

In both applications there is no affine hyperplane of zeros.
At length 26 the relative weight $v$ of the odd-half cubic on
16 bits is below $0.265$. At length 27 the even-case cubic on
17 bits has $v<0.293$. We give the arithmetic for both.
All terminating decimals here denote exact rationals.

The average derivative relative weight is $2v(1-v)$. If every
positive derivative has weight at least $7/16$, the fraction of
periods exceeds $1/32$ by this average, leaving at most four effective
bits. Otherwise a least positive derivative has weight $1/4$ or
$3/8$ by the quadratic formula. Take its direction as $x$ and write

$$
g=xq(y)+h(y,z)
$$

where $q$ is one paired product or a sum of two, by the quadratic
normal form on the quotient. Write $Y$ for the number of $y$ values,
$J$ for the number with $q(y)=1$, and $I$ for the zero set.
For $y\in I$ let $w_y$ be the relative weight of $h(y,\cdot)$.
Their sum is $w=Yv-J/2$ by averaging over $x$.

For the two-product derivative, $(Y,J)=(16,6)$. Write $\delta(t)$
for a derivative's relative weight, $e$ for the $x$ direction, and
$R(t)$ for the sum over $I$ of slice derivative weights in a $z$
direction $t$. Then

$$
Y(\delta(t)+\delta(t+e))=J+2R(t),\qquad
\operatorname{avg}_t R(t)=\sum_{y\in I}2w_y(1-w_y)\le2w(1-w/10).
$$

The derivatives are complementary where $q=1$ and agree elsewhere.
The inequality follows by summing squares. The $t$ for which $t$ or
$t+e$ is a period form the projection to $z$ of the periods in the
$(x,z)$ directions. This projection is injective since $e$ is a
nonperiod. Outside its image both derivatives have weight at least
$3/8$, so $R(t)\ge3$. Yet at both weight limits the upper bound
$2w(1-w/10)$ is below $3(1-1/16)$. The image therefore has
codimension at most three in the $z$ directions. Quotienting by
these periods leaves at most $4+1+3=8$ bits.

For one paired product, $(Y,J)=(4,1)$. The three displayed slices
on $I$ again share their cubic part. The fourth is their sum after
an affine change of $x$. We have $w<0.56$ or $w<0.672$ respectively.

* If one displayed slice is zero the other two are quadratic and
  nonzero, since two zero slices would give a hyperplane of zeros.
  Thus each has weight below $0.31$ or $0.422$, respectively, giving
  polar rank at most two or four. The fourth has rank at most the sum
  of those ranks. Decompose the sign by the four $y$ values. Each
  indicator has normalized Walsh absolute sum one, and the sign on
  $x$ is a character. By the triangle inequality the full normalized
  absolute sum is at most $1+2+2+4=9$ or $1+4+4+16=25$.
* Otherwise the minimum displayed weight is below $w_{\max}/3<1/4$,
  where $w_{\max}$ is the appropriate upper limit. Apply the small
  cubic lemma to that slice. Suppose it uses coordinates $a$ of $z$,
  leaving coordinates $b$. The other two slices differ from it by
  quadratics. A slice below $1/4$ uses only $a$, since its derivatives
  in $b$ are affine with weight below half.

For a remaining slice with bias greater than $2^{-s-1}$, at most
$2s$ further coordinates on $b$ suffice. Indeed let its quadratic
part on $b$ have polar rank $2t$. Split off paired and radical
variables on $b$. Conditional on $a$, the radical coefficient vector
is affine in $a$, say with linear rank $j$. It vanishes on at most a
fraction $2^{-j}$ of inputs. Only there can the conditional bias be
nonzero, with magnitude $2^{-t}$. Thus $j+t\le s$. The coefficient
image contains zero by positive bias, hence spans dimension $j$.
The paired and radical terms together use at most $2t+j\le2s$
additional bits.

At length 26 the minimum is below $3/16$ so uses three bits.
At most one other slice can reach $1/4$ since the minimum is $1/8$.
It weighs below $0.31$ and needs at most two more bits. Including
$x,y$ gives at most eight. By Parseval this bounds the normalized
Walsh absolute sum by 16, also covering the earlier bound of nine.

At length 27 the minimum is below $0.224$. The possible minimum
weights and maximum bit counts follow directly from the weight sum.

| Minimum | Bits of the minimum slice | Further bits for the other two slices |
|---|---:|---|
| $7/32$ | 7 | Both below $0.235$, hence none |
| $3/16$ | 5 | At most one reaches $1/4$, below $0.297$, hence at most two |
| $1/8$ | 3 | Two at or above $1/4$ each weigh below $0.297$, or a sole slice at or above $1/4$ weighs below $0.422$. At most four extra bits suffice |

Including $x,y$ gives at most ten bits. Together with the
zero-slice alternative of absolute sum at most 25, this finishes
the last required restriction.
