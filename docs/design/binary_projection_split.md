# Binary projection parity and the distance of [[23,9]]₂

The `binary_projection_split_v1` profile of `lp_farkas_exact` proves **d ≤ 5**
for unassisted binary additive stabilizer codes with n = 23 and k = 9,
including degenerate codes. The [cell](../../cells/q=02/n=0023/k=0009.yaml)
has a separate distance-five witness. The exclusion uses additivity and
makes no assertion about general nonadditive codes.

## Why one of three weights must occur

Suppose d ≥ 6. Write S for the isotropic binary Pauli space of dimension
m = 23 − 9 = 14, with phases removed. Its normalizer is S⊥. Weight parity
q is a quadratic form with polarization the symplectic pairing. Indeed,
at one site the discrepancy q(u+v) + q(u) + q(v) is one exactly when u
and v are distinct nonidentity symbols. Thus q is linear on S. Extending
this functional and using nondegeneracy gives a vector p with
[s,p] = q(s) for all s in S. Consequently q(p+s) = q(p), so the number
t of zero sites in p+s has a fixed parity e.

Let Uᵢ be the sum of binom(t,i) over s in S. For a fixed i-set J, let r
be the rank of the projection of S onto J. The fiber with p+s zero on J
has size zero or 2^(14−r). It is always nonempty if r = 2i. Thus
2^(14−2i) divides Uᵢ for i ≤ 5, and the quotient modulo two counts the
sets with full projection.

The following finite identities show that the number of full five-site
projections is even. For t = e + 2r in the range 0 through 23,

    Σᵢ₌₀⁵ cᵢ binom(t,i) = 256 binom(r,5)

    e = 0     c = (  0,  7, −14, 18, −16, 8)
    e = 1     c = (−63, 63, −56, 42, −24, 8).

These coefficients expand 256 binom((t−e)/2,5) in the binomial basis.
The checker evaluates every possible t and verifies that 256 divides
cᵢ 2^(14−2i) for i < 5. Summing over S leaves 8 U₅ divisible by 256.
Hence U₅ / 16 is even.

For a five-set J, the normalizer words supported within J form the
symplectic orthogonal complement of the projection on J inside the
ten-dimensional local space. Their number 2^(10−r) is odd precisely for
full projection. Since d ≥ 6, **all** these words belong to S. Counting
incidences of such words with five-sets in the other order, using Aᵢ for
the number of weight-i elements of S, gives

    0 ≡ Σᵢ₌₀⁵ binom(23−i,5−i) Aᵢ ≡ 1 + A₁ + A₄ + A₅  (mod 2).

Here A₀ = 1. There must be a stabilizer h of weight w in {1,4,5}.
The branches may overlap. No branch assumes h has minimum weight.

## Pair variables and signed character sums

Choose local symplectic bases so that h is Z throughout its support.
For s in S, let a be its weight off that support, b its number of Z
symbols on it, and c its number of X or Y symbols on it. Commutation
with h forces c even. Addition of h exchanges the types (a,b,c) and
(a,w−b−c,c). Use one nonnegative variable per pair of types, represented
by the member with 2b+c ≤ w. It counts unordered pairs {s,s+h}. The two
words are distinct even when their types agree. The variable indexed by
(0,0,0) equals one because only the pair {0,h} contains zero.

For every output type (i,j,ℓ) of weight at most five, let Fₛ be the sum
of (−1)^[s,v] over all Pauli words v of this type. It is the coefficient

    [x^i y^j z^ℓ] (1+3x)^(23−w−a) (1−x)^a
                   (1+y+2z)^(w−b−c) (1+y−2z)^b (1−y)^c.

Off the support, a nonidentity symbol sees one commuting and two
anticommuting nonidentity outputs. Inside, an I or Z input gives equal
signs on the two X/Y outputs, positive or negative respectively. An X
or Y input gives opposite signs on these outputs and a negative sign
on Z. This accounts for each factor.

Use two rows per output type. For each variable the coefficient is the
sum of the contributions of **both** words in the pair.

* The B equality has contribution 2^14 times the indicator that s has
  the output type, minus Fₛ. Summing Fₛ over S gives 2^14 times the
  number of words of that type in S⊥ by character orthogonality. For
  these output weights S and S⊥ have equal counts, so the row sums to zero.
* The C inequality has contribution −(−1)^wt(s) Fₛ. The extra sign
  translates the character by p. The sum is −2^14 times the corresponding
  count in p+S⊥, hence at most zero. If w is odd, the two parity signs
  in a pair are opposite.

## Exact replay

The [checker](../../src/certbounds/binary_projection_split.py) fixes
(q,n,k,d_target) = (2,23,9,6) through its registry binding and parameter
guard. It reconstructs the parity split and all rows in increasing w.
The profile name and ordered row hashes bind the artifact to all three
branches. In each branch a signed combination of B rows and a nonnegative
combination of C rows gives the following coefficients.

| w | Pair types | Nonzero B multipliers | Nonzero C multipliers | Coefficient on {0,h} | Minimum elsewhere |
|---|---:|---:|---:|---:|---:|
| 1 | 23 | 6 | 4 | 1,294,368,768 | 0 |
| 4 | 120 | 24 | 18 | 1,219,543,449,600 | 0 |
| 5 | 114 | 24 | 14 | 38,502,400 | 0 |

Subtract the indicated positive coefficient times the equality fixing the
identity pair to one. Every combined column is now nonnegative and the
combined right-hand side strictly negative. Each branch is infeasible.

The [regeneration script](../../scripts/certify_binary_projection_split.py)
packs [sparse integer multipliers](../../evidence/binary_projection_split.json)
as decimal strings, reconstructs the normalization multipliers and checks
the result. Certificate verification reads only the artifact and the
checker. No optimizer is required. Run from the repository root.

```sh
.venv/bin/python scripts/certify_binary_projection_split.py
.venv/bin/pytest -q tests/test_binary_projection_split.py
```

Two independent Codex mathematical reviews with memory disabled checked
the underlying projection parity argument and the upper exclusion, the
second including direct enumeration of the local characters. The finite
binomial identities above specialize the parity argument for this replay.
The tests compare every row with direct enumeration on the support and
a one-site recurrence outside it.
