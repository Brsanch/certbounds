# The exact distance of binary [[21,7]] stabilizer codes

The maximum distance is five. The [registry record](../../cells/q=02/n=0021/k=0007.yaml) gives the lower bound by subcode. Here we exclude distance at least six for unassisted binary additive stabilizer codes, including degenerate codes. This argument makes no claim about nonadditive codes.

The [certificate](../../certificates/sha256/a2/a2fece26fa76b75636fbea1c046a279c4191b8b20e208cea74255989aa9c2257.cert.json) uses profile `binary_singleton_phase_v1` of `lp_farkas_exact`. It binds the ordered rows and the exact bytes of the [phase evidence](../../src/certbounds/binary_phase_cuts.json). The [profile](../../src/certbounds/binary_singleton_phase.py) checks both singleton branches before returning the five linear systems. This is an L2 proof. It combines the mathematical deductions below with exact integer replay in Python.

## Why there is exactly one short word

Suppose S is isotropic of dimension 14 on 21 binary sites and S⊥ agrees with S below weight six. Apply the [projection argument](binary_projection_split.md#why-one-of-three-weights-must-occur) at rank 14 with five selected sites. The same binomial identities apply at length 21. The coefficients binom(21−i,5−i) for i from zero through five are 20349, 4845, 969, 153, 17 and 1. All are odd. Including the identity gives an even sum, so the number L of nonidentity words of weight below six is odd.

Choose any such word h, of weight w. Use the [pair variables and character rows](binary_projection_split.md#pair-variables-and-signed-character-sums) at length 21. Each pair contributes both lifts. Use the B equalities below six and the C shadow inequalities through six. At weights four and five also assume L≥3 and add the inequality 3−L≤0 by counting three times the identity minus the number of short nonidentity words in each pair.

For each of the five systems, the [integer multipliers](../../evidence/binary_singleton_phase.json) give a strictly positive coefficient on the identity pair and nonnegative coefficients elsewhere. Every inequality has a nonnegative multiplier. Subtracting the identity coefficient times the normalization equality gives the Farkas contradiction. Thus L=1 and h has weight four or five.

## Weight-four branch

Choose local coordinates making h equal to ZZZZ. Call its four sites internal.

**Shortening.** Let K be the stabilizer shortened on the support of h. The projection has orthogonal complement exactly ⟨h⟩ by the distance hypothesis and uniqueness, hence rank 7, so K has rank 7, and the exterior has 17 sites.

**Singles.** Every nonzero exterior Pauli error of weight 1 has nonzero syndrome on K. Any exterior zero-syndrome error on K lifts to a full normalizer element by adding an internal word q, unique modulo h, commuting with h. Indeed an exterior syndrome vanishing on K factors through the internal projection. For a single, since min(w(q), w(q+h)) ≤ w(h) = 4, the lift has weight at most 5, below d = 6. Hence a zero-syndrome exterior single is impossible.

**Collisions.** Two singles of the same syndrome lie on distinct sites since otherwise their sum is a zero-syndrome single. The lift of that sum must have weight at least six even after adding h. Hence a collision forces x(q) = 1111 for the X/Y mask. There are no triple collisions, since two such masks add to 0. Exterior pairs lying in different collisions give z labels at distance exactly 2 modulo complement in four bits, because their product has x = 0, exterior weight at most 4, and total weight at least 6. Their z classes share parity and are distinct, so the number R of collisions is at most 4.

**K even is impossible.** If K is even, the weight parity functional factors through the internal projection, giving a shadow word entirely inside h. Under symmetries fixing h, and replacing the shadow by its sum with h, this word has t symbols X and r symbols Z where t is even and 0≤2r≤4−t. For each of the six choices the proof in the corresponding entry of `even` is a single integer combination. Keep only stabilizer pairs satisfying the shadow parity. The B rows now distinguish actual internal words up to permutations preserving this shadow and h, with X,Y interchangeable where the shadow entry is I or Z. The target character sum is obtained by direct enumeration times the exterior quaternary Krawtchouk coefficient. Symbols 0,1,2,3 are I,Z,X,Y. Rmax is 32768(R−4), T is the number of pairs minus 8192. The verifier [for weight four](../../src/certbounds/binary_phase_four.py) checks all signs and pair values directly.

## Mixed parity in the weight-four branch

Write h as four internal Z symbols by local changes of basis. On the 17 exterior sites let U be the projection of S. Its kernel in S is ⟨h⟩, hence dim U=13 and U⊥ has minimum weight at least six by extension by zeros. The internal projection has annihilator ⟨h⟩ and rank seven. Thus K has dimension seven, is orthogonal to U and has minimum weight at least six. Parity on K is linear since weight parity polarizes to symplectic pairing. By hypothesis its even subspace E has dimension six. Each coset of K in U has two E cosets of opposite weight parity.

Each exterior word y corresponds to a pair of checks s,s+h. Write a=wt(y), c for the even number of internal X/Y entries and b for the smaller number of internal Zs in this pair. The two internal Z counts are b and 4−c−b. Use variables indexed by (a,b,c) counting pairs, with the identity pair at (0,0,0) counted once. Otherwise a+b+c≥6.

The cosets of K in U are indexed bijectively by internal words commuting with h, modulo h. Grouping these by (b,c) gives multiplicities 1,4,3,24,24,8 in order (0,0),(1,0),(2,0),(0,2),(1,2),(0,4), by counting internal X/Y supports and entries, then choosing the Z positions modulo complement. For each group use exterior parities 0 then 1. The resulting 12 bins contain Nᵢ cosets of E, where each multiplicity is repeated twice. The N rows assert exactly 64Nᵢ pairs per bin.

## A second moment

Let f(y)=⌊wt(y)/2⌋ modulo two. On a coset v of E in U put W(v)=Σ_{y∈v} (−1)^f(y). Let Fᵢ be the sum of W over bin i. Define

    β(k)=|U|⁻¹ Σ_{y∈U} (−1)^(f(y+k)+f(y))   for k∈E.

Since parity is preserved, this sign is i raised to wt(y+k)−wt(y), where i here denotes the imaginary unit. Averaging over S gives the same result. Squaring each sum and grouping by difference gives

    Σ_v W(v)² = 8192 Σ_{k∈E} β(k).

For a nonzero k of weight w, take the two single errors anticommuting with k on each active site as in the weight-twelve proof. The binary evaluation vector z of y against these errors has even weight by orthogonality with k, and wt(y+k)−wt(y)=w−wt_binary(z). Thus the sign is quadratic with polar the binary dot product pulled back to U. Squaring its mean and summing over differences gives either zero or squared magnitude 2^(−r) for polar rank r. The rank is even. At weights six and eight the active projection has rank p at least ten because any five exterior sites have full projection. Thus r≥2p−2w≥4 by nondegeneracy on the ambient 2w bits.

The [derivative bounds](binary_phase_derivatives.md) give the same upper bound 1/4 at weights ten, twelve and fourteen.

At weight sixteen, β(k)≤1/2 unless the sign is identically positive. Such periods of f in E form a subspace, with every nonzero period of weight sixteen by the previous bounds. A three-dimensional period subspace would give total weight 7·16=112, exceeding 17·6=102 since at most six of its words are active at one site. Hence there are at most three nonzero periods. With Kₐ denoting the (a,0,0) variable for even a, the square identity and β(0)=1 imply

    Σ_v W(v)² ≤ 8192 + 3·4096 + 4096 K₁₆ + 2048 Σ_{a=6,8,10,12,14} Kₐ.

For the integers t=(40,40,−16,−40,−40,−40,−32,8,−56,20,8,64), nonnegativity of (W(v)−tᵢ)² gives a lower bound on the same sum equal to Σᵢ(2tᵢ Fᵢ−Nᵢ tᵢ²). Row M is this lower bound minus the upper bound. It has nonpositive total.

## Character rows and verification

The R row is 32768 times the number of double syndromes minus 32768·4. The collision argument above gives at most four. The relevant normalizer words have two external errors and four internal X/Y entries. Each collision gives exactly two such words differing by h, so by character orthogonality their unnormalized sum over checks is 32768 times the collision count.

For a target (i,j,l) with i exterior symbols, j internal Zs and l internal X/Y symbols, sum the Pauli characters over its words. The exterior part is the quaternary Krawtchouk polynomial. Internally the two X/Y choices cancel on any check X/Y site, leaving 2^l times the signed choices among the other 4−c sites, negative on Z. Among the remaining 4−l sites the j Z choices are negative on the c X/Y entries. This gives the function `_character`. Sum both members of the check pair, even when they have the same type. The B rows are 16384 times stabilizer counts minus these sums, hence zero below six by hypothesis and nonpositive above. The C rows are negative character sums twisted by check weight parity. That parity is linear on S, so these rows are nonpositive by orthogonality.

The exact combination in `mixed` has nonnegative multipliers on all inequality rows. Its coefficient at the identity is 932884381 and every other coefficient is nonnegative. This contradicts nonpositivity.

## Weight-five branch

The [weight-five argument](binary_phase_five.md) uses the same derivative bounds. The shortening has dimension five. The verifier checks 391 inequalities covering all 234,444 possible linear images across ten cases. This excludes the last possible short word.

## Replay

Run the following commands from the repository root.

    .venv/bin/python scripts/certify_binary_singleton_phase.py
    .venv/bin/pytest -q tests/test_binary_singleton_phase.py

Independent cold Codex reviews checked the component arguments and finite calculations. The certificate requires those written arguments as well as the Python checks. No priority claim is made.
