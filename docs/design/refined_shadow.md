# Refined binary stabilizer exclusions

The L2 profile `binary_refined_shadow_v1` covers additive binary
stabilizers with parameters (n,k,d) equal to (14,3,5), (15,4,5),
(15,7,4) or (16,8,4). It addresses existence at distance **at least** d,
including impure codes. It gives no bound for nonadditive codes.

Use the [binary case conventions](binary_stabilizer_cases.md). Write
S for the stabilizer, A for its weight counts, M = 2^(n−k), K for the
quaternary Krawtchouk table and B = KA/M for the normalizer counts.
The parity functional on S specifies a syndrome p. Its coset has integer
counts C = K diag((-1)^i) A/M. These facts follow by orthogonality
of the binary characters on S. In particular, a vanishing parity
functional means all weights are even. Otherwise half are odd.

## Integral shadow moments

Consider a pure mixed-parity code at the first three parameters. Take
the rows K_0 through K_(d−1), the odd-weight indicator, then the signed
rows ((−1)^i K_j(i)) indexed by j starting at 1. Their right sides are
M, then d−1 zeros, M/2, then M C_j. The vectors below multiply these
rows in order.

| n,k | Multipliers | Modulus |
| --- | --- | --- |
| 14,3 | 1, −2, −14, −9, −59, 360, 128, 1300, −478 | 4096 |
| 15,4 | 1, 0, −10, −24, 3, −252, 34, −22, 1350 | 4096 |
| 15,7 | 1, −7, −3, 23, 132, −132, −90 | 512 |

Modulo 2M every coefficient at i ≥ d vanishes, as does the multiplier
of every C_j. Subtract the known contribution at i = 0. The remaining
right side is M modulo 2M, whereas A_i = 0 for 0 < i < d.
The checker recomputes these residues. The even pure case at length 14
splits at A_6 ≤ 3 or A_6 ≥ 4. The other even cases and both impure
cases at (15,7) use the ordinary binary rows.

## Refinement at an impure word

For d = 5 in the mixed impure case there is a minimum nonzero word u of
weight w in {1,2,3,4}. For w = 1 or 3 the ordinary rows with A_w ≥ 1
suffice. For w = 2 or 4 use a refinement as in
[arXiv:quant-ph/9608006, Section 7](https://arxiv.org/abs/quant-ph/9608006).
The nonnegative variables count pairs {v,v+u} in S. Record outside weight
a, the number b of symbols matching u inside its support, and the number
c of distinct nonzero symbols there. Commutation makes c even. Translation
interchanges b with b' = w−b−c, so take b ≤ b'. Each pair contributes
at both weights a+b+c and a+b'+c, counting twice when they coincide.
Exclude pairs with smaller weight strictly between 0 and w.

For the normalizer bin (i,j,l), the contribution of v before dividing by
M equals K_i(a) at length n−w times the coefficient of Y^j Z^l in

```
(1+Y+2Z)^(w−b−c) (1+Y−2Z)^b (1−Y)^c .
```

At a zero symbol all signs are positive. At a matching symbol both other
symbols anticommute. At a differing symbol the matching one anticommutes
and the other two signs cancel. Sum contributions for b and b'. The
result after division dominates the stabilizer count in the same bin.
Multiplying each contribution by (−1)^(a+b+c) instead gives nonnegative
shadow counts since w is even. Both transforms vanish for odd l because
the pairing with u is zero.

For w = 4 every nonzero normalizer word weighs at least four, and every
weight-four word in it belongs to S. Two distinct shadow triples sharing
a site-symbol must have disjoint remaining sites and sum to such a word.
For any fixed weight-four sum, partition its four labeled sites into
two unordered pairs. There are three choices. A partition determines
at most one collision, since two triples containing the same labeled
pair differ on at most two sites. Thus the number of colliding pairs
is at most 3 A_4. With m_t triples incident on each site-symbol t,
sum(m_t) = 3 C_3 and m_t ≤ 1 + binom(m_t,2). Summing yields
C_3 ≤ n + A_4. This weak form of shadow packing suffices after the
integer split C_1 = 0 or C_1 ≥ 1 at length 14. Compare the related
shadow argument in [arXiv:2610.37894, Section VII](https://arxiv.org/abs/2610.37894).

## Length 16, dimension 8, pure distance at least four

In the eight-dimensional syndrome space let s(x) and r(x) count errors
of weights one and two with syndrome x. Singles have 48 distinct nonzero
syndromes. No pair has zero syndrome or the syndrome of a single. Any two
different pairs in the same fiber occupy disjoint sites, so r ≤ 8.

Use unnormalized binary Fourier transforms. At stabilizer word v of
weight i, the transform of s is y = 48−4i. The transform of 2r is
y²−2y−48, by multiplying the single-error sums and removing terms at
the same site. Translation by p multiplies the transform by (−1)^i.

* **Mixed parity.** If the weights lie in {0,10,11,12,15,16}, then
  y² ≡ −(−1)^i y modulo 3 on this entire set. Inversion is valid modulo
  3 since 256 is a unit. Consequently 2r(x)+2s(x)+48 [x=0] ≡ −s(x+p).
  Take x the syndrome of a single. Then s(x+p)=1, so adding the two
  singles gives a shadow vector of weight one or two since p is nonzero.
  The LP therefore requires the sum of A outside the stated set and
  C_1+C_2 to be at least one.
* **Even parity.** The three duals check the alternatives of an occupied
  weight outside {0,10,12,16}, B_4 ≤ 899 or B_4 ≥ 901. It remains to
  exclude that support with B_4 = 900. The same congruence with p=0
  gives 3 dividing r everywhere. Thus r belongs to {0,3,6}. The total
  sum of r is 9 binom(16,2) = 1080. The sum of r(r−1) equals
  6 B_4 = 5400 by the six ordered two-pair decompositions of every
  normalizer word of weight four. So sum r(6−r) = 0 and r is 0 or 6.

For the even case let F(x) be the character sum over the weight-16
stabilizers. On the four allowed weights,
y²−8y = 1920 [i=0] + 384 [i=16]. Inverting gives

```
1920 + 384 F(x) = 256 (2r(x) − 6s(x) + 48 [x=0]).
```

Hence F(0)=27. At the singles F=−9, and elsewhere away from zero
F=−5 or 3. The number of full words evaluating to one on x is
(27−F(x))/2. It equals 18 at singles and is 0, 16 or 12 elsewhere.
Its second binary digit is the sum modulo two of all pairwise products
of those linear evaluations, since binom(t,2) mod 2 is that digit.
This quadratic Boolean function has weight 48, an impossibility.
A nonzero polynomial of degree at most two has at least 64 ones on
eight bits. For a nonzero quadratic term fix all six other bits.
The sum over the four remaining assignments is odd. Nonconstant
affine functions are balanced, and the constant one has full weight.

## Replay boundary

The mathematical implications above and the row generator in
`src/certbounds/refined_lp.py` are trusted. Replay checks the exact
congruences, regenerates every case, binds the ordered matrices by
digest and checks the archived integer duals independently of the
fraction simplex solver. The code does not formalize the Fourier
or counting arguments. Run `.venv/bin/python scripts/certify_short_codes.py`
to regenerate and `./certify verify-diff` to replay.
