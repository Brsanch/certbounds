# Thirteen checks over the ternary field

**Theorem.** An unassisted additive ternary stabilizer code with k = n − 13 has distance at most six at n = 14 and at every n ≥ 16. The bound includes degenerate codes. The argument leaves n = 15 aside.

| Length n | Logical qutrits k | Certified distance | How the upper bound is obtained |
|---|---|---|---|
| 14 | 1 | [6](../../cells/q=03/n=0014/k=0001.yaml) | Short checks on eight exterior sites and lifts of oriented planes |
| 16 | 3 | [6](../../cells/q=03/n=0016/k=0003.yaml) | Twelve lines with no admissible completion |
| 18–24 | n − 13 | 5–6 | No thirteenth line |

These are the nine registry improvements. At length 14 the lower bound follows by shortening and at length 16 by taking a subcode. Length 17 and lengths 25–30 already had upper bounds at most six. No claim of historical priority is made.

## Argument

A site is a symplectic plane over the ternary field. Write S for the thirteen-dimensional isotropic stabilizer and N for its symplectic dual. Weight counts nonzero sites. Write S[A] for the subspace supported on a set A. The image of the projection of S to A has annihilator N[A] because the local symplectic form is nondegenerate. In particular the rank of the syndrome columns on A is twice the number of sites in A minus the dimension of N[A].

Suppose the distance is at least seven. Every nonzero word of N of weight at most six belongs to S. We call these words short. Ruling them out is essential since the subsequent geometric argument uses full projection on every six sites.

1. The [length-fourteen proof](ternary_rank13_fourteen.md) bounds the dimension of checks supported on each six-set. A shortest short word is impossible in both cases, with or without a disjoint short partner. In the pure case the [diagonal lemma](ternary_rank13_diagonal.md) rules out stabilizer weight seven. Shortening on five sites would then require mutually compatible lifts of five planes. Even two are impossible.
2. The [proof for longer lengths](ternary_rank13_long.md) excludes short checks using projections and exact coset counts. In any nineteen-dimensional space on sixteen pairs with minimum at least seven, its dual has minimum at least ten by the eight-site calculation and the diagonal lemma. Consequently every seven syndrome pairs span thirteen dimensions. Quotienting by four pairs gives skew lines with every triple spanning a five-dimensional space. The finite cover and extension tests exclude thirteen lines. At length sixteen, where twelve lines suffice, they exclude the required isotropic lifts.

## Reproduction and trust

The [profile](../../src/certbounds/ternary_rank13.py) is `ternary_rank13_v1` of `lp_farkas_exact`. The [finite programs](../../src/certbounds/rank13/) use Python 3.11 or newer with the standard library, C++17 with assertions enabled, and exact integer arithmetic. The registry also checks a separate integer Farkas dual against the general weight-enumerator rows at distance eight for each parameter pair. The finite checks cover distance seven. The ordinary dual alone would only give an upper bound of seven.

Run from an installed checkout with the development dependencies and a C++17 compiler named `c++`.

```sh
.venv/bin/pytest -q tests/test_ternary_rank13.py
./certify verify cells/q=03/n=0014/k=0001.yaml
./certify verify cells/q=03/n=0016/k=0003.yaml
```

The first command regenerates all nine certificates and compares each with its archived bytes. The [installation script](../../scripts/certify_ternary_rank13.py) installs improvements over the previous records and preserves the previous upper bounds in history. The checker recompiles the needed programs in a temporary directory. It hashes their actual output, including the generated bases and line configurations, and checks the corresponding census digest and the LP row digest separately. Repeated checks share completed enumerations within one process. The two length-specific branches and the longer family use different census digests.

These upper bounds have trust level L2. The verifier depends on the written arguments, the implementations, the compiler and the Python runtime. The Lean declarations retained in history prove the earlier bound of seven.
