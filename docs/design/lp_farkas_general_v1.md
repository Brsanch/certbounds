# lp_farkas_exact general quantum LP contract

`lp_farkas_exact` supports a second L2 universal upper-bound encoding profile
with `cert_schema_version: "1.2"` and
`encoding_profile: "macwilliams_rains_shadow_general_v1"`. The existing
`macwilliams_rains_shadow_selfdual_v1` profile remains byte-for-byte unchanged.
Both profiles are implemented in `src/certbounds/lp_bounds.py` and checked in
`src/certbounds/semantics.py`.

## Scope and meaning

The profile supports any prime-power local dimension `2 <= q <= 64` with a
canonical `field_spec` validated by `FiniteField.from_field_spec(..., expected_q=q)`,
blocklength `1 <= n <= 64`, logical dimension `0 <= k <= n`, and target
distance `2 <= d_target <= n - k + 1` (`build_general_rows` itself accepts
`2 <= d_target <= n + 1`; certificate semantics restricts `d_target` to the
nontrivial range `2 <= d_target <= n - k + 1`).

Distance mode follows the CertBounds convention:

- `k == 0`: `parameters.distance_mode` must be `"pure"` (`K = 1`).
- `k >= 1`: `parameters.distance_mode` must be `"degenerate"` (`K = q^k`).

A valid dual proves infeasibility of the Shor-Laflamme weight-enumerator and
generalized Rains shadow linear program for an `((n, q^k, d_target))_q` quantum
code (`arXiv:quant-ph/9703048` and `arXiv:1708.06298`, Theorem 4, Eq. (76) and
Eq. (79)). Subject to the trusted mathematics below, no general quantum code
`((n, q^k, d_target))_q` exists under the declared distance mode, certifying
`d_upper = d_target - 1`. Entry scopes on cells or claims may use
`general_quantum` or any stabilizer family (`additive_stabilizer`, etc.;
`graph_state` additionally requires `k == 0`), must match `(q, n, k)` and
`distance_mode`, and cannot use the certificate as a lower bound or family
classification.

## Variables and row order

The primal variables are `x = (A_0, ..., A_n) >= 0`, representing the normalized
Shor-Laflamme weight enumerator of a rank-`K` orthogonal projector `P` with
`K = q^k` and `A_0 = 1`. Set `z = d_target - 1`. With out-of-range binomial
coefficients interpreted as zero, define:

```text
K_j(r)       = sum_b (-1)^b binom(r, b) binom(n-r, j-b) (q^2-1)^(j-b)
tilde_K_j(r) = sum_b (-1)^b binom(r, b) binom(n-r, j-b) (q-1)^((n-r)-(j-b)) (q+1)^(j-b)
```

### Pure `k = 0` (`K = 1`)

The equality rows `A_eq x = b_eq` are emitted in this exact order:

1. `a0`: `A_0 = 1`.
2. `total`: `sum_r A_r = q^n`.
3. `zero_j`, for `j = 1, ..., z`: `A_j = 0`.
4. `mw_j`, for `j = 0, ..., n`: `sum_r K_j(r) A_r - q^n A_j = 0`.

The inequality rows `A_ub x <= b_ub` are emitted for `j = 0, ..., n`:

```text
shadow_j: sum_r -(-1)^r tilde_K_j(r) A_r <= 0.
```

### Degenerate `k >= 1` (`K = q^k`)

By completeness of the unitary operator basis (`Tr(P^2) = K = q^k`), every
rank-`q^k` projector satisfies `sum_r A_r = q^(n-k)` (`B_0 = A_0 = 1`). Degenerate
quantum error correction requires `B_j = A_j` (not `A_j = 0`) for
`1 <= j <= d_target - 1`, where `B_j = q^(k-n) sum_r K_j(r) A_r`, while
Cauchy-Schwarz gives `B_j >= A_j` for `d_target <= j <= n`.

The equality rows `A_eq x = b_eq` are emitted in this exact order:

1. `a0`: `A_0 = 1`.
2. `total`: `sum_r A_r = q^(n-k)`.
3. `mw_j`, for `j = 1, ..., z`: `sum_r K_j(r) A_r - q^(n-k) A_j = 0`.

The inequality rows `A_ub x <= b_ub` are emitted in this exact order:

1. `cs_j`, for `j = z + 1, ..., n`: `q^(n-k) A_j - sum_r K_j(r) A_r <= 0`.
2. `shadow_j`, for `j = 0, ..., n`: `sum_r -(-1)^r tilde_K_j(r) A_r <= 0`.

Each `mw_j`, `cs_j`, and `shadow_j` row (together with its right-hand side `0`)
is divided by the nonnegative greatest common divisor of its entries; a zero row
is unchanged, and no rows are dropped or reordered.

## Row hash and Farkas verification

`rows_sha256` is `sha256:` followed by the lowercase SHA-256 of UTF-8 canonical
JSON (`sort_keys=True`, compact separators `,` and `:`) over:

```text
{
  "eq": [decimal_strings(row + [rhs]) for each equality row],
  "k": decimal_string(k),
  "n": decimal_string(n),
  "profile": "macwilliams_rains_shadow_general_v1",
  "q": decimal_string(q),
  "ub": [decimal_strings(row + [rhs]) for each inequality row],
  "z": decimal_string(z)
}
```

Farkas verification uses exact Python arbitrary-precision integers via
`lp_bounds.verify_farkas(rows, y_eq, y_ub)`:

```text
y_ub >= 0
y_eq^T A_eq + y_ub^T A_ub >= 0   (componentwise across columns 0..n)
y_eq^T b_eq + y_ub^T b_ub < 0.
```

## Trusted mathematics

The checker verifies exact LP infeasibility in arbitrary-precision integer
arithmetic. It trusts (i) the quantum MacWilliams identity and degenerate
error-correction conditions for rank-`q^k` projectors (`arXiv:quant-ph/9703048`)
and (ii) nonnegativity of the generalized shadow enumerator for all local
dimensions `q >= 2` (`arXiv:1708.06298`, Theorem 4, Eq. (79)).
