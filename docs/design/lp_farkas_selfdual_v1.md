# lp_farkas_exact self-dual qutrit LP contract

`lp_farkas_exact` is an L2 universal upper-bound certificate with
`cert_schema_version: "1.2"` and
`encoding_profile: "macwilliams_rains_shadow_selfdual_v1"`. The row builder
and exact dual checker are in `src/certbounds/lp_bounds.py`.

## Scope and meaning

The profile supports only `q = 3`, `field_spec.p = 3`, `field_spec.m = 1`,
`k = 0`, and `distance_mode: pure`, with `2 <= n <= 64` and
`2 <= d_target <= n`. The field uses `modulus_poly: [0, 1]` and
`element_encoding: base_p_le`.

A valid dual proves infeasibility of the weight-enumerator constraints for
distance at least `d_target`. Subject to the trusted mathematics below, no
pure additive stabilizer code `[[n, 0, d_target]]_3` exists, and
`d_upper = d_target - 1`. Entry scopes may use `additive_stabilizer` or
`graph_state`, must use pure distance, and must match the certificate's
`(q, n, k)`. The certificate provides neither a construction nor a lower
bound nor a family classification.

## Variables and row order

The real primal variables are `x = (A_0, ..., A_n) >= 0`, in increasing
weight order. Set `z = d_target - 1`. With binomial coefficients outside
their ranges interpreted as zero, define

```text
K_j(r) = sum_b (-1)^b binom(r, b) binom(n-r, j-b) (q^2-1)^(j-b).
```

The equality rows `A_eq x = b_eq` are emitted in this exact order:

1. `a0`: `A_0 = 1`.
2. `total`: `sum_r A_r = q^n`.
3. `zero_j`, for `j = 1, ..., z`: `A_j = 0`.
4. `mw_j`, for `j = 0, ..., n`:
   `sum_r (K_j(r) - q^n delta_{jr}) A_r = 0`.

The inequality rows `A_ub x <= b_ub` follow in increasing `j = 0, ..., n`:

```text
shadow_j: sum_r -(q-1)^(n-r) (-1)^r K_j(r) A_r <= 0.
```

There are `n + z + 3` equality rows and `n + 1` inequality rows. Implicit
variable nonnegativity is not emitted as additional inequality rows.

Each MacWilliams and shadow row, including its right-hand side, is divided
by the nonnegative greatest common divisor of all its integer entries. A
zero row is unchanged. No sign normalization or row deletion occurs. The
`a0`, `total`, and `zero_j` rows already have divisor one. In particular,
redundant and zero rows retain their positions in the dual vectors.

## Row hash and artifact identity

`rows_sha256` is `sha256:` followed by the lowercase SHA-256 of UTF-8
canonical JSON with sorted keys and compact separators (`,` and `:`),
without a trailing newline. Its object is:

```text
{
  "profile": "macwilliams_rains_shadow_selfdual_v1",
  "q": decimal_string(q), "n": decimal_string(n), "z": decimal_string(z),
  "eq": [decimal_strings(row + [rhs]) for each equality row],
  "ub": [decimal_strings(row + [rhs]) for each inequality row]
}
```

Every integer in this payload is a decimal string, including `q`, `n`,
`z`, coefficients, and right-hand sides. Row names are not hashed. This
definition is implemented by `lp_bounds.rows_sha256(build_rows(3, n, z))`.

The outer certificate uses the existing RFC 8785 JCS SHA-256 artifact
identity and `certificates/sha256/<first2>/<hex64>.cert.json` layout. That
identity is separate from the row hash. The certificate contains no
`d_upper_witness`; `lp_farkas` has exactly `encoding_profile`, `rows_sha256`,
`y_eq`, and `y_ub`.

## Farkas check

The JSON dual arrays contain decimal strings: `y_eq` matches
`^-?[0-9]+$`, and `y_ub` matches `^[0-9]+$`. Strings preserve integers
larger than the exact numeric range of RFC 8785. The checker parses them
as integers and requires exactly one multiplier per regenerated row.

It checks, using integer arithmetic throughout:

```text
y_ub >= 0
c = y_eq^T A_eq + y_ub^T A_ub >= 0   (every column)
b = y_eq^T b_eq + y_ub^T b_ub < 0.
```

For any feasible nonnegative `x`, these conditions imply
`0 <= c x <= b < 0`, a contradiction. Equality multipliers may have
either sign. Duals need not be primitive or normalized. A row hash
mismatch, invalid parameter, malformed vector, or failed separation
condition rejects the certificate.

## Trusted mathematics

The checker verifies LP infeasibility exactly. It does not machine-check
that (i) the weight enumerator of a self-dual additive stabilizer code
satisfies the MacWilliams identity or (ii) the qudit shadow inequality
holds for such codes. The shadow rows are the form used in the source
preprint. Certificates that use no shadow row (all `y_ub` entries zero)
are independent of (ii).

No Lean formalization of either (i) or (ii) exists in this repository.
