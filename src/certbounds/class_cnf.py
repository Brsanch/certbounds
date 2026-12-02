"""Byte-deterministic class-existence CNF generators for class_nonexistence_lrat.

Pinned profile implemented here:

  graph_state_selfdual_v1

See docs/design/graph_state_selfdual_v1.md for the mathematical contract and
DIMACS emission order. Profiles listed in the certificate schema but not
implemented here fail closed in verify_certificate_math.
"""

from __future__ import annotations

from itertools import combinations
import hashlib
from typing import Any, Sequence

from certbounds.cnf import CnfArtifact, _CnfBuilder, scale_onehot
from certbounds.semantics import _is_int, is_prime

GRAPH_STATE_SELFDUAL_V1 = "graph_state_selfdual_v1"
IMPLEMENTED_CLASS_PROFILES = frozenset({GRAPH_STATE_SELFDUAL_V1})
UNIMPLEMENTED_CLASS_PROFILES = frozenset(
    {"systematic_rref_pivots_v1", "canonical_seed_cubes_v1"}
)
ALLOWED_CLASS_FAMILIES = frozenset({"graph_state", "additive_stabilizer"})


class ClassCnfError(ValueError):
    """Input rejected before DIMACS emission (invalid parameters / profile)."""


class ClassCnfUnimplemented(ClassCnfError):
    """A schema-listed encoding profile that is not yet implemented."""


def _require_int(name: str, value: Any, *, minimum: int | None = None) -> int:
    if not _is_int(value):
        raise ClassCnfError(f"{name} must be an integer, got {value!r}")
    ival = int(value)
    if minimum is not None and ival < minimum:
        raise ClassCnfError(f"{name}={ival} must be >= {minimum}")
    return ival


def _iter_canonical_vectors(p: int, n: int) -> list[tuple[int, ...]]:
    """Nonzero v in F_p^n whose first nonzero coordinate is 1, in lex order.

    Index ``idx`` is decomposed big-endian: v_0 is the most significant
    base-p digit and v_{n-1} is the least, so the emission order is
    lexicographic on (v_0, ..., v_{n-1}).
    """
    out: list[tuple[int, ...]] = []
    bound = p**n
    for idx in range(1, bound):
        v = [0] * n
        x = idx
        for j in range(n - 1, -1, -1):
            v[j] = x % p
            x //= p
        first = next(val for val in v if val != 0)
        if first == 1:
            out.append(tuple(v))
    return out


def _gamma_key(i: int, j: int) -> tuple[int, int]:
    return (i, j) if i <= j else (j, i)


def generate_class_existence_cnf(
    *,
    field_spec: dict[str, Any],
    parameters: dict[str, Any],
    encoding_profile: str,
    code_family: str,
    fixed_entries: Sequence[dict[str, Any]] = (),
) -> CnfArtifact:
    """Emit the class-existence DIMACS CNF for a pinned encoding profile.

    The formula is SAT iff there exists a code in the encoded class with
    parameters [[n, k, d_target]]_q (distance at least d_target). An UNSAT
    LRAT proof therefore establishes d_upper = d_target - 1.
    """
    if encoding_profile in UNIMPLEMENTED_CLASS_PROFILES:
        raise ClassCnfUnimplemented(
            f"encoding_profile={encoding_profile!r} is listed in the v1.2 schema "
            "but its DIMACS emission is not implemented"
        )
    if encoding_profile != GRAPH_STATE_SELFDUAL_V1:
        raise ClassCnfError(f"unsupported encoding_profile={encoding_profile!r}")
    return _generate_graph_state_selfdual_v1(
        field_spec=field_spec,
        parameters=parameters,
        code_family=code_family,
        fixed_entries=fixed_entries,
    )


def _generate_graph_state_selfdual_v1(
    *,
    field_spec: dict[str, Any],
    parameters: dict[str, Any],
    code_family: str,
    fixed_entries: Sequence[dict[str, Any]],
) -> CnfArtifact:
    if code_family not in ALLOWED_CLASS_FAMILIES:
        raise ClassCnfError(
            f"graph_state_selfdual_v1 requires code_family in {sorted(ALLOWED_CLASS_FAMILIES)}, "
            f"got {code_family!r}"
        )
    p = _require_int("field_spec.p", field_spec.get("p"), minimum=2)
    if not is_prime(p):
        raise ClassCnfError(f"field_spec.p={p} is not prime")
    m = _require_int("field_spec.m", field_spec.get("m"), minimum=1)
    q = _require_int("parameters.q", parameters.get("q"), minimum=2)
    n = _require_int("parameters.n", parameters.get("n"), minimum=1)
    k = _require_int("parameters.k", parameters.get("k"), minimum=0)
    d_target = _require_int("parameters.d_target", parameters.get("d_target"), minimum=2)
    distance_mode = parameters.get("distance_mode")
    if m != 1:
        raise ClassCnfError(
            f"graph_state_selfdual_v1 is pinned only for prime fields (m=1), got m={m}"
        )
    if q != p:
        raise ClassCnfError(f"parameters.q={q} must equal field_spec.p={p} when m=1")
    if k != 0:
        raise ClassCnfError(f"graph_state_selfdual_v1 requires k==0, got k={k}")
    if distance_mode != "pure":
        raise ClassCnfError(
            f"graph_state_selfdual_v1 requires distance_mode=='pure', got {distance_mode!r}"
        )
    if d_target > n + 1:
        raise ClassCnfError(f"d_target={d_target} must satisfy 2 <= d_target <= n+1={n + 1}")

    builder = _CnfBuilder()
    # Variable order (pinned): off-diagonal upper triangle in lex (i,j), then
    # diagonal Γ_ii for i = 0..n-1. Each entry is a one-hot F_p tuple.
    gamma: dict[tuple[int, int], tuple[int, ...]] = {}
    for i in range(n):
        for j in range(i + 1, n):
            gamma[(i, j)] = builder.alloc_fp(p, emit_amo=True)
    for i in range(n):
        gamma[(i, i)] = builder.alloc_fp(p, emit_amo=True)

    seen_pins: set[tuple[int, int]] = set()
    for fe in fixed_entries:
        row = _require_int("fixed_entries.row", fe.get("row"), minimum=0)
        col = _require_int("fixed_entries.col", fe.get("col"), minimum=0)
        val = _require_int("fixed_entries.val", fe.get("val"), minimum=0)
        part = fe.get("part")
        if part not in {"x", "z"}:
            raise ClassCnfError(
                f"graph_state_selfdual_v1 fixed_entries.part must be 'x' or 'z' "
                f"(adjacency pin), got {part!r}"
            )
        if row >= n or col >= n:
            raise ClassCnfError(
                f"fixed_entries row={row} col={col} must satisfy 0 <= row,col < n={n}"
            )
        if val >= p:
            raise ClassCnfError(f"fixed_entries.val={val} must satisfy val < p={p}")
        gkey = _gamma_key(row, col)
        if gkey in seen_pins:
            raise ClassCnfError(
                f"duplicate fixed_entries pin on symmetric entry {gkey} (row={row}, col={col})"
            )
        seen_pins.add(gkey)
        oh = gamma[gkey]
        builder.emit((oh[val],))

    def add_fp(acc: tuple[int, ...], rhs: tuple[int, ...]) -> tuple[int, ...]:
        z_fp = builder.alloc_fp(p, emit_amo=True)
        for a in range(p):
            for b in range(p):
                builder.emit((-acc[a], -rhs[b], z_fp[(a + b) % p]))
        return z_fp

    # Constant one-hots are not allocated; they are folded into weight constants.
    vectors = _iter_canonical_vectors(p, n)
    for v in vectors:
        w_vars: list[int] = []
        n_const_true = 0
        for j in range(n):
            terms: list[tuple[int, ...]] = []
            for i in range(n):
                if v[i] == 0:
                    continue
                g_oh = gamma[_gamma_key(i, j)]
                terms.append(g_oh if v[i] == 1 else scale_onehot(g_oh, v[i], p))
            if not terms:
                z_oh: tuple[int, ...] | None = None
            else:
                acc = terms[0]
                for rhs in terms[1:]:
                    acc = add_fp(acc, rhs)
                z_oh = acc
            if v[j] != 0:
                # X-part is nonzero, so the qudit is always in the support.
                n_const_true += 1
            elif z_oh is None:
                # v_j = 0 and z_j = 0 constantly: never in the support.
                pass
            else:
                w = builder.alloc_var()
                # w <-> (z != 0)  i.e. w <-> OR_{a=1}^{p-1} z[a]
                builder.emit((-w, *(z_oh[a] for a in range(1, p))))
                for a in range(1, p):
                    builder.emit((-z_oh[a], w))
                w_vars.append(w)

        # Require wt(P(v)) >= d_target, i.e. n_const_true + sum(w_vars) >= d_target.
        need = d_target - n_const_true
        if need <= 0:
            continue
        if need > len(w_vars):
            # This vector has weight < d_target for every Γ: the class is empty.
            contradiction = builder.alloc_var()
            builder.emit((contradiction,))
            builder.emit((-contradiction,))
            continue
        # At least `need` of the |T|=m variables are true: every subset of
        # size m-need+1 contains at least one true variable.
        m_w = len(w_vars)
        subset_size = m_w - need + 1
        for subset in combinations(range(m_w), subset_size):
            builder.emit(tuple(w_vars[idx] for idx in subset))

    raw_bytes, num_vars, num_clauses = builder.serialize()
    digest = "sha256:" + hashlib.sha256(raw_bytes).hexdigest()
    return CnfArtifact(
        cnf_bytes=raw_bytes,
        sha256=digest,
        num_vars=num_vars,
        num_clauses=num_clauses,
        encoder_version=GRAPH_STATE_SELFDUAL_V1,
        d_target=d_target,
        distance_mode="pure",
    )
