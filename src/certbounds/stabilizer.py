"""Exact GF(q) arithmetic, Conway polynomial pins, and stabilizer tableau checks (spec §5.1)."""

from __future__ import annotations

from dataclasses import dataclass
import json
from pathlib import Path
from typing import Any, Sequence

import yaml

from certbounds.diagnostics import Diagnostic, json_pointer
from certbounds.schemas import _UniqueKeySafeLoader, _json_unique_object_pairs
from certbounds.semantics import _is_int, is_prime

# Pinned monic Conway polynomials Conway(p, m) in little-endian [c_0, ..., c_{m-1}, 1].
# Matches spec §5.1 pins and covers m <= 6 for q <= 64 plus 2m extensions for fq2_hermitian.
CONWAY_POLYNOMIALS: dict[tuple[int, int], tuple[int, ...]] = {
    (2, 2): (1, 1, 1),
    (2, 3): (1, 1, 0, 1),
    (2, 4): (1, 1, 0, 0, 1),
    (2, 5): (1, 0, 1, 0, 0, 1),
    (2, 6): (1, 1, 0, 1, 1, 0, 1),
    (3, 2): (2, 2, 1),
    (3, 3): (1, 2, 0, 1),
    (3, 4): (2, 0, 0, 2, 1),
    (5, 2): (2, 4, 1),
    (7, 2): (3, 6, 1),
}

SUPPORTED_LINEARITIES: frozenset[str] = frozenset(
    {"fp_additive", "fq_linear", "css_fq_linear", "graph_state_fq", "fq2_hermitian"}
)


def factor_prime_power(q: int) -> tuple[int, int]:
    """Factor a prime power q == p^m into (p, m) with p prime and m >= 1."""
    if not _is_int(q) or q < 2:
        raise ValueError(f"q={q!r} is not a prime power >= 2")
    d = 2
    temp = q
    while d * d <= temp:
        if temp % d == 0:
            m = 0
            while temp % d == 0:
                temp //= d
                m += 1
            if temp != 1:
                raise ValueError(f"q={q} is not a prime power")
            return d, m
        d += 1 if d == 2 else 2
    return q, 1


def canonical_modulus_poly(p: int, m: int) -> list[int]:
    """Return the pinned canonical modulus polynomial for GF(p^m)."""
    if not _is_int(p) or not is_prime(p):
        raise ValueError(f"p={p!r} is not prime")
    if not _is_int(m) or m < 1:
        raise ValueError(f"m={m!r} must be an integer >= 1")
    if m == 1:
        return [0, 1]
    poly = CONWAY_POLYNOMIALS.get((p, m))
    if poly is None:
        raise ValueError(f"Conway polynomial for (p={p}, m={m}) is not pinned in v1.2")
    return list(poly)


def default_field_spec(q: int) -> dict[str, Any]:
    """Build the canonical v1.2 FieldSpec dict for prime power q."""
    p, m = factor_prime_power(q)
    return {
        "p": p,
        "m": m,
        "modulus_poly": canonical_modulus_poly(p, m),
        "element_encoding": "base_p_le",
    }


def idx_x(i: int, j: int, m: int) -> int:
    """Spec §5.1 X-coordinate index in F_p^{2mn}."""
    return 2 * m * i + j


def idx_z(i: int, j: int, m: int) -> int:
    """Spec §5.1 Z-coordinate index in F_p^{2mn}."""
    return 2 * m * i + m + j


class FiniteField:
    """Exact arithmetic for GF(q) = F_p[alpha]/(modulus_poly(alpha)) in base_p_le."""

    def __init__(self, p: int, m: int, modulus_poly: Sequence[int]) -> None:
        if not _is_int(p) or not is_prime(p):
            raise ValueError(f"Field characteristic p={p!r} is not prime")
        if not _is_int(m) or m < 1:
            raise ValueError(f"Extension degree m={m!r} must be >= 1")
        expected = canonical_modulus_poly(p, m)
        poly_list = list(modulus_poly)
        if poly_list != expected:
            raise ValueError(
                f"modulus_poly={poly_list} does not match pinned polynomial {expected} for (p={p}, m={m})"
            )
        self.p = p
        self.m = m
        self.q = p**m
        self.modulus_poly: tuple[int, ...] = tuple(poly_list)
        self._powers_p: tuple[int, ...] = tuple(p**j for j in range(m))
        self._trace_gram_cache: list[list[int]] | None = None

    @classmethod
    def from_field_spec(cls, field_spec: dict[str, Any], expected_q: int | None = None) -> "FiniteField":
        if not isinstance(field_spec, dict):
            raise ValueError("field_spec must be an object")
        encoding = field_spec.get("element_encoding")
        if encoding != "base_p_le":
            raise ValueError(f"element_encoding must be 'base_p_le', got {encoding!r}")
        p = field_spec.get("p")
        m = field_spec.get("m")
        modulus_poly = field_spec.get("modulus_poly")
        if not _is_int(p) or not _is_int(m):
            raise ValueError("field_spec.p and field_spec.m must be integers")
        if not isinstance(modulus_poly, list) or not all(_is_int(c) for c in modulus_poly):
            raise ValueError("field_spec.modulus_poly must be a list of integers")
        field = cls(p=p, m=m, modulus_poly=modulus_poly)
        if expected_q is not None and field.q != expected_q:
            raise ValueError(f"field_spec p^m = {p}^{m} = {field.q} != parameters.q = {expected_q}")
        return field

    def check_elem(self, u: int) -> int:
        if not _is_int(u) or u < 0 or u >= self.q:
            raise ValueError(f"Field element {u!r} out of range [0, {self.q - 1}]")
        return u

    def decode(self, u: int) -> tuple[int, ...]:
        """Decode u in {0, ..., q-1} to (a_0, ..., a_{m-1}) in F_p^m (base_p_le)."""
        self.check_elem(u)
        if self.m == 1:
            return (u,)
        p = self.p
        return tuple((u // pw) % p for pw in self._powers_p)

    def encode(self, vec: Sequence[int]) -> int:
        """Encode (a_0, ..., a_{m-1}) in F_p^m to integer in {0, ..., q-1}."""
        if len(vec) != self.m:
            raise ValueError(f"Expected vector of length {self.m}, got {len(vec)}")
        p = self.p
        total = 0
        for coeff, pw in zip(vec, self._powers_p):
            total += (coeff % p) * pw
        return total

    def add(self, a: int, b: int) -> int:
        self.check_elem(a)
        self.check_elem(b)
        if self.m == 1:
            return (a + b) % self.p
        va = self.decode(a)
        vb = self.decode(b)
        p = self.p
        return self.encode([(x + y) % p for x, y in zip(va, vb)])

    def sub(self, a: int, b: int) -> int:
        self.check_elem(a)
        self.check_elem(b)
        if self.m == 1:
            return (a - b) % self.p
        va = self.decode(a)
        vb = self.decode(b)
        p = self.p
        return self.encode([(x - y) % p for x, y in zip(va, vb)])

    def neg(self, a: int) -> int:
        return self.sub(0, a)

    def mul(self, a: int, b: int) -> int:
        self.check_elem(a)
        self.check_elem(b)
        if a == 0 or b == 0:
            return 0
        if self.m == 1:
            return (a * b) % self.p
        p = self.p
        m = self.m
        va = self.decode(a)
        vb = self.decode(b)
        prod = [0] * (2 * m - 1)
        for i, ai in enumerate(va):
            if ai:
                for j, bj in enumerate(vb):
                    if bj:
                        prod[i + j] = (prod[i + j] + ai * bj) % p
        # Reduce modulo monic modulus_poly of degree m
        mod = self.modulus_poly
        for deg in range(2 * m - 2, m - 1, -1):
            coef = prod[deg]
            if coef:
                shift = deg - m
                for j in range(m + 1):
                    prod[shift + j] = (prod[shift + j] - coef * mod[j]) % p
        return self.encode(prod[:m])

    def pow(self, a: int, exp: int) -> int:
        self.check_elem(a)
        if exp < 0:
            return self.pow(self.inv(a), -exp)
        res = 1
        base = a
        e = exp
        while e > 0:
            if e & 1:
                res = self.mul(res, base)
            base = self.mul(base, base)
            e >>= 1
        return res

    def inv(self, a: int) -> int:
        self.check_elem(a)
        if a == 0:
            raise ZeroDivisionError("Zero has no multiplicative inverse in GF(q)")
        if self.m == 1:
            return pow(a, -1, self.p)
        return self.pow(a, self.q - 2)

    def basis_powers(self) -> tuple[int, ...]:
        """Return (1, alpha, ..., alpha^{m-1}) encoded in base_p_le."""
        return self._powers_p

    def trace(self, a: int) -> int:
        """Compute Tr_{F_q / F_p}(a) = sum_{k=0}^{m-1} a^{p^k} in F_p."""
        self.check_elem(a)
        if self.m == 1:
            return a % self.p
        acc = 0
        cur = a
        for _ in range(self.m):
            acc = self.add(acc, cur)
            cur = self.pow(cur, self.p)
        vec = self.decode(acc)
        if any(v != 0 for v in vec[1:]):
            raise RuntimeError(f"Trace result {vec} did not lie in prime subfield F_{self.p}")
        return vec[0]

    def trace_gram_matrix(self) -> list[list[int]]:
        """Compute invertible m x m trace Gram matrix T_{j,j'} = Tr(alpha^{j+j'}) mod p."""
        if self._trace_gram_cache is not None:
            return [row[:] for row in self._trace_gram_cache]
        if self.m == 1:
            self._trace_gram_cache = [[1]]
            return [[1]]
        alpha = self.p  # polynomial x = 0 + 1*x
        taus: list[int] = []
        cur = 1
        for _ in range(2 * self.m - 1):
            taus.append(self.trace(cur))
            cur = self.mul(cur, alpha)
        T = [[taus[j + jp] % self.p for jp in range(self.m)] for j in range(self.m)]
        # Verify det(T) != 0 mod p via rank check
        rref_T, pivots = rref_fp(T, self.p, num_cols=self.m)
        if len(pivots) != self.m or len(rref_T) != self.m:
            raise RuntimeError(f"Trace Gram matrix is singular over F_{self.p}")
        self._trace_gram_cache = T
        return [row[:] for row in T]


def rref_fp(
    matrix: Sequence[Sequence[int]], p: int, num_cols: int | None = None
) -> tuple[list[list[int]], tuple[int, ...]]:
    """Compute unique canonical F_p RREF, returning (nonzero_rows, pivot_cols)."""
    if not matrix:
        return [], ()
    cols = num_cols if num_cols is not None else len(matrix[0])
    A = [[v % p for v in row] for row in matrix]
    num_rows = len(A)
    pivots: list[int] = []
    r = 0
    for c in range(cols):
        if r >= num_rows:
            break
        piv = None
        for i in range(r, num_rows):
            if A[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        if piv != r:
            A[r], A[piv] = A[piv], A[r]
        inv = pow(A[r][c], -1, p)
        if inv != 1:
            A[r] = [(v * inv) % p for v in A[r]]
        for i in range(num_rows):
            if i != r and A[i][c] != 0:
                factor = A[i][c]
                A[i] = [(A[i][j] - factor * A[r][j]) % p for j in range(cols)]
        pivots.append(c)
        r += 1
    return A[:r], tuple(pivots)


def rank_gf(matrix: Sequence[Sequence[int]], field: FiniteField) -> int:
    """Compute exact rank of a matrix over GF(q)."""
    if not matrix:
        return 0
    rows = len(matrix)
    cols = len(matrix[0])
    A = [list(row) for row in matrix]
    r = 0
    for c in range(cols):
        if r >= rows:
            break
        piv = None
        for i in range(r, rows):
            if A[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        if piv != r:
            A[r], A[piv] = A[piv], A[r]
        inv = field.inv(A[r][c])
        if inv != 1:
            A[r] = [field.mul(v, inv) for v in A[r]]
        for i in range(rows):
            if i != r and A[i][c] != 0:
                factor = A[i][c]
                A[i] = [field.sub(A[i][j], field.mul(factor, A[r][j])) for j in range(cols)]
        r += 1
    return r


def build_omega_tr(T: Sequence[Sequence[int]], n: int, p: int) -> list[list[int]]:
    """Build the 2mn x 2mn block-diagonal trace-symplectic form Omega_Tr mod p."""
    m = len(T)
    size = 2 * m * n
    omega = [[0] * size for _ in range(size)]
    for i in range(n):
        base = 2 * m * i
        for r in range(m):
            for c in range(m):
                val = T[r][c] % p
                omega[base + r][base + m + c] = val
                omega[base + m + r][base + c] = (-val) % p
    return omega


def multiply_right_omega_tr(
    G: Sequence[Sequence[int]], T: Sequence[Sequence[int]], n: int, p: int
) -> list[list[int]]:
    """Compute H_symp = (G * Omega_Tr) mod p using the 2m x 2m block structure."""
    m = len(T)
    cols = 2 * m * n
    out: list[list[int]] = []
    for row in G:
        h_row = [0] * cols
        for i in range(n):
            base = 2 * m * i
            # X-part of h_row = -z_i * T = -sum_a z_i[a] * T[a][b]
            # Z-part of h_row = +x_i * T = +sum_a x_i[a] * T[a][b]
            for b in range(m):
                acc_x = 0
                acc_z = 0
                for a in range(m):
                    t_ab = T[a][b]
                    if t_ab:
                        acc_x -= row[base + m + a] * t_ab
                        acc_z += row[base + a] * t_ab
                h_row[base + b] = acc_x % p
                h_row[base + m + b] = acc_z % p
        out.append(h_row)
    return out


def symplectic_inner_product_fp(
    v1: Sequence[int], v2: Sequence[int], T: Sequence[Sequence[int]], n: int, p: int
) -> int:
    """Compute v1 * Omega_Tr * v2^T mod p."""
    m = len(T)
    acc = 0
    for i in range(n):
        base = 2 * m * i
        for a in range(m):
            xa = v1[base + a]
            za = v1[base + m + a]
            if not xa and not za:
                continue
            for b in range(m):
                t_ab = T[a][b]
                if t_ab:
                    acc += (xa * v2[base + m + b] - za * v2[base + b]) * t_ab
    return acc % p


def flatten_pauli_row(x: Sequence[int], z: Sequence[int], field: FiniteField) -> list[int]:
    """Flatten (x | z) in F_q^{2n} into F_p^{2mn} via idx_X and idx_Z (§5.1)."""
    n = len(x)
    m = field.m
    flat = [0] * (2 * m * n)
    for i in range(n):
        vx = field.decode(x[i])
        vz = field.decode(z[i])
        for j in range(m):
            flat[idx_x(i, j, m)] = vx[j]
            flat[idx_z(i, j, m)] = vz[j]
    return flat


class HermitianProjector:
    """Spec §5.1 R2-10 explicit Conway-compatible projection F_{q^2} -> F_q^2."""

    def __init__(self, base_field: FiniteField) -> None:
        p = base_field.p
        m = base_field.m
        self.base_field = base_field
        self.ext_field = FiniteField(p=p, m=2 * m, modulus_poly=canonical_modulus_poly(p, 2 * m))
        self.gamma = p  # root of Conway(p, 2m) in base_p_le
        self.gamma_q = self.ext_field.pow(self.gamma, base_field.q)

        # Conway-compatible subfield basis {1, alpha, ..., alpha^{m-1}} inside F_{q^2}
        if m == 1:
            self.subfield_basis = (1,)
        else:
            alpha_ext = self.ext_field.pow(self.gamma, base_field.q + 1)
            # Sanity-verify Conway(p, m)(alpha_ext) == 0 in F_{q^2}
            val = 0
            pwr = 1
            for coeff in base_field.modulus_poly:
                if coeff:
                    val = self.ext_field.add(val, self.ext_field.mul(coeff, pwr))
                pwr = self.ext_field.mul(pwr, alpha_ext)
            if val != 0:
                raise RuntimeError(
                    f"Conway subfield compatibility failed for (p={p}, m={m}): eval={val}"
                )
            self.subfield_basis = tuple(self.ext_field.pow(alpha_ext, j) for j in range(m))

        # Build 2m x m basis matrix M over F_p and compute m x 2m left inverse P_{F_q}
        # by reducing [M | I_{2m}] to RREF over F_p.
        two_m = 2 * m
        cols_decoded = [self.ext_field.decode(b) for b in self.subfield_basis]
        aug = [
            [cols_decoded[j][row] for j in range(m)]
            + [1 if row == k else 0 for k in range(two_m)]
            for row in range(two_m)
        ]
        rref_aug, pivots = rref_fp(aug, p, num_cols=m + two_m)
        if pivots[:m] != tuple(range(m)):
            raise RuntimeError("Subfield basis matrix is not full column rank")
        self.left_inverse: tuple[tuple[int, ...], ...] = tuple(
            tuple(rref_aug[row][m : m + two_m]) for row in range(m)
        )

    def project_to_fq(self, y_ext: int) -> int:
        """Project Frobenius-fixed y in F_q subset F_{q^2} to base_p_le integer in {0..q-1}."""
        p = self.base_field.p
        m = self.base_field.m
        if self.ext_field.pow(y_ext, self.base_field.q) != y_ext:
            raise ValueError(f"Element {y_ext} in F_{{q^2}} is not Frobenius-fixed (not in F_q)")
        vec_2m = self.ext_field.decode(y_ext)
        coords = [
            sum(self.left_inverse[j][t] * vec_2m[t] for t in range(2 * m)) % p
            for j in range(m)
        ]
        # Verify exact reconstruction in F_{q^2}
        recon = 0
        for coeff, basis_elem in zip(coords, self.subfield_basis):
            if coeff:
                recon = self.ext_field.add(recon, self.ext_field.mul(coeff, basis_elem))
        if recon != y_ext:
            raise ValueError(f"Element {y_ext} failed subfield projection reconstruction")
        return self.base_field.encode(coords)

    def psi_vector(self, h_row: Sequence[int]) -> tuple[list[int], list[int]]:
        """Map h in F_{q^2}^n to psi(h) = (u + u^q | gamma*u + gamma^q*u^q) in F_q^{2n}."""
        ef = self.ext_field
        q = self.base_field.q
        xs: list[int] = []
        zs: list[int] = []
        for u in h_row:
            uq = ef.pow(u, q)
            x_ext = ef.add(u, uq)
            z_ext = ef.add(ef.mul(self.gamma, u), ef.mul(self.gamma_q, uq))
            xs.append(self.project_to_fq(x_ext))
            zs.append(self.project_to_fq(z_ext))
        return xs, zs


@dataclass(frozen=True)
class ValidatedStabilizer:
    """Result of spec §5.1 stabilizer tableau validation."""

    field: FiniteField
    n: int
    k: int
    r: int
    linearity: str
    trace_gram: list[list[int]]
    g_tilde: list[list[int]]
    g_rref: list[list[int]]
    pivot_cols: tuple[int, ...]


def validate_stabilizer_tableau(
    field_spec: dict[str, Any],
    parameters: dict[str, Any],
    stabilizer: dict[str, Any],
    display_path: str = "<stabilizer>",
) -> tuple[ValidatedStabilizer | None, list[Diagnostic]]:
    """Validate field_spec, parameters, and stabilizer tableau per spec §5.1 (fail-closed)."""
    diagnostics: list[Diagnostic] = []

    if not isinstance(parameters, dict):
        return None, [Diagnostic(display_path, "/parameters", "invalid_parameters", "parameters must be an object")]
    if not isinstance(stabilizer, dict):
        return None, [Diagnostic(display_path, "/stabilizer", "invalid_stabilizer", "stabilizer must be an object")]

    q = parameters.get("q")
    n = parameters.get("n")
    k = parameters.get("k")
    distance_mode = parameters.get("distance_mode")

    if not _is_int(q) or q < 2:
        diagnostics.append(Diagnostic(display_path, "/parameters/q", "invalid_q", f"Invalid q={q!r}"))
    if not _is_int(n) or n < 1:
        diagnostics.append(Diagnostic(display_path, "/parameters/n", "invalid_n", f"Invalid n={n!r}"))
    if not _is_int(k) or k < 0:
        diagnostics.append(Diagnostic(display_path, "/parameters/k", "invalid_k", f"Invalid k={k!r}"))
    if _is_int(n) and _is_int(k) and not (0 <= k <= n):
        diagnostics.append(
            Diagnostic(display_path, "/parameters/k", "invalid_k_range", f"k={k} must satisfy 0 <= k <= n={n}")
        )
    if distance_mode is not None and distance_mode not in {"pure", "degenerate"}:
        diagnostics.append(
            Diagnostic(
                display_path,
                "/parameters/distance_mode",
                "invalid_distance_mode",
                f"distance_mode must be 'pure' or 'degenerate', got {distance_mode!r}",
            )
        )
    if _is_int(k) and k == 0 and distance_mode is not None and distance_mode != "pure":
        diagnostics.append(
            Diagnostic(
                display_path,
                "/parameters/distance_mode",
                "k_zero_requires_pure",
                f"k == 0 requires distance_mode == 'pure', got {distance_mode!r}",
            )
        )

    try:
        field = FiniteField.from_field_spec(field_spec, expected_q=q if _is_int(q) else None)
    except ValueError as exc:
        diagnostics.append(Diagnostic(display_path, "/field_spec", "invalid_field_spec", str(exc)))
        return None, diagnostics

    if diagnostics:
        return None, diagnostics

    assert _is_int(n) and _is_int(k) and _is_int(q)
    p = field.p
    m = field.m
    r = m * (n - k)
    linearity = stabilizer.get("linearity")
    if not isinstance(linearity, str) or linearity not in SUPPORTED_LINEARITIES:
        return None, [
            Diagnostic(
                display_path,
                "/stabilizer/linearity",
                "invalid_linearity",
                f"Unsupported stabilizer linearity {linearity!r}",
            )
        ]

    if linearity == "graph_state_fq" and k != 0:
        return None, [
            Diagnostic(
                display_path,
                "/stabilizer/linearity",
                "graph_state_nonzero_k",
                f"graph_state_fq is valid only when k == 0 (got k={k})",
            )
        ]

    trace_gram = field.trace_gram_matrix()

    # Handle k == n (r == 0): empty generators required
    if k == n:
        if linearity == "fq2_hermitian":
            if "generators" in stabilizer:
                diagnostics.append(
                    Diagnostic(
                        display_path,
                        "/stabilizer",
                        "unexpected_generators_key",
                        "fq2_hermitian must use 'hermitian_fq2_generators', not 'generators'",
                    )
                )
            h_gens = stabilizer.get("hermitian_fq2_generators")
            if not isinstance(h_gens, list) or len(h_gens) != 0:
                diagnostics.append(
                    Diagnostic(
                        display_path,
                        "/stabilizer/hermitian_fq2_generators",
                        "nonempty_generators_for_k_eq_n",
                        "k == n requires hermitian_fq2_generators == []",
                    )
                )
        else:
            if "hermitian_fq2_generators" in stabilizer:
                diagnostics.append(
                    Diagnostic(
                        display_path,
                        "/stabilizer",
                        "unexpected_generators_key",
                        f"{linearity} must use 'generators', not 'hermitian_fq2_generators'",
                    )
                )
            gens = stabilizer.get("generators")
            if not isinstance(gens, list) or len(gens) != 0:
                diagnostics.append(
                    Diagnostic(
                        display_path,
                        "/stabilizer/generators",
                        "nonempty_generators_for_k_eq_n",
                        "k == n requires generators == []",
                    )
                )
        if diagnostics:
            return None, diagnostics
        return (
            ValidatedStabilizer(
                field=field,
                n=n,
                k=k,
                r=0,
                linearity=linearity,
                trace_gram=trace_gram,
                g_tilde=[],
                g_rref=[],
                pivot_cols=(),
            ),
            [],
        )

    # Helper to parse & bounds-check generators list
    def _parse_xz_generators() -> list[tuple[list[int], list[int]]] | None:
        if "hermitian_fq2_generators" in stabilizer:
            diagnostics.append(
                Diagnostic(
                    display_path,
                    "/stabilizer",
                    "unexpected_generators_key",
                    f"{linearity} must use 'generators', not 'hermitian_fq2_generators'",
                )
            )
        gens = stabilizer.get("generators")
        if not isinstance(gens, list):
            diagnostics.append(
                Diagnostic(display_path, "/stabilizer/generators", "missing_generators", "generators must be a list")
            )
            return None
        parsed: list[tuple[list[int], list[int]]] = []
        for idx, row in enumerate(gens):
            if not isinstance(row, dict):
                diagnostics.append(
                    Diagnostic(
                        display_path,
                        json_pointer(["stabilizer", "generators", idx]),
                        "invalid_generator_row",
                        "Generator row must be an object with 'x' and 'z'",
                    )
                )
                continue
            x_vec = row.get("x")
            z_vec = row.get("z")
            for part_name, vec in (("x", x_vec), ("z", z_vec)):
                if not isinstance(vec, list):
                    diagnostics.append(
                        Diagnostic(
                            display_path,
                            json_pointer(["stabilizer", "generators", idx, part_name]),
                            "invalid_generator_row",
                            f"Generator row {idx}.{part_name} must be a list",
                        )
                    )
                    continue
                if len(vec) != n:
                    diagnostics.append(
                        Diagnostic(
                            display_path,
                            json_pointer(["stabilizer", "generators", idx, part_name]),
                            "stabilizer_length_mismatch",
                            f"Generator row {idx}.{part_name} length {len(vec)} != n={n}",
                        )
                    )
                if any(not _is_int(v) or v < 0 or v >= q for v in vec):
                    diagnostics.append(
                        Diagnostic(
                            display_path,
                            json_pointer(["stabilizer", "generators", idx, part_name]),
                            "stabilizer_entry_out_of_range",
                            f"Generator row {idx}.{part_name} has value outside [0, q-1={q - 1}]",
                        )
                    )
            if isinstance(x_vec, list) and isinstance(z_vec, list) and len(x_vec) == n and len(z_vec) == n:
                parsed.append((list(x_vec), list(z_vec)))
        return None if diagnostics else parsed

    def _check_fq_isotropy(rows_fq: list[tuple[list[int], list[int]]]) -> None:
        num = len(rows_fq)
        for a in range(num):
            xa, za = rows_fq[a]
            for b in range(a + 1, num):
                xb, zb = rows_fq[b]
                acc = 0
                for i in range(n):
                    term = field.sub(field.mul(xa[i], zb[i]), field.mul(za[i], xb[i]))
                    acc = field.add(acc, term)
                if acc != 0:
                    diagnostics.append(
                        Diagnostic(
                            display_path,
                            "/stabilizer/generators",
                            "fq_symplectic_non_isotropic",
                            f"F_q-symplectic inner product of rows ({a}, {b}) is {acc} != 0",
                        )
                    )
                    return

    def _expand_fq_rows(rows_fq: list[tuple[list[int], list[int]]]) -> list[list[int]]:
        basis = field.basis_powers()
        expanded: list[list[int]] = []
        for x_row, z_row in rows_fq:
            for alpha_j in basis:
                sx = [field.mul(alpha_j, v) for v in x_row]
                sz = [field.mul(alpha_j, v) for v in z_row]
                expanded.append(flatten_pauli_row(sx, sz, field))
        return expanded

    g_tilde: list[list[int]] = []

    if linearity == "fp_additive":
        rows = _parse_xz_generators()
        if rows is None:
            return None, diagnostics
        if len(rows) != r:
            diagnostics.append(
                Diagnostic(
                    display_path,
                    "/stabilizer/generators",
                    "generator_count_mismatch",
                    f"fp_additive requires len(generators) == m*(n-k) = {r}, got {len(rows)}",
                )
            )
            return None, diagnostics
        g_tilde = [flatten_pauli_row(xr, zr, field) for xr, zr in rows]

    elif linearity in {"fq_linear", "css_fq_linear", "graph_state_fq"}:
        rows = _parse_xz_generators()
        if rows is None:
            return None, diagnostics
        expected_count = n if linearity == "graph_state_fq" else (n - k)
        if len(rows) != expected_count:
            diagnostics.append(
                Diagnostic(
                    display_path,
                    "/stabilizer/generators",
                    "generator_count_mismatch",
                    f"{linearity} requires len(generators) == {expected_count}, got {len(rows)}",
                )
            )
            return None, diagnostics

        if linearity == "css_fq_linear":
            for idx, (xr, zr) in enumerate(rows):
                if any(v != 0 for v in xr) and any(v != 0 for v in zr):
                    diagnostics.append(
                        Diagnostic(
                            display_path,
                            json_pointer(["stabilizer", "generators", idx]),
                            "css_mixed_row",
                            f"css_fq_linear generator row {idx} must have x == 0^n or z == 0^n",
                        )
                    )
        elif linearity == "graph_state_fq":
            for i in range(n):
                xr, zr = rows[i]
                expected_x = [1 if j == i else 0 for j in range(n)]
                if xr != expected_x:
                    diagnostics.append(
                        Diagnostic(
                            display_path,
                            json_pointer(["stabilizer", "generators", i, "x"]),
                            "graph_state_x_not_identity",
                            f"graph_state_fq row {i}.x must equal standard basis vector e_{i}",
                        )
                    )
                if zr[i] != 0:
                    diagnostics.append(
                        Diagnostic(
                            display_path,
                            json_pointer(["stabilizer", "generators", i, "z", i]),
                            "graph_state_nonzero_diagonal",
                            f"graph_state_fq adjacency diagonal Gamma[{i}][{i}] must be 0, got {zr[i]}",
                        )
                    )
                for j in range(i + 1, n):
                    if zr[j] != rows[j][1][i]:
                        diagnostics.append(
                            Diagnostic(
                                display_path,
                                json_pointer(["stabilizer", "generators", i, "z", j]),
                                "graph_state_not_symmetric",
                                f"graph_state_fq Gamma[{i}][{j}]={zr[j]} != Gamma[{j}][{i}]={rows[j][1][i]}",
                            )
                        )

        _check_fq_isotropy(rows)
        if diagnostics:
            return None, diagnostics
        g_tilde = _expand_fq_rows(rows)

    elif linearity == "fq2_hermitian":
        if "generators" in stabilizer:
            diagnostics.append(
                Diagnostic(
                    display_path,
                    "/stabilizer",
                    "unexpected_generators_key",
                    "fq2_hermitian must use 'hermitian_fq2_generators', not 'generators'",
                )
            )
        if (n - k) % 2 != 0:
            diagnostics.append(
                Diagnostic(
                    display_path,
                    "/parameters",
                    "hermitian_odd_codimension",
                    f"fq2_hermitian requires (n - k) mod 2 == 0, got n - k = {n - k}",
                )
            )
            return None, diagnostics
        k_h = (n - k) // 2
        h_gens = stabilizer.get("hermitian_fq2_generators")
        if not isinstance(h_gens, list):
            diagnostics.append(
                Diagnostic(
                    display_path,
                    "/stabilizer/hermitian_fq2_generators",
                    "missing_generators",
                    "hermitian_fq2_generators must be a list",
                )
            )
            return None, diagnostics
        if len(h_gens) != k_h:
            diagnostics.append(
                Diagnostic(
                    display_path,
                    "/stabilizer/hermitian_fq2_generators",
                    "generator_count_mismatch",
                    f"fq2_hermitian requires len(hermitian_fq2_generators) == (n-k)/2 = {k_h}, got {len(h_gens)}",
                )
            )
            return None, diagnostics

        q2 = q * q
        for idx, row in enumerate(h_gens):
            if not isinstance(row, list):
                diagnostics.append(
                    Diagnostic(
                        display_path,
                        json_pointer(["stabilizer", "hermitian_fq2_generators", idx]),
                        "invalid_generator_row",
                        "Hermitian generator row must be a list of integers",
                    )
                )
                continue
            if len(row) != n:
                diagnostics.append(
                    Diagnostic(
                        display_path,
                        json_pointer(["stabilizer", "hermitian_fq2_generators", idx]),
                        "stabilizer_length_mismatch",
                        f"Hermitian generator row {idx} length {len(row)} != n={n}",
                    )
                )
            if any(not _is_int(v) or v < 0 or v >= q2 for v in row):
                diagnostics.append(
                    Diagnostic(
                        display_path,
                        json_pointer(["stabilizer", "hermitian_fq2_generators", idx]),
                        "stabilizer_entry_out_of_range",
                        f"Hermitian generator row {idx} has value outside [0, q^2-1={q2 - 1}]",
                    )
                )
        if diagnostics:
            return None, diagnostics

        try:
            projector = HermitianProjector(field)
        except (ValueError, RuntimeError) as exc:
            diagnostics.append(
                Diagnostic(display_path, "/field_spec", "hermitian_field_error", str(exc))
            )
            return None, diagnostics

        ef = projector.ext_field
        # Check F_{q^2}-rank == K_H
        h_rank = rank_gf(h_gens, ef)
        if h_rank != k_h:
            diagnostics.append(
                Diagnostic(
                    display_path,
                    "/stabilizer/hermitian_fq2_generators",
                    "hermitian_rank_mismatch",
                    f"F_{{q^2}}-rank of hermitian_fq2_generators is {h_rank}, expected K_H = {k_h}",
                )
            )
        # Check exact Hermitian self-orthogonality sum_i h_i^(a) (h_i^(b))^q == 0 in F_{q^2}
        for a in range(k_h):
            ha = h_gens[a]
            for b in range(a, k_h):
                hb = h_gens[b]
                acc = 0
                for i in range(n):
                    acc = ef.add(acc, ef.mul(ha[i], ef.pow(hb[i], q)))
                if acc != 0:
                    diagnostics.append(
                        Diagnostic(
                            display_path,
                            "/stabilizer/hermitian_fq2_generators",
                            "hermitian_non_orthogonal",
                            f"Hermitian inner product of rows ({a}, {b}) is {acc} != 0 in F_{q2}",
                        )
                    )
                    break
            if diagnostics:
                break
        if diagnostics:
            return None, diagnostics

        rows_fq: list[tuple[list[int], list[int]]] = []
        gamma = projector.gamma
        for h_row in h_gens:
            rows_fq.append(projector.psi_vector(h_row))
            gamma_h = [ef.mul(gamma, u) for u in h_row]
            rows_fq.append(projector.psi_vector(gamma_h))
        g_tilde = _expand_fq_rows(rows_fq)

    # Final universal §5.1 checks on G̃ in F_p^{r x 2mn}:
    # 1. Symplectic isotropy: G̃ * Omega_Tr * G̃^T == 0 (mod p)
    for a in range(len(g_tilde)):
        for b in range(a + 1, len(g_tilde)):
            ip = symplectic_inner_product_fp(g_tilde[a], g_tilde[b], trace_gram, n, p)
            if ip != 0:
                diagnostics.append(
                    Diagnostic(
                        display_path,
                        "/stabilizer",
                        "symplectic_non_commuting",
                        f"Flattened stabilizer rows ({a}, {b}) do not commute: trace-symplectic inner product = {ip} mod {p}",
                    )
                )
                return None, diagnostics

    # 2. Full F_p rank == r = m(n - k)
    g_rref, pivot_cols = rref_fp(g_tilde, p, num_cols=2 * m * n)
    if len(g_rref) != r:
        diagnostics.append(
            Diagnostic(
                display_path,
                "/stabilizer",
                "stabilizer_rank_mismatch",
                f"F_{p}-rank of flattened stabilizer is {len(g_rref)}, expected r = m*(n-k) = {r}",
            )
        )
        return None, diagnostics

    return (
        ValidatedStabilizer(
            field=field,
            n=n,
            k=k,
            r=r,
            linearity=linearity,
            trace_gram=trace_gram,
            g_tilde=g_tilde,
            g_rref=g_rref,
            pivot_cols=pivot_cols,
        ),
        [],
    )


def in_rowspace_fp(
    vec: Sequence[int], rref_rows: Sequence[Sequence[int]], pivot_cols: Sequence[int], p: int
) -> bool:
    """Return True iff vec in F_p^N lies in the F_p rowspace of rref_rows."""
    rem = [v % p for v in vec]
    cols = len(rem)
    for row, pcol in zip(rref_rows, pivot_cols):
        coef = rem[pcol]
        if coef != 0:
            for c in range(cols):
                rem[c] = (rem[c] - coef * row[c]) % p
    return all(v == 0 for v in rem)


def validate_logical_witness(
    validated: ValidatedStabilizer,
    logical_witness: dict[str, Any],
    distance_mode: str,
    display_path: str = "<logical_witness>",
) -> list[Diagnostic]:
    """Validate that logical_witness commutes with S, has expected weight, and is nontrivial."""
    diagnostics: list[Diagnostic] = []
    if not isinstance(logical_witness, dict):
        return [Diagnostic(display_path, "/logical_witness", "invalid_witness", "logical_witness must be an object")]

    vec = logical_witness.get("vector")
    expected_w = logical_witness.get("expected_weight")
    if not isinstance(vec, dict):
        return [
            Diagnostic(display_path, "/logical_witness/vector", "invalid_witness", "logical_witness.vector must be an object")
        ]
    x_vec = vec.get("x")
    z_vec = vec.get("z")
    n = validated.n
    q = validated.field.q
    p = validated.field.p

    if not isinstance(x_vec, list) or not isinstance(z_vec, list) or len(x_vec) != n or len(z_vec) != n:
        return [
            Diagnostic(
                display_path,
                "/logical_witness/vector",
                "witness_length_mismatch",
                f"logical_witness x/z must be lists of length n={n}",
            )
        ]
    if any(not _is_int(v) or v < 0 or v >= q for v in x_vec + z_vec):
        return [
            Diagnostic(
                display_path,
                "/logical_witness/vector",
                "witness_entry_out_of_range",
                f"logical_witness entries must be integers in [0, q-1={q - 1}]",
            )
        ]

    actual_w = sum(1 for xi, zi in zip(x_vec, z_vec) if xi != 0 or zi != 0)
    if actual_w == 0:
        diagnostics.append(
            Diagnostic(
                display_path,
                "/logical_witness/vector",
                "witness_trivial_zero",
                "logical_witness must be a nonzero Pauli operator",
            )
        )
    if not _is_int(expected_w) or expected_w < 1:
        diagnostics.append(
            Diagnostic(
                display_path,
                "/logical_witness/expected_weight",
                "invalid_expected_weight",
                f"logical_witness.expected_weight must be a positive integer, got {expected_w!r}",
            )
        )
    elif actual_w != expected_w:
        diagnostics.append(
            Diagnostic(
                display_path,
                "/logical_witness/expected_weight",
                "witness_weight_mismatch",
                f"logical_witness actual weight {actual_w} != expected_weight {expected_w}",
            )
        )
    if diagnostics:
        return diagnostics

    flat_v = flatten_pauli_row(x_vec, z_vec, validated.field)
    for row_idx, g_row in enumerate(validated.g_rref):
        ip = symplectic_inner_product_fp(g_row, flat_v, validated.trace_gram, n, p)
        if ip != 0:
            diagnostics.append(
                Diagnostic(
                    display_path,
                    "/logical_witness/vector",
                    "witness_not_in_normalizer",
                    f"logical_witness anticommutes with stabilizer row {row_idx} (inner product {ip} mod {p})",
                )
            )
            return diagnostics

    if distance_mode == "degenerate":
        if validated.k == 0:
            diagnostics.append(
                Diagnostic(
                    display_path,
                    "/parameters/distance_mode",
                    "k_zero_requires_pure",
                    "k == 0 requires distance_mode == 'pure'",
                )
            )
        elif in_rowspace_fp(flat_v, validated.g_rref, validated.pivot_cols, p):
            diagnostics.append(
                Diagnostic(
                    display_path,
                    "/logical_witness/vector",
                    "witness_in_stabilizer",
                    "logical_witness lies inside the stabilizer group S (trivial logical in degenerate mode)",
                )
            )
    elif distance_mode != "pure":
        diagnostics.append(
            Diagnostic(
                display_path,
                "/parameters/distance_mode",
                "invalid_distance_mode",
                f"Unsupported distance_mode={distance_mode!r}",
            )
        )

    return diagnostics


def load_tableau_document(
    path: Path,
    *,
    q_override: int | None = None,
    n_override: int | None = None,
    k_override: int | None = None,
    linearity_override: str | None = None,
    distance_mode_override: str | None = None,
    d_target_override: int | None = None,
) -> tuple[dict[str, Any], dict[str, Any], dict[str, Any], dict[str, Any] | None]:
    """Load a *.cert.json or standalone generator JSON/YAML file into (field_spec, parameters, stabilizer, logical_witness)."""
    text = path.read_text(encoding="utf-8")
    if path.suffix.lower() == ".json":
        doc = json.loads(text, object_pairs_hook=_json_unique_object_pairs)
    else:
        doc = yaml.load(text, Loader=_UniqueKeySafeLoader)
    if not isinstance(doc, dict):
        raise ValueError(f"Tableau input {path} must be a JSON/YAML mapping")

    # Full certificate format vs standalone generator format
    if "stabilizer" in doc and isinstance(doc["stabilizer"], dict):
        stabilizer = dict(doc["stabilizer"])
    elif "generators" in doc:
        stabilizer = {
            "linearity": doc.get("linearity", linearity_override or "fp_additive"),
            "generators": doc["generators"],
        }
    elif "hermitian_fq2_generators" in doc:
        stabilizer = {
            "linearity": doc.get("linearity", linearity_override or "fq2_hermitian"),
            "hermitian_fq2_generators": doc["hermitian_fq2_generators"],
        }
    else:
        raise ValueError(
            f"Tableau input {path} must contain 'stabilizer', 'generators', or 'hermitian_fq2_generators'"
        )

    if linearity_override is not None:
        if "linearity" in stabilizer and stabilizer["linearity"] != linearity_override:
            raise ValueError(
                f"CLI --linearity={linearity_override!r} conflicts with file linearity={stabilizer['linearity']!r}"
            )
        stabilizer["linearity"] = linearity_override

    raw_params = doc.get("parameters")
    params: dict[str, Any] = dict(raw_params) if isinstance(raw_params, dict) else {}
    for key in ("q", "n", "k", "distance_mode", "d_target", "d_upper_witness"):
        if key not in params and key in doc:
            params[key] = doc[key]

    def _merge(key: str, override: Any) -> None:
        if override is None:
            return
        if key in params and params[key] != override:
            raise ValueError(f"CLI --{key.replace('_', '-')}={override!r} conflicts with file {key}={params[key]!r}")
        params[key] = override

    _merge("q", q_override)
    _merge("n", n_override)
    _merge("k", k_override)
    _merge("distance_mode", distance_mode_override)
    _merge("d_target", d_target_override)

    if "q" not in params:
        raise ValueError("Missing parameter q (supply in file or via --q)")
    q = params["q"]
    if not _is_int(q):
        raise ValueError(f"q must be an integer, got {q!r}")

    field_spec = doc.get("field_spec")
    if field_spec is None:
        field_spec = default_field_spec(q)
    elif not isinstance(field_spec, dict):
        raise ValueError("field_spec must be an object")

    p_val, m_val = factor_prime_power(q)
    linearity = stabilizer.get("linearity")

    # Infer n if omitted
    if "n" not in params:
        if "generators" in stabilizer and stabilizer["generators"]:
            first = stabilizer["generators"][0]
            if isinstance(first, dict) and isinstance(first.get("x"), list):
                params["n"] = len(first["x"])
        elif "hermitian_fq2_generators" in stabilizer and stabilizer["hermitian_fq2_generators"]:
            first_h = stabilizer["hermitian_fq2_generators"][0]
            if isinstance(first_h, list):
                params["n"] = len(first_h)
    if "n" not in params:
        raise ValueError("Missing parameter n (supply in file or via --n)")

    # Infer k if omitted
    if "k" not in params:
        n_val = params["n"]
        if linearity == "graph_state_fq":
            params["k"] = 0
        elif linearity == "fp_additive" and isinstance(stabilizer.get("generators"), list):
            num_g = len(stabilizer["generators"])
            if num_g % m_val != 0:
                raise ValueError(f"fp_additive generator count {num_g} is not divisible by m={m_val}")
            params["k"] = n_val - (num_g // m_val)
        elif linearity in {"fq_linear", "css_fq_linear"} and isinstance(stabilizer.get("generators"), list):
            params["k"] = n_val - len(stabilizer["generators"])
        elif linearity == "fq2_hermitian" and isinstance(stabilizer.get("hermitian_fq2_generators"), list):
            params["k"] = n_val - 2 * len(stabilizer["hermitian_fq2_generators"])
    if "k" not in params:
        raise ValueError("Missing parameter k (supply in file or via --k)")

    if "distance_mode" not in params:
        params["distance_mode"] = "pure" if params["k"] == 0 else "degenerate"

    logical_witness = doc.get("logical_witness") if isinstance(doc.get("logical_witness"), dict) else None
    return field_spec, params, stabilizer, logical_witness
