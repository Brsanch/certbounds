"""Exact support-rank checks for graph states and additive stabilizers."""

from __future__ import annotations

import atexit
from functools import lru_cache
from itertools import combinations
from math import comb
import os
from pathlib import Path
import subprocess
import tempfile
from typing import Any, Iterator

from certbounds.diagnostics import Diagnostic
from certbounds.stabilizer import (
    FiniteField,
    HermitianProjector,
    rank_gf,
    rref_fp,
    validate_stabilizer_tableau,
)

KIND = "stabilizer_cut_rank"
_SUPPORTED_CUT_RANK_Q = frozenset({2, 3, 4, 5, 7, 8, 9})
_FIELD_SUPPORT_LIMIT = 2_500_000


def cyclic_supports(n: int, weight: int) -> Iterator[tuple[tuple[int, ...], int]]:
    """Fixed-weight binary necklaces, paired with their least rotation periods.

    Prefixes of necklaces extend by copying the symbol one period back, or
    increasing that symbol and starting a new period. Only periods dividing n
    give complete necklaces. The weight test prunes impossible prefixes.
    """
    bits = [0] * (n + 1)
    sites: list[int] = []

    def extend(i: int, period: int) -> Iterator[tuple[tuple[int, ...], int]]:
        if not 0 <= weight - len(sites) <= n - i + 1:
            return
        if i > n:
            if n % period == 0:
                yield tuple(sites), period
            return
        repeat = bits[i - period]
        if repeat == 0:
            bits[i] = 0
            yield from extend(i + 1, period)
        bits[i] = 1
        sites.append(i - 1)
        yield from extend(i + 1, period if repeat else i)
        sites.pop()

    yield from extend(1, 1)


def _binary_independent(vectors) -> bool:
    pivots: dict[int, int] = {}
    for v in vectors:
        while v:
            p = v.bit_length()
            if p not in pivots:
                pivots[p] = v
                break
            v ^= pivots[p]
        else:
            return False
    return True


def _graph_failure(graph: list[list[int]], field: FiniteField, t: int) -> str | None:
    """Check every cut Gamma[T, T-complement] up to verified cyclic shifts."""
    n = len(graph)
    circulant = all(row == graph[0][-i:] + graph[0][:-i] for i, row in enumerate(graph))
    if not circulant and comb(n, t) > 100_000:
        return "the noncirculant graph exceeds the exhaustive support limit"
    q = field.q
    packed = [sum(v << j for j, v in enumerate(row)) for row in graph] if q == 2 else []
    # At most q^3 <= 729 entries. Factor out field arithmetic from the elimination loop.
    sub = [[[field.sub(x, field.mul(c, y)) for y in range(q)] for x in range(q)]
           for c in range(q)]
    div = [[field.mul(x, field.inv(y)) if y else 0 for y in range(q)] for x in range(q)]

    def full_rank(sites: tuple[int, ...]) -> bool:
        if packed:
            mask = ~sum(1 << i for i in sites)
            return _binary_independent(packed[i] & mask for i in sites)
        outside = [j for j in range(n) if j not in sites]
        pivots: dict[int, list[int]] = {}
        for i in sites:
            row = [graph[i][j] for j in outside]
            for j, v in enumerate(row):
                if not v:
                    continue
                if j not in pivots:
                    pivots[j] = row
                    break
                pivot = pivots[j]
                table = sub[div[v][pivot[j]]]
                for col in range(j, len(row)):
                    row[col] = table[row[col]][pivot[col]]
            else:
                return False
        return True

    covered = 0
    supports = (cyclic_supports(n, t) if circulant else
                ((sites, 1) for sites in combinations(range(n), t)))
    for sites, period in supports:
        if not full_rank(sites):
            return f"graph cut {sites} has rank below {t}"
        covered += period
    if covered != comb(n, t):
        return f"incomplete support coverage ({covered} of {comb(n, t)})"
    return None


def _binary_failure(rows: list[list[int]], n: int, width: int, t: int) -> tuple[int, ...] | None:
    """Enumerate increasing supports, reusing the echelon basis of each prefix."""
    cols = [sum(x << i for i, x in enumerate(col)) for col in zip(*rows, strict=True)]
    blocks = [cols[i*width:(i+1)*width] for i in range(n)]
    sites = []

    def search(start, remaining, basis):
        for site in range(start, n - remaining + 1):
            child = basis.copy()
            for v in blocks[site]:
                while v:
                    j = v.bit_length() - 1
                    if not child[j]:
                        child[j] = v
                        break
                    v ^= child[j]
                else:
                    # Every completion of a dependent prefix is dependent.
                    return (*sites, *range(site, site + remaining))
            if remaining > 1:
                sites.append(site)
                failure = search(site + 1, remaining - 1, child)
                if failure is not None:
                    return failure
                sites.pop()
        return None

    return search(0, t, [0] * len(rows))


@lru_cache(maxsize=16)
def _binary_cyclic_failure(n: int, t: int, rows: tuple[tuple[int, ...], ...]) -> str | None:
    """A rotation of paired columns must preserve the validated row space."""
    shifted = [r[2:] + r[:2] for r in rows]
    if len(rref_fp([*rows, *shifted], 2)[1]) != len(rows):
        return "binary row space is not cyclic"
    cols = [sum(x << i for i, x in enumerate(col)) for col in zip(*rows, strict=True)]
    count = 0
    for sites, period in cyclic_supports(n, t):
        if not _binary_independent(cols[j] for i in sites for j in (2*i, 2*i+1)):
            return f"dependent cyclic binary support {sites}"
        count += period
    if count != comb(n, t):
        return "incomplete cyclic binary support replay"
    return None


def _binary_logical_failure(rows: list[list[int]], n: int, t: int) -> str | None:
    """Test equality of the shortened stabilizer and normalizer on each support."""
    def rank(columns):
        basis = {}
        for v in columns:
            while v:
                i = v.bit_length()
                if i not in basis:
                    basis[i] = v
                    break
                v ^= basis[i]
        return len(basis)

    cols = [sum(x << i for i, x in enumerate(col)) for col in zip(*rows, strict=True)]
    for sites in combinations(range(n), t):
        nullity = 2*t - rank(cols[j] for i in sites for j in (2*i, 2*i+1))
        if not nullity:
            continue
        restricted = len(rows) - rank(v for j, v in enumerate(cols) if j//2 not in sites)
        if nullity != restricted:
            return f"nontrivial logical operator on {sites}"
    return None


def _syndrome_failure(rows: list[list[int]], field: FiniteField, n: int, t: int) -> str | None:
    """Test the expanded prime-field tableau. Local trace/symplectic blocks are invertible."""
    width = 2 * field.m
    if field.p == 2:
        failure = _binary_failure(rows, n, width, t)
        if failure is None:
            return None
        return f"syndrome on {failure} has rank below {width * t} over GF(2)"
    columns = list(zip(*rows, strict=True))
    for sites in combinations(range(n), t):
        indices = [width * i + j for i in sites for j in range(width)]
        _, pivots = rref_fp([columns[j] for j in indices], field.p)
        if len(pivots) != width * t:
            return f"syndrome on {sites} has rank below {width * t} over GF({field.p})"
    return None


def _ququart_interpolation(rows: list[list[int]], n: int, t: int) -> bool:
    """Recognize an explicit GF(32) interpolation proof for all t-site cuts.

    Call only on a validated binary expansion, in blocks of four columns.
    At site s, the first 5t rows must describe f -> L_s(f(x_s)), in
    increasing monomial order, with the powers 1,u,...,u^4 for each
    coefficient. Infer L_s and x_s from the matrix itself.
    """
    if not 2 <= t <= 11 or len(rows) < 5*t:
        return False

    def multiply(a, b):
        # GF(32), u^5 + u^2 + 1.
        v = 0
        while b:
            if b & 1:
                v ^= a
            a = (a << 1) ^ (37 if a & 16 else 0)
            b >>= 1
        return v

    used = set()
    for s in range(n):
        block = [sum(row[4*s+i] << i for i in range(4)) for row in rows[:5*t]]
        values = [0]
        for mask in block[:5]:
            values += [v ^ mask for v in values]
        if len(set(values)) != 16:
            return False
        # The first power uniquely identifies x_s. If two choices were
        # possible L_s would vanish on the multiples of a nonzero difference.
        point = next((x for x in range(32)
                      if all(block[5+i] == values[multiply(x, 1 << i)] for i in range(5))), None)
        if point is None or point in used:
            return False
        used.add(point)
        factor = 1
        for j in range(t):
            for i in range(5):
                if values[multiply(factor, 1 << i)] != block[5*j+i]:
                    return False
            factor = multiply(factor, point)
    return True


def _compiled_support_failure(name: str, n: int, t: int, rows: tuple[str, ...],
                              header: str) -> str | None:
    with tempfile.TemporaryDirectory() as tmp:
        binary = Path(tmp) / "supports"
        source = Path(__file__).with_name(f"{name}_supports.cpp")
        data = header + "\n" + "\n".join(rows) + "\n"
        try:
            subprocess.run(["c++", "-std=c++17", "-O3", str(source), "-o", str(binary)], check=True)
            result = subprocess.run([str(binary)], input=data, text=True, stdout=subprocess.PIPE)
        except (OSError, subprocess.CalledProcessError) as exc:
            return f"{name} support checker unavailable: {exc}"
    if result.returncode == 1:
        return f"dependent {name} columns on at most {t} sites"
    if result.returncode or result.stdout.strip() != str(comb(n, t)):
        return f"incomplete {name} support replay"
    return None


@lru_cache(maxsize=64)
def _ternary_support_failure(n: int, t: int, rows: tuple[str, ...]) -> str | None:
    """Replay a validated prime-field matrix, with consecutive X,Z pairs."""
    return _compiled_support_failure("ternary", n, t, rows, f"{n} {len(rows)} {t}")


@lru_cache(maxsize=64)
def _binary_support_failure(n: int, t: int, width: int, rows: tuple[str, ...]) -> str | None:
    """Replay all supports on a validated binary expansion, two or four columns per site."""
    return _compiled_support_failure("binary", n, t, rows, f"{n} {len(rows)} {t} {width}")


def _is_extended_vandermonde(rows: list[list[int]], field: FiniteField) -> bool:
    """Return True iff an r x n matrix over `field` is an extended GRS/Vandermonde matrix.

    Every column must be either affine v_j * (1, x_j, ..., x_j^(r-1))^T with v_j != 0 and
    pairwise distinct x_j in F, or at most one projective-infinity column (0, ..., 0, v_inf)^T
    with v_inf != 0. Any r columns of such a matrix are F-linearly independent.
    """
    r = len(rows)
    if r == 0:
        return False
    n = len(rows[0])
    if n < r:
        return False
    if r == 1:
        return all(rows[0][j] != 0 for j in range(n))
    seen_x: set[int] = set()
    inf_cols = 0
    for j in range(n):
        v = rows[0][j]
        if v == 0:
            if any(rows[a][j] != 0 for a in range(1, r - 1)) or rows[r - 1][j] == 0:
                return False
            inf_cols += 1
            if inf_cols > 1:
                return False
            continue
        x = field.mul(rows[1][j], field.inv(v))
        if x in seen_x:
            return False
        seen_x.add(x)
        cur = v
        for a in range(r):
            if rows[a][j] != cur:
                return False
            cur = field.mul(cur, x)
    return True


def _constacyclic_shift_exists(rows: list[list[int]], field: FiniteField) -> bool:
    """Return True iff full-rank rows admit a nonzero lam preserving rowspace_F(rows) under lam-shift."""
    r = len(rows)
    if r == 0 or rank_gf(rows, field) != r:
        return False
    neg_one = field.sub(0, 1)
    candidates = [1]
    if neg_one != 1:
        candidates.append(neg_one)
    candidates.extend(lam for lam in range(1, field.q) if lam not in (1, neg_one))
    for lam in candidates:
        shifted_0 = [field.mul(lam, rows[0][-1]), *rows[0][:-1]]
        if rank_gf([*rows, shifted_0], field) != r:
            continue
        shifted = [[field.mul(lam, row[-1]), *row[:-1]] for row in rows]
        if rank_gf([*rows, *shifted], field) == r:
            return True
    return False


def _cyclic_site_shift_exists(rows: list[list[int]], p: int, width: int) -> bool:
    """Return True iff full-rank rows have an F_p row space invariant under one-site rotation."""
    if not rows or len(rref_fp(rows, p)[1]) != len(rows):
        return False
    shifted = [row[width:] + row[:width] for row in rows]
    return len(rref_fp([*rows, *shifted], p)[1]) == len(rows)


_COMPILED_TMPDIRS: list[tempfile.TemporaryDirectory[str]] = []


@lru_cache(maxsize=1)
def _compiled_field_supports_binary() -> Path:
    tmpdir = tempfile.TemporaryDirectory(prefix="certbounds-field-supports-")
    binary = Path(tmpdir.name) / "field_supports"
    source = Path(__file__).with_name("field_supports.cpp")
    try:
        subprocess.run(["c++", "-std=c++17", "-O3", str(source), "-o", str(binary)], check=True)
    except Exception:
        tmpdir.cleanup()
        raise
    owner_pid = os.getpid()
    _COMPILED_TMPDIRS.append(tmpdir)

    def _cleanup_if_owner(td: tempfile.TemporaryDirectory[str] = tmpdir, pid: int = owner_pid) -> None:
        if os.getpid() == pid:
            td.cleanup()

    atexit.register(_cleanup_if_owner)
    return binary


@lru_cache(maxsize=128)
def _field_support_failure(
    p: int,
    m: int,
    modulus_poly: tuple[int, ...],
    n: int,
    t: int,
    width: int,
    rows: tuple[tuple[int, ...], ...],
    cyclic: bool,
) -> str | None:
    """Exact finite-field support-rank replay using compiled field_supports.cpp."""
    lines = [
        f"{p} {m} " + " ".join(map(str, modulus_poly)),
        f"{n} {len(rows)} {t} {width} {1 if cyclic else 0}",
        *(" ".join(map(str, row)) for row in rows),
    ]
    data = "\n".join(lines) + "\n"
    try:
        binary = _compiled_field_supports_binary()
        result = subprocess.run([str(binary)], input=data, text=True, stdout=subprocess.PIPE)
    except (OSError, subprocess.CalledProcessError) as exc:
        return f"field support checker unavailable: {exc}"
    if result.returncode == 1:
        return f"dependent GF({p**m}) columns on at most {t} sites"
    if result.returncode or result.stdout.strip() != str(comb(n, t)):
        return f"incomplete GF({p**m}) support replay"
    return None


def verify_cut_rank(cert: dict[str, Any], display_path: str) -> list[Diagnostic]:
    """Validate the actual tableau before applying either rank criterion."""
    def fail(message: str) -> list[Diagnostic]:
        return [Diagnostic(display_path, "/stabilizer", "invalid_cut_rank", message)]

    params = cert.get("parameters")
    stab = cert.get("stabilizer")
    if not isinstance(params, dict) or not isinstance(stab, dict):
        return fail("missing parameters or stabilizer")
    q, n, k, d = (params.get(key) for key in ("q", "n", "k", "d_target"))
    mode = params.get("distance_mode")
    if (cert.get("certificate_kind") != KIND or mode not in ("pure", "degenerate")
            or any(type(x) is not int for x in (q, n, k, d))
            or q not in _SUPPORTED_CUT_RANK_Q or not 2 <= n <= 30 or not 0 <= k < n
            or not 2 <= d <= 16 or 2 * (d - 1) > n - k):
        return fail("invalid cut-rank parameters")
    linearity = stab.get("linearity")
    if mode == "degenerate" and (
        q != 2 or k == 0 or linearity != "fq_linear" or comb(n, d - 1) > 1_000_000
    ):
        return fail("unsupported degenerate cut-rank parameters")
    graph = linearity == "graph_state_fq"
    if graph:
        if k or (q != 2 and comb(n, d - 1) > 1_000_000):
            return fail("unsupported graph parameters")
    elif linearity not in ("fq_linear", "css_fq_linear", "fp_additive", "fq2_hermitian"):
        return fail("expected a supported graph or additive stabilizer")
    validated, errors = validate_stabilizer_tableau(
        cert.get("field_spec", {}), params, stab, display_path=display_path
    )
    if errors or validated is None:
        return errors or fail("tableau validation failed")

    t = d - 1
    if graph:
        error = _graph_failure([r["z"] for r in stab["generators"]], validated.field, t)
    elif mode == "degenerate":
        error = _binary_logical_failure(validated.g_tilde, n, t)
    elif linearity == "fq2_hermitian":
        h_gens = stab["hermitian_fq2_generators"]
        ef = HermitianProjector(validated.field).ext_field
        if t <= len(h_gens) and _is_extended_vandermonde(h_gens, ef):
            return []
        cyclic = _constacyclic_shift_exists(h_gens, ef)
        est = comb(n, t) // n if cyclic else comb(n, t)
        if est > _FIELD_SUPPORT_LIMIT:
            return fail("hermitian stabilizer exceeds the support verification limit")
        error = _field_support_failure(
            ef.p, ef.m, ef.modulus_poly, n, t, 1, tuple(tuple(r) for r in h_gens), cyclic
        )
    elif linearity == "css_fq_linear":
        gens = stab["generators"]
        hx = [g["x"] for g in gens if any(g["x"])]
        hz = [g["z"] for g in gens if any(g["z"])]
        if len(hx) + len(hz) != len(gens) or len(hx) < t or len(hz) < t:
            return fail("CSS stabilizer rank is below pure distance requirement")
        error = None
        for mat in (hx, hz):
            if _is_extended_vandermonde(mat, validated.field):
                continue
            cyclic = _constacyclic_shift_exists(mat, validated.field)
            est = comb(n, t) // n if cyclic else comb(n, t)
            if est > _FIELD_SUPPORT_LIMIT:
                return fail("CSS stabilizer exceeds the support verification limit")
            error = _field_support_failure(
                validated.field.p, validated.field.m, validated.field.modulus_poly,
                n, t, 1, tuple(tuple(r) for r in mat), cyclic,
            )
            if error:
                break
    elif (q == 4 and linearity == "fp_additive"
          and _ququart_interpolation(validated.g_tilde, n, t)):
        return []
    elif (q in (2, 4) and linearity == "fq_linear"
          and comb(n, t) > 1_000_000):
        rows = tuple("".join(map(str, row)) for row in validated.g_tilde)
        error = _binary_support_failure(n, t, width=2 * validated.field.m, rows=rows)
    elif q == 2 and comb(n, t) > 1_000_000:
        error = _binary_cyclic_failure(n, t, tuple(map(tuple, validated.g_tilde)))
    elif q == 3 and comb(n, t) > 10_000:
        rows = tuple("".join(map(str, row)) for row in validated.g_tilde)
        error = _ternary_support_failure(n, t, rows)
    elif q >= 5:
        width = 2 * validated.field.m
        cyclic = _cyclic_site_shift_exists(validated.g_tilde, validated.field.p, width)
        est = comb(n, t) // n if cyclic else comb(n, t)
        if est > _FIELD_SUPPORT_LIMIT:
            return fail("additive stabilizer exceeds the exhaustive support limit")
        error = _field_support_failure(
            validated.field.p, 1, (0, 1), n, t, width,
            tuple(tuple(r) for r in validated.g_tilde), cyclic,
        )
    elif comb(n, t) > 1_000_000 and not (q == 4 and d == 8):
        return fail("additive stabilizer exceeds the exhaustive support limit")
    else:
        error = _syndrome_failure(validated.g_tilde, validated.field, n, t)
    return fail(error) if error else []
