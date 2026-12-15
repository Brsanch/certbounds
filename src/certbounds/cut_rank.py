"""Exact support-rank checks for graph states and additive stabilizers."""

from __future__ import annotations

from functools import lru_cache
from itertools import combinations
from math import comb
from pathlib import Path
import subprocess
import tempfile
from typing import Any, Iterator

from certbounds.diagnostics import Diagnostic
from certbounds.stabilizer import FiniteField, rref_fp, validate_stabilizer_tableau

KIND = "stabilizer_cut_rank"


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
    # At most 4^3 entries. Factor out field arithmetic from the elimination loop.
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
            or q not in (2, 3, 4) or not 2 <= n <= 30 or not 0 <= k < n
            or not 2 <= d <= 12 or 2 * (d - 1) > n - k):
        return fail("invalid cut-rank parameters")
    if mode == "degenerate" and (
        q != 2 or k == 0 or stab.get("linearity") != "fq_linear" or comb(n, d-1) > 1_000_000
    ):
        return fail("unsupported degenerate cut-rank parameters")
    graph = stab.get("linearity") == "graph_state_fq"
    if graph:
        if k or (q != 2 and comb(n, d - 1) > 1_000_000):
            return fail("unsupported graph parameters")
    elif stab.get("linearity") not in ("fq_linear", "fp_additive", "fq2_hermitian"):
        return fail("expected a supported graph or additive stabilizer")
    validated, errors = validate_stabilizer_tableau(
        cert.get("field_spec", {}), params, stab, display_path=display_path
    )
    if errors or validated is None:
        return errors or fail("tableau validation failed")
    if graph:
        error = _graph_failure([r["z"] for r in stab["generators"]], validated.field, d - 1)
    elif mode == "degenerate":
        error = _binary_logical_failure(validated.g_tilde, n, d - 1)
    elif (q == 4 and stab["linearity"] == "fp_additive"
          and _ququart_interpolation(validated.g_tilde, n, d - 1)):
        return []
    elif (q in (2, 4) and stab["linearity"] == "fq_linear"
          and comb(n, d - 1) > 1_000_000):
        rows = tuple("".join(map(str, row)) for row in validated.g_tilde)
        error = _binary_support_failure(n, d - 1, width=2 * validated.field.m, rows=rows)
    elif q == 2 and comb(n, d - 1) > 1_000_000:
        error = _binary_cyclic_failure(n, d - 1, tuple(map(tuple, validated.g_tilde)))
    elif q == 3 and comb(n, d - 1) > 10_000:
        rows = tuple("".join(map(str, row)) for row in validated.g_tilde)
        error = _ternary_support_failure(n, d - 1, rows)
    elif comb(n, d - 1) > 1_000_000 and not (q == 4 and d == 8):
        return fail("additive stabilizer exceeds the exhaustive support limit")
    else:
        error = _syndrome_failure(validated.g_tilde, validated.field, n, d - 1)
    return fail(error) if error else []
