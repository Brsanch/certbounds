"""Self-contained logical-reference state proofs."""

from __future__ import annotations

from functools import lru_cache
from itertools import combinations
from math import comb
from pathlib import Path
import subprocess
import tempfile

from .paired_places import LENGTHS, check_paired
from .curve import ec_mul
from .reference_curve import check_curve
def _fail(kind, checks, stage, message):
    raise ValueError(f"{kind} {stage}: {message}")

KIND = "logical_reference"
# Proof domains, not a table of accepted matrices. Each proof computes its distance.
_HEADERS = {
    **{(17, n): (17, 1) for n in (36, 38, 40)},
    **{(23, n): (23, 1) for n in (48, 50, 51, 52, 54, 56, 58, 60)},
    (32, 46): (2, 5),
}


def _matrix(a, rows, cols, order):
    return (isinstance(a, list) and len(a) == rows and all(
        isinstance(row, list) and len(row) == cols
        and all(type(x) is int and 0 <= x < order for x in row) for row in a
    ))


@lru_cache(maxsize=1)
def _compiled():
    directory = tempfile.TemporaryDirectory(prefix="atlas-logical-reference-")
    exe = Path(directory.name) / "supports"
    subprocess.run(["c++", "-std=c++17", "-O3", "-Wall", "-Wextra", "-Werror", str(Path(__file__).with_suffix(".cpp")),
                    "-o", str(exe)], check=True, capture_output=True, timeout=60)
    return directory, exe


def _check_old_supports(g, n):
    # The longer states also require the images of old kernel vectors under L.
    rows = g[:14] if n == 36 else g
    payload = str(n) + "\n" + "\n".join(" ".join(map(str, row[:32])) for row in rows)
    directory, exe = _compiled()
    proc = subprocess.run([str(exe)], input=payload, text=True, timeout=480 if n == 40 else 240, capture_output=True)
    counts = [comb(32, 14), 0, 0] if n == 36 else [comb(32, w) for w in (13, 14, 15)]
    if n == 40:
        counts = [comb(32, s) for s in range(8, 17)]
    if proc.returncode or proc.stdout != "OK " + " ".join(map(str, counts)) + "\n":
        raise ValueError(proc.stderr.strip() or "Incomplete support enumeration")
    return counts


def _elliptic_parent(g, field):
    """Recover the nonzero scalings and all points from the actual check columns."""
    seen = set()
    for column in zip(*(row[:44] for row in g[:21])):
        scale = column[0]
        if scale == 0:
            return False
        values = [field.mul(v, field.inv(scale)) for v in column]
        x, y = values[1], values[11]
        if (x, y) in seen or field.add(field.pow(y, 2), field.mul(x, y)) != field.add(field.pow(x, 3), 1):
            return False
        seen.add((x, y))
        if values != ([field.pow(x, i) for i in range(11)]
                      + [field.mul(y, field.pow(x, i)) for i in range(10)]):
            return False
        # The common image has order two. No 21 selected points can sum to O.
        if ec_mul(44, (x, y), (1, 0, 0, 0, 1), field) != (0, 1):
            return False
    return len(seen) == 44


def _hermitian(g, n, q, field, checks):
    old = 44 if q == 32 else 32
    t = old - n // 2
    if not _matrix(g, n // 2, n, q*q):
        raise ValueError("Invalid Hermitian check matrix")
    if any(row[old:] != [int(i == t+j) for j in range(n-old)] for i, row in enumerate(g)):
        raise ValueError("Expected [H 0; L I] reference block")
    if field.rank([r[:old] for r in g]) != n // 2 or not field.verify_hermitian_orth(g):
        raise ValueError("Noninjective old projection or nonzero Hermitian Gram matrix")
    checks.extend(["reference_block", "matrix_rank", "hermitian_orthogonality"])
    # The length-40 test covers the child directly. Its rank-twelve H
    # need not be MDS, so infer no logical distance from the row count.
    if n == 40:
        if tuple(field.mod_poly) != (3, 1, 1):
            raise ValueError("GF(289) modulus differs from the support checker")
        counts = _check_old_supports(g, n)
        checks.append("kernel_supports")
        return 17, {"parent_n": old, "support_counts": counts}
    proof = {"parent_n": old, "parent_d": t+1, "parent_check_minimum": old-t+1}
    if q == 32:
        if not _elliptic_parent(g, field):
            raise ValueError("Invalid elliptic evaluation or point-sum separation")
        checks.append("elliptic_separation")
    else:
        if tuple(field.mod_poly) != (3, 1, 1):
            raise ValueError("GF(289) modulus differs from the support checker")
        proof["support_counts"] = _check_old_supports(g, n)
        checks.append("old_supports")
    # A nontrivial label adds at least one site. At length 38 the residual
    # tests require at least three added sites at weight 14, two at 15.
    return min(old-t+1, t+1 + (3 if n == 38 else 1)), proof


# In the GF(23) proof a+23*b encodes a+i*b with i^2=-1. This is local to
# the paired prime-field representation, not the GF(529) encoding.
def _pair_condition(a, b):
    # Test the projective line {a + (x+i*y)b} union {b}. Only the leading
    # three coefficients of AD-BC matter and scaling multiplies it by a norm.
    def nonzero(u):
        return any(sum(u[i][0]*u[3+l-i][1] - u[i][1]*u[3+l-i][0]
                       for i in range(l+1)) % 23 for l in range(3))

    if not nonzero([divmod(z, 23)[::-1] for z in b]):
        return False
    for x in range(23):
        for y in range(23):
            u = [(v % 23 + x*(w % 23) - y*(w // 23),
                  v // 23 + y*(w % 23) + x*(w // 23)) for v, w in zip(a, b)]
            if not nonzero(u):
                return False
    return True


def _curve_rows(basis, n):
    """Expand the fixed genus-three functions, then restrict the last label if n=51."""
    points = []
    for x in range(23):
        value = (1 + 14*x**2 + 15*x**3 + 6*x**4 + 8*x**5 + 14*x**6 + x**8) % 23
        roots = [y for y in range(1, 23) if y*y % 23 == value]
        if len(roots) != 2:
            raise ValueError("Expected two split points per fiber")
        points.extend((x, y) for y in roots)
    weights = [-pow(y, -1, 23) for _, y in points] + [1]*(n-46)
    functions = [[(x**j * y**b, 0) for x, y in points] + [(0, 0)]*(n-46)
                 for b, count in ((0, 12), (1, 8)) for j in range(count)]
    for i, row in enumerate(basis):
        f = []
        for x, y in points:
            monomials = (x**14, x**13, x**12, y*x**10, y*x**9, y*x**8)
            f.append((sum((c % 23)*v for c, v in zip(row, monomials)),
                      sum((c // 23)*v for c, v in zip(row, monomials))))
        functions.append(f + [(int(i == j), 0) for j in range(n-46)])
    for i, f in enumerate(functions):
        yield [z for (a, b), w in zip(f, weights) for z in (a % 23, w*b % 23)]
        if n == 52 or i != 25:
            yield [z for (a, b), w in zip(f, weights) for z in (-b % 23, w*a % 23)]


def _hyperelliptic(g, basis, n, rank_fp, checks):
    if not _matrix(g, n, 2*n, 23) or not _matrix(basis, 6, 6, 529):
        raise ValueError("Invalid paired matrix or leading basis")
    if g != list(_curve_rows(basis, n)):
        raise ValueError("Matrix does not encode the claimed polynomial lift")
    if rank_fp([r[:92] for r in g], 23) != n:
        raise ValueError("Old projection is not injective")
    for a, b in combinations(g, 2):
        if sum(a[j]*b[j+1] - a[j+1]*b[j] for j in range(0, 2*n, 2)) % 23:
            raise ValueError("Nonzero symplectic product")
    checks.extend(["curve_expansion", "matrix_rank", "symplectic_commutation"])
    for triple in combinations(basis, 3):
        rows = [[(x // scale) % 23 for x in row] for row in triple for scale in (1, 23)]
        if rank_fp(rows, 23) != 6:
            raise ValueError("Dependent leading triple")
    checks.append("leading_triples")
    if not all(_pair_condition(a, b) for a, b in combinations(basis, 2)):
        raise ValueError("Vanishing leading determinant on a projective pair")
    checks.append("leading_pairs")
    # At reference weights 0, 1-2, 3, >=4 the old minima are at least
    # 24, 22, 20, 18. The real last-label restriction loses at most one.
    return 22 - (52-n), {"parent_n": 46, "parent_d": 18, "parent_check_minimum": 24,
                          "triples_checked": 20, "projective_pairs_checked": 7950}


def verify_reference(w, *, get_field, rank_fp):
    checks = []
    fields = ("p", "m", "q", "n", "k", "d")
    if not isinstance(w, dict) or w.get("kind") != KIND or any(type(w.get(i)) is not int for i in fields):
        return _fail(KIND, checks, "header", "Expected integer reference-state parameters")
    p, m, q, n, k, d = (w[i] for i in fields)
    paired = w.get("proof") == "paired_places"
    if paired:
        valid = n in LENGTHS.get(q, ()) and (p, m) == (q, 1)
        extras = {"proof", "basis", "sites", "weights"}
    else:
        valid = _HEADERS.get((q, n)) == (p, m)
        extras = {"basis"} if q == 23 else set()
    if (not valid or k != 0 or w.get("pure") is not True
            or set(w) != {*fields, "kind", "pure", "matrix"} | extras):
        return _fail(KIND, checks, "header", "Unsupported field, length, purity or witness schema")
    checks.append("header")
    try:
        if paired:
            width = n-2*q-2
            if not _matrix(w["matrix"], n, 2*n, q) or not _matrix(w["basis"], width, width, q*q):
                raise ValueError("Invalid paired-place matrix or basis")
            distance, proof = check_paired(w, rank_fp, checks)
        elif q == 23:
            g, basis = w["matrix"], w["basis"]
            # Both length-52 proofs remain replayable. Distinguish their
            # six affine and four projective references by matrix shape.
            if n == 51 or (n == 52 and _matrix(basis, 6, 6, 529)):
                distance, proof = _hyperelliptic(g, basis, n, rank_fp, checks)
            else:
                width = n - (46 if n <= 50 else 48)
                if not _matrix(g, n, 2*n, 23) or not _matrix(basis, width, width, 529):
                    raise ValueError("Invalid curve matrix or quotient basis")
                distance, proof = check_curve(g, basis, n, rank_fp, checks)
        else:
            distance, proof = _hermitian(w["matrix"], n, q, get_field(p, 2*m), checks)
    except (ValueError, OSError, subprocess.SubprocessError) as exc:
        return _fail(KIND, checks, "reference_proof", str(exc))
    if distance != d:
        return _fail(KIND, checks, "distance", f"The proof gives lower bound {distance}, requested {d}")
    return {"ok": True, "kind": KIND, "category": "witness", "checks_passed": checks,
            "failure": None, "derived": dict(proof, q=q, n=n, k=0, d=d, value=d, direction="lower",
                                             family="fq_linear_stabilizer", mode="pure",
                                             is_pure=True, fq_linear=True)}
