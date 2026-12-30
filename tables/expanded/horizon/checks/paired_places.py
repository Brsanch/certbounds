"""Conjugate point pairs on split genus-three curves."""

from __future__ import annotations

from functools import lru_cache
from itertools import combinations
from pathlib import Path
import subprocess
import tempfile

from .higher_norm import DEGREES, check_higher

LENGTHS = {
    11: (34, 36, 38, 40, 42),
    13: (34, 36, 38, 40, 42, 44, 46, 48, 50),
    17: (40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60),
    19: (44, 46, 48, 50, 52, 54, 56, 58, 60),
    23: (52, 54, 56, 58, 60),
    29: (60,),
}
# Coefficients in increasing degree, and the nonsquare nu defining i^2 = nu.
_CURVES = {
    11: ((5, 0, 1, 0, 1, 0, 1, 0, 1), 2),
    13: ((9, 0, 0, 0, 4, 0, 0, 0, 1), 2),
    29: ((21, 0, 1, 0, 1, 0, 0, 0, 1), 2),
    17: ((4, 0, 0, 0, 3, 0, 0, 0, 1), 3),
    19: ((16, 0, 2, 0, 1, 0, 10, 0, 1), 2),
    23: ((1, 0, 14, 15, 6, 8, 14, 0, 1), 22),
}


def parent_length(q):
    return 52 if q == 29 else 2*q+2


def _points(q, poly, nu, sites, h):
    if pow(nu, (q-1)//2, q) != q-1 or poly[-2:] != (0, 1):
        raise ValueError("Invalid quadratic extension or octic")
    a, b = list(poly), [i*x % q for i, x in enumerate(poly)][1:]
    while b:
        while len(a) >= len(b):
            c = a[-1]*pow(b[-1], -1, q)
            for j, x in enumerate(reversed(b)):
                a[-1-j] = (a[-1-j]-c*x) % q
            while a and a[-1] == 0:
                a.pop()
        a, b = b, a
    if len(a) != 1:
        raise ValueError("Repeated branch point")
    points = [(x, y) for x in range(q) if q != 29 or x != 28 for y in range(1, q)
              if (y*y-sum(c*x**i for i, c in enumerate(poly))) % q == 0]
    if len(points)+2 != parent_length(q):
        raise ValueError("Missing rational fiber")

    if not isinstance(sites, list) or len(sites) != h:
        raise ValueError("Wrong number of conjugate pairs")
    seen = set()
    for site in sites:
        if (not isinstance(site, list) or len(site) != 2
                or any(not isinstance(z, list) or len(z) != 2
                       or any(type(x) is not int or not 0 <= x < q for x in z) for z in site)):
            raise ValueError("Invalid extension point")
        (x, y), (u, v) = site
        if not 1 <= y <= q//2 or not (u or v) or (x, y, u, v) in seen:
            raise ValueError("Repeated, noncanonical or ramified pair")
        seen.add((x, y, u, v))
        real, imag = 0, 0
        for c in reversed(poly):
            real, imag = (real*x + nu*imag*y + c) % q, (real*y + imag*x) % q
        if (real, imag) != ((u*u + nu*v*v) % q, 2*u*v % q):
            raise ValueError("Reference point off the curve")
    return points


def _graph(q, nu, points, sites):
    """Real rows of old evaluations followed by the two components at each point."""
    h = len(sites)
    odd = h % 2
    cap = (len(points)//2+3+h+odd)//2
    # A term x^j, B term y*x^(j-4), or their sum for the odd leading constraint.
    terms = [(j, 1, 0) for j in range(cap+1-odd)]
    terms += [(j, 0, 1) for j in range(4, cap+1-odd)]
    if odd:
        terms.append((cap, 1, 1))
    for j, a, b in terms:
        row = [(a*x**j + (b*y*x**(j-4) if b else 0)) % q for x, y in points]
        row.extend([a+b if j == cap else 0, (a-b) % q if j == cap-odd else 0])
        for (x, y), (u, v) in sites:
            powers = [(1, 0)]
            for _ in range(j):
                r, t = powers[-1]
                powers.append(((x*r+nu*y*t) % q, (x*t+y*r) % q))
            r, t = powers[j]
            z, w = powers[j-4] if b else (0, 0)
            row.extend([(a*r + u*z + nu*v*w) % q, (a*t + u*w + v*z) % q])
        yield row


def _decode(row, q, nu, inverses, columns):
    """Remove old-site weights and map actual reference symbols into the residue space."""
    n_old = len(inverses)
    real = row[:2*n_old:2]
    imag = [z*w % q for z, w in zip(row[1:2*n_old:2], inverses, strict=True)]
    refs = list(zip(row[2*n_old::2], row[2*n_old+1::2], strict=True))
    for column in columns:
        r, t = 0, 0
        for (a, b), c in zip(refs, column, strict=True):
            r += a*(c % q) + nu*b*(c // q)
            t += b*(c % q) + a*(c // q)
        real.append(r % q)
        imag.append(t % q)
    return real, imag


def _singleton_counts(q, nu, sites, basis):
    """Count blocks admitting a singleton for each possible nonreal root."""
    def norm(x, y):
        return (x*x - nu*y*y) % q

    if any(x and i//2 != j//2 for i, row in enumerate(basis) for j, x in enumerate(row)):
        raise ValueError("Expected two by two reference blocks")
    counts = {(x, y): 0 for x in range(q) for y in range(1, q)}
    options = []
    for j, ((x, y), _) in enumerate(sites):
        ratios = set()
        for row in basis[2*j:2*j+2]:
            left, right = row[2*j:2*j+2]
            a, c = left % q, left // q
            b, d = right % q, right // q
            if (a*d-b*c) % q == 0:
                raise ValueError("Real and imaginary singleton components are dependent")
            u, v = norm(a+nu*d, c+b), norm(a-nu*d, c-b)
            if not u or not v:
                raise ValueError("Singleton vanishes at a reference point")
            ratios.add(u*pow(v, -1, q) % q)
        options.append(ratios)
        for r, t in counts:
            if any((norm(x-r, y-t) - z*norm(x-r, -y-t)) % q == 0 for z in ratios):
                counts[r, t] += 1
    histogram = [0]*(len(sites)+1)
    for hits in counts.values():
        histogram[hits] += 1
    return histogram, options


def check_paired(w, rank_fp, checks):
    q, n = w["q"], w["n"]
    poly, nu = _CURVES[q]
    old = parent_length(q)
    base = old//2-2
    h = (n-old)//2
    weights, sites, basis, matrix = w["weights"], w["sites"], w["basis"], w["matrix"]
    if (not isinstance(weights, list) or len(weights) != old
            or any(type(t) is not int or not 0 < t < q for t in weights)):
        raise ValueError("Expected nonzero prime-field weights")
    points = _points(q, poly, nu, sites, h)
    checks.append("conjugate_points")
    if rank_fp([r[:2*old] for r in matrix], q) != n or rank_fp([r[2*old:] for r in matrix], q) != 4*h:
        raise ValueError("Wrong projection rank")
    checks.append("matrix_rank")
    for a, b in combinations(matrix, 2):
        if sum(a[j]*b[j+1] - a[j+1]*b[j] for j in range(0, 2*n, 2)) % q:
            raise ValueError("Nonzero symplectic product")
    checks.append("symplectic_commutation")

    graph = list(_graph(q, nu, points, sites))
    inverses = [pow(t, -1, q) for t in weights]
    columns = list(zip(*basis, strict=True))
    decoded = [part for row in matrix for part in _decode(row, q, nu, inverses, columns)]
    # A decoded component belongs to the graph exactly when adding it cannot increase rank.
    if (len(graph) != n//2 or rank_fp([r[:old] for r in graph], q) != n//2
            or rank_fp(graph + decoded, q) != n//2):
        raise ValueError("Physical matrix does not realize the residue evaluations")
    checks.append("residue_evaluations")
    histogram, options = _singleton_counts(q, nu, sites, basis)
    distance = min(base+h, base+4)
    if sum(histogram) != q*(q-1) or any(histogram[base+3+h-distance:]):
        raise ValueError("Too many simultaneous singleton blocks")
    checks.append("singleton_norms")
    info = {"parent_n": old, "conjugate_pairs": h, "multipliers_checked": sum(histogram),
            "singleton_histogram": histogram}
    if w["proof"] == "paired_quartic":
        if h < 5 or any(histogram[h-2:]):
            raise ValueError("Quartic exclusion requires fewer simultaneous linear singletons")
        info.update(_quartic(q, nu, poly, sites, options))
        checks.append("quartic_exclusion")
        distance += 1
    elif w["proof"] in DEGREES:
        distance, receipt = check_higher(w, nu, poly, histogram, options, rank_fp)
        info.update(receipt)
        checks.append("higher_norm_exclusion")
        if receipt["zero_masks"]:
            checks.append("physical_exclusion")
    return distance, info


@lru_cache(maxsize=1)
def _compiled_quartic():
    directory = tempfile.TemporaryDirectory(prefix="bounds-quartic-")
    exe = Path(directory.name) / "quartic"
    subprocess.run(["c++", "-std=c++17", "-O3", "-Wall", "-Wextra", "-Werror", str(Path(__file__).with_name("quartic.cpp")),
                    "-o", str(exe)], check=True, capture_output=True, timeout=90)
    return directory, exe


def _quartic(q, nu, poly, sites, options):
    """Exclude weight q+3 by a finite calculation."""
    entries = [q, len(sites), nu, *poly]
    ratios = {}
    separated = False
    for (t, y), values in zip(sites, options, strict=True):
        if len(values) != 1 or 1 in values:
            raise ValueError("Expected one nontrivial singleton ratio per block")
        ratio, = values
        # Canonical distinct points above the same t are opposite sheets.
        key = tuple(t)
        if key in ratios and ratios[key] != ratio:
            separated = True
        ratios[key] = ratio
        entries.extend([*t, *y, ratio])
    if not separated:
        raise ValueError("No opposite sheets with unequal singleton ratios")
    directory, exe = _compiled_quartic()
    proc = subprocess.run([str(exe)], input=" ".join(map(str, entries))+"\n",
                          text=True, capture_output=True, timeout=240)
    fields = proc.stdout.split()
    if len(fields) != 6 or fields[0] != "QUARTIC" or not all(f.isdecimal() for f in fields[1:]):
        raise ValueError("Invalid quartic enumeration receipt")
    tried, filtered, starts, factors, survivors = map(int, fields[1:])
    if (tried != q**5 or not 0 < filtered <= tried or starts != filtered*q*q
            or factors == 0 or not survivors <= factors <= filtered*q**4):
        raise ValueError("Incomplete quartic enumeration")
    if survivors:
        raise ValueError("A quartic norm factor survives the exclusion")
    if proc.returncode != 0:
        raise ValueError("Quartic checker did not complete")
    return {"quartics_checked": tried, "quartics_filtered": filtered,
            "coefficient_pairs": starts, "norm_factors": factors, "survivors": survivors}
