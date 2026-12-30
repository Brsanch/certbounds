"""Split GF(23) curve certificates.

Polynomials and residue coordinates use increasing degree. A complex label
a+i*b is stored as a+23*b. All elimination is over the prime field.
"""
from __future__ import annotations

from itertools import combinations, product
from math import comb

_Q = 23
_P = [1, 0, 14, 15, 6, 8, 14, 0, 1]
_N = [22, 0, 9, 8, 17, 15, 9]  # x^8 - P
_QUADRATICS = ([1, 0, 1], [2, 0, 1], [3, 0, 1])


def _rem(poly, modulus):
    d = len(modulus) - 1
    values = list(poly) + [0]*d
    scale = pow(modulus[d], -1, _Q)
    for i in range(len(values)-1, d-1, -1):
        c = values[i]*scale % _Q
        if c:
            for j in range(d):
                values[i-d+j] -= c*modulus[j]
    return [v % _Q for v in values[:d]]


def _eval(poly, x):
    v = 0
    for c in reversed(poly):
        v = (x*v+c) % _Q
    return v


def _points(rank):
    deriv = [i*c for i, c in enumerate(_P)][1:]
    if rank([_rem([0]*i+deriv, _P) for i in range(8)], _Q) != 8:
        raise ValueError("Repeated branch point")
    pts = [(x, y) for x in range(_Q) for y in range(1, _Q) if y*y % _Q == _eval(_P, x)]
    if len(pts) != 46:
        raise ValueError("Missing split fiber")
    return pts


def _reduce(rows, columns):
    """Pivot in the first columns and apply the same operations to the remaining entries."""
    rows = [row[:] for row in rows]
    r = 0
    for j in range(columns):
        k = next((i for i in range(r, len(rows)) if rows[i][j]), None)
        if k is None:
            continue
        rows[k], rows[r] = rows[r], rows[k]
        inv = pow(rows[r][j], -1, _Q)
        rows[r] = [a*inv % _Q for a in rows[r]]
        for i, row in enumerate(rows):
            if i != r and (c := row[j]):
                rows[i] = [(a-c*b) % _Q for a, b in zip(row, rows[r])]
        r += 1
        if r == len(rows):
            break
    return r, rows


def _affine(h, pts):
    # Each (j,a,b) denotes a*x^j + b*y*x^(j-4).
    high = 13 if h == 1 else 12
    base = [(j, 1, 0) for j in range(high)] + [(j, 0, 1) for j in range(4, high)]
    lifts = [(13, 1, 0), (13, 0, 1)]
    if h == 2:
        base.append((12, 1, -1))
        lifts = [(14, 1, 1)] + lifts + [(12, 1, 1)]

    def evaluate(j, a, b):
        return [(a*x**j + (b*y*x**(j-4) if b else 0)) % _Q for x, y in pts]

    return ([-pow(y, -1, _Q) % _Q for _, y in pts],
            [evaluate(*v) for v in base], [evaluate(*v) for v in lifts])


def _factors(h):
    return _QUADRATICS[:(h-3*(h % 2))//2]


def _residue(a, b, h):
    out = []
    for factor in _factors(h):
        out.extend(_rem(a, factor))
        out.extend(_rem(b, factor))
    if h % 2:
        out.extend(_rem([x-y for x, y in zip(a, [0]*4+b, strict=True)], _N))
    return out


def _projective(h, pts):
    e, d = h % 2, (27+h)//2
    factors = _factors(h)
    if any(_eval(f, x) == 0 for f in factors for x in range(_Q)):
        raise ValueError("Split quadratic residue factor")
    if e and (any(_eval(_N, x) == 0 for x in range(_Q))
              or any(not any(_rem(_N, f)) for f in factors)):
        raise ValueError("Invalid degree-six residue factor")
    weights = []
    for x, y in pts:
        t = (x**4+y) if e else 1
        for factor in factors:
            t *= _eval(factor, x)
        weights.append(-pow(y*t, -1, _Q) % _Q)
    weights.extend([-pow(2, -1, _Q), -pow(7, -1, _Q)] if e else [-1, 1])
    mons = [(j, 1, 0) for j in range(d+1-e)] + [(j, 0, 1) for j in range(4, d+1-e)]
    if e:
        mons.append((d, 1, 1))
    rows = []
    for j, u, v in mons:
        a, b = [0]*(d+1), [0]*(d-3)
        a[j] = u
        if v:
            b[j-4] = v
        values = [(_eval(a, x)+y*_eval(b, x)) % _Q for x, y in pts]
        values.extend([(a[d]+b[d-4]) % _Q, (a[d-e]-b[d-4-e]) % _Q])
        rows.append(_residue(a, b, h) + values)
    k = 2*h
    r, reduced = _reduce(rows, k)
    if r != k or len(rows) != 24+h:
        raise ValueError("Incomplete residue space")
    # First k rows lift the unit residues. The rest span H.
    return weights, [row[k:] for row in reduced[k:]], [row[k:] for row in reduced[:k]]


def _expand(weights, base, lifts, re, im, affine):
    def lift(row):
        return [sum(a*b for a, b in zip(row, col)) % _Q for col in zip(*lifts)]

    k = len(lifts)
    weights = weights + [1]*k
    first, second = [], []
    for i in range(-len(base), k):
        if i < 0:
            a, b = base[i]+[0]*k, [0]*len(weights)
        else:
            a, b = lift(re[i])+[int(i == j) for j in range(k)], lift(im[i])+[0]*k
        first.append([z for x, y, w in zip(a, b, weights, strict=True) for z in (x, y*w % _Q)])
        second.append([z for x, y, w in zip(a, b, weights, strict=True) for z in (-y % _Q, x*w % _Q)])
    if affine:
        return [r for pair in zip(first, second) for r in pair]
    return first + second


def _shift(row, h):
    """Multiply by x within each residue field or quotient ring."""
    mods = [f for f in _factors(h) for _ in range(2)] + ([_N] if h % 2 else [])
    out = []
    for f in mods:
        part = row[len(out):len(out)+len(f)-1]
        out.extend(_rem([0]+part, f))
    return out


def _zero_block(frames):
    return any(all(not any(row[j:j+4]) for row in frames) for j in (0, 4, 8))


def _independent(rows):
    pivots = {}
    for original in rows:
        row = original[:]
        for j, c in enumerate(row):
            if not c:
                continue
            if j not in pivots:
                t = pow(c, -1, _Q)
                pivots[j] = [x*t % _Q for x in row]
                break
            pivot = pivots[j]
            for i in range(j, len(row)):
                row[i] = (row[i]-c*pivot[i]) % _Q
        else:
            return False
    return True


def _pencils(re, im, h):
    # For F+iG on the selected rows the necessary pencil equation is
    # bF-G(X+aI)=0. Carry both residues through elimination on any failures.
    k = 2*h
    real = re + [[-x % _Q for x in row] for row in im]
    imag = im + re
    shifted = [_shift(row, h) for row in imag]
    sets = [s+tuple(j+k for j in s) for s in combinations(range(k), h-2)]
    vanishing = 0
    for a, b in product(range(_Q), range(1, _Q)):
        images = [[(b*x-a*y-z) % _Q for x, y, z in zip(u, v, w)]
                  for u, v, w in zip(real, imag, shifted)]
        for indices in sets:
            if _independent([images[i] for i in indices]):
                continue
            if h != 6:
                raise ValueError("Linear multiplier not excluded")
            r, reduced = _reduce([images[i]+real[i]+imag[i] for i in indices], k)
            kernel = [part for row in reduced[r:] for part in (row[k:2*k], row[2*k:])]
            if not kernel or not _zero_block(kernel):
                raise ValueError("Linear multiplier kernel has no common vanishing block")
            vanishing += 1
    return {"pencils_checked": _Q*(_Q-1)*len(sets), "pencil_zero_blocks": vanishing}


def _singleton(re, im):
    # At h=5 the imaginary part vanishes modulo x²+1. If an independent
    # degree-two ratio exists its imaginary multiplier is a multiple of x²+1.
    # Multiply the real part by x²+1 instead of dividing the imaginary part.
    for a, b in zip(re, im):
        if not any(a[:4]) or any(b[:4]):
            raise ValueError("Missing singleton quadratic restriction")
        xb = _shift(b, 5)
        real = [(x+y) % _Q for x, y in zip(a, _shift(_shift(a, 5), 5))]
        if not _independent([v[4:] for v in (b, xb, _shift(xb, 5), real)]):
            raise ValueError("Possible quadratic singleton multiplier")
    return {"singletons_checked": len(re)}


def _det_zero(f, g, j):
    # AD-BC in F[x]/(x²+c) on one block, coefficients constant first.
    c = 1+j//4
    a, b, u, v = f[j:j+4]
    r, s, x, y = g[j:j+4]
    return ((a*x-c*b*y-u*r+c*v*s) % _Q == 0
            and (a*y+b*x-u*s-v*r) % _Q == 0)


def _pair_labels(re, im, i, j):
    yield re[j], im[j]
    for a, b in product(range(_Q), repeat=2):
        yield ([(x+a*y-b*z) % _Q for x, y, z in zip(re[i], re[j], im[j])],
               [(x+b*y+a*z) % _Q for x, y, z in zip(im[i], re[j], im[j])])


def _pairs(re, im):
    total = vanished = quadratic = 0
    for i, j in combinations(range(12), 2):
        for f, g in _pair_labels(re, im, i, j):
            total += 1
            zeros = sum(_det_zero(f, g, t) for t in (0, 4, 8))
            if not zeros:
                raise ValueError("Missing nonsplit determinant factor")
            if _zero_block([f, g]):
                vanished += 1
            elif zeros == 3:
                xf, xg = _shift(f, 6), _shift(g, 6)
                if not _independent([f, xf, _shift(xf, 6), g, xg, _shift(xg, 6)]):
                    raise ValueError("Possible quadratic multiplier on a pair")
                quadratic += 1
    return {"projective_pairs_checked": total, "pair_zero_blocks": vanished,
            "quadratics_checked": quadratic}


def check_curve(matrix, basis, n, rank, checks):
    """The caller checks domains, dimensions, integer entries and field ranges."""
    affine = n in (48, 50)
    old = 46 if affine else 48
    h = (n-old)//2
    pts = _points(rank)
    weights, base, lifts = (_affine if affine else _projective)(h, pts)
    re = [[z % _Q for z in row] for row in basis]
    im = [[z // _Q for z in row] for row in basis]
    if matrix != _expand(weights, base, lifts, re, im, affine):
        raise ValueError("Matrix differs from the evaluation and reference expansion")
    if rank([r[:2*old] for r in matrix], _Q) != n:
        raise ValueError("Noninjective old projection")
    for a, b in combinations(matrix, 2):
        if sum(a[j]*b[j+1]-a[j+1]*b[j] for j in range(0, 2*n, 2)) % _Q:
            raise ValueError("Nonzero symplectic pairing")
    checks.extend(["curve_expansion", "matrix_rank", "symplectic_commutation"])
    for subset in combinations(range(2*h), h):
        if not _independent([v[i] for i in subset for v in (re, im)]):
            raise ValueError("Real and imaginary residues are dependent")
    checks.append("real_independence")
    proof = {"parent_n": old, "subsets_checked": comb(2*h, h)}
    if h == 5:
        proof.update(_singleton(re, im))
        checks.append("quadratic_singletons")
    if h == 6:
        proof.update(_pairs(re, im))
        checks.append("quadratic_pairs")
    if h >= 3:
        proof.update(_pencils(re, im, h))
        checks.append("linear_pencils")
    return (22 if affine else 23), proof
