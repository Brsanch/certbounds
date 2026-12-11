"""Coupled projections for odd ternary stabilizer states. See docs/design/ternary_planes.md."""

from functools import lru_cache
from itertools import combinations, product
from pathlib import Path
import subprocess
import tempfile

from certbounds.lp_bounds import LpRows, build_general_rows

PROFILE = "ternary_coupled_planes_v1"
VECTORS = tuple(product(range(3), repeat=3))[1:]


def _dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True)) % 3


def _neg(a):
    return tuple(-x % 3 for x in a)


def _cross(a, b):
    return tuple((a[i-2]*b[i-1] - a[i-1]*b[i-2]) % 3 for i in range(3))


@lru_cache(maxsize=1)
def _group():
    return [{p: (_dot(a, p), _dot(b, p), _dot(c, p)) for p in VECTORS}
            for a, b, c in product(VECTORS, repeat=3) if _dot(_cross(a, b), c) == 1]


def _canonical(points):
    ordered = tuple(sorted(points))
    return min(ordered, tuple(sorted(map(_neg, ordered))))


def _frames(t):
    # Each site is a signed projective point. Global negation is harmless.
    points = [p for p in VECTORS if p < _neg(p)]
    remaining = set()
    for subset in combinations(points, t+2):
        for signs in product((1, -1), repeat=t+1):
            frame = (subset[0], *(p if s == 1 else _neg(p)
                                   for p, s in zip(subset[1:], signs, strict=True)))
            if all(sum(row) % 3 == 0 for row in zip(*frame)):
                remaining.add(_canonical(frame))
    while remaining:
        first = min(remaining)
        for transform in _group():
            remaining.discard(_canonical(transform[p] for p in first))
        yield first


def _polar(x):
    h = len(x)//2
    return _neg(x[h:]) + x[:h]


def _bases(frame):
    # Each nonzero wedge determines a rank-two pair up to a local SL(2) map.
    pairs = {_cross(a, b): (a, b) for a, b in product(VECTORS, repeat=2)}
    columns = [pairs[p][j] for j in (0, 1) for p in frame]
    kernel = list(zip(*columns))
    m = len(columns)
    complement = []
    pivots = {}

    def insert(row):
        for i, old in pivots.items():
            row = tuple((x-row[i]*y) % 3 for x, y in zip(row, old, strict=True))
        if not any(row):
            return False
        j = next(i for i, x in enumerate(row) if x)
        pivots[j] = row if row[j] == 1 else _neg(row)
        return True

    for row in kernel:
        if not insert(row) or any(_dot(_polar(row), s) for s in kernel):
            raise ValueError("invalid shortened stabilizer")
    # Solve the three orthogonality equations by eliminating their images
    # while retaining every associated lift into the ambient space.
    lifts = {}
    for j in range(m):
        v = tuple(int(i == j) for i in range(m))
        for i, old in lifts.items():
            c = _dot(_polar(kernel[i]), v)
            v = tuple((x-c*y) % 3 for x, y in zip(v, old, strict=True))
        image = [_dot(_polar(row), v) for row in kernel]
        if any(image):
            i = next(i for i, x in enumerate(image) if x)
            lifts[i] = v if image[i] == 1 else _neg(v)
        elif insert(v):
            complement.append(v)
    if len(complement) != m-6:
        raise ValueError("incomplete quotient basis")
    gram = [tuple(_dot(_polar(v), w) for w in complement) for v in complement]
    return kernel + complement + gram


@lru_cache(maxsize=3)
def check_planes(t: int) -> tuple[tuple[int, int, int], ...]:
    if type(t) is not int or t not in (4, 5, 7):
        raise ValueError("unsupported ternary plane parameter")
    frames = list(_frames(t))
    if len(frames) != {4: 3, 5: 3, 7: 6}[t]:
        raise ValueError("incomplete ternary frame enumeration")
    data = "".join(str(t)+" "+" ".join(str(x) for row in _bases(f) for x in row)+"\n" for f in frames)
    with tempfile.TemporaryDirectory() as work:
        binary = Path(work) / "planes"
        source = Path(__file__).with_suffix(".cpp")
        try:
            subprocess.run(["c++", "-O3", "-std=c++17", str(source), "-o", str(binary)], check=True)
            replay = subprocess.run([str(binary)], input=data, text=True, stdout=subprocess.PIPE, check=True)
        except (OSError, subprocess.CalledProcessError) as exc:
            raise ValueError(f"ternary plane checker unavailable or failed: {exc}") from exc
    counts = tuple(tuple(map(int, line.split())) for line in replay.stdout.splitlines())
    if (len(counts) != len(frames) or any(
            len(row) != 3 or min(row[:2]) <= 0 or row[2] != int(t == 4) for row in counts)):
        raise ValueError("unexpected ternary plane extension result")
    return counts


def build_cases(n: int, k: int, d: int) -> list[LpRows]:
    if (any(type(x) is not int for x in (n, k, d))
            or (n, k, d) not in ((11, 0, 6), (15, 0, 8))):
        raise ValueError("unsupported ternary plane parameters")
    check_planes(d-1)
    # The finite check excludes the exact-distance case. Use the ordinary
    # self-dual rows for the remaining possibility of even larger distance.
    return [build_general_rows(3, n, k, d+1)]
