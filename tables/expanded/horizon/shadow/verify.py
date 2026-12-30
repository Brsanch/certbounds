"""Exact replay of the finite catalogue accompanying the preprint. Python 3.10+."""
import csv
import gzip
import hashlib
import io
import json
import re
import sys
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path

ROOT = Path(__file__).resolve().parent / "data"
DIGEST = {
    "31-q2.jsonl.gz": "f0177ed1e6a53936fc7a2649d214b4b9ccf4a6e8c22dde25a213215822ee9238",
    "32-q2.jsonl.gz": "bc44455bc8a5bc0d4ae74e1f0de22fad887cdf2481619591f0a9d3936a85de23",
    "33-q2.jsonl.gz": "9617754d973b406a828da2334c3106ac8a1bb5ef7bdcc4025a875a53c59efd52",
    "33-q3.jsonl.gz": "e845cb77aab57d434ba4483245862089f6ed803a87eb84d81ccf994780ad02e1",
    "matrices.jsonl.gz": "d29f4f2fdf11e5e630cb6a3aae51d0de603300c8338d2e6ea3dd5e43cfedf5e8",
    "comparison.csv": "759436cdd2a7f399e44cbde22db88f186042f6215ae81c0889c9a7ccd14990fa",
}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def unique(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, f"duplicate key {key}")
        result[key] = value
    return result


def reject(token):
    raise ValueError(f"invalid number {token}")


def decode(line):
    return json.loads(line, object_pairs_hook=unique, parse_float=reject, parse_constant=reject)


def keys(obj, expected):
    require(type(obj) is dict and set(obj) == set(expected), f"expected keys {sorted(expected)}")


def number(x):
    require(type(x) is str and re.fullmatch(r"(0|-?[1-9][0-9]*)(/[1-9][0-9]*)?", x),
            "invalid multiplier")
    f = Fraction(x)
    return f.numerator if f.denominator == 1 else f


def indexed(obj, allowed, signed=False):
    require(type(obj) is dict, "expected indexed multipliers")
    for key, value in obj.items():
        require(type(key) is str and re.fullmatch(r"0|[1-9][0-9]*", key)
                and int(key) in allowed, f"invalid index {key}")
        y = number(value)
        require(signed or y >= 0, "negative inequality multiplier")
        yield int(key), y


def parameters(obj):
    require(type(obj) is dict and all(type(obj.get(s)) is int for s in "qnkd"), "parameters")
    q, n, k, d = (obj[s] for s in "qnkd")
    require(q in (2, 3) and 2 <= n <= 256 and 0 <= k < n and 2 <= d <= n, "domain")
    return q, n, k, d


def poly(n, r, a):
    """Coefficients of (1+a z)^(n-r) (1-z)^r by logarithmic differentiation."""
    out = [1]
    for j in range(n):
        v = (a * (n-r) - r - (a-1)*j) * out[j]
        if j:
            v -= a * (n-j+1) * out[j-1]
        require(v % (j+1) == 0, "nonintegral coefficient")
        out.append(v // (j+1))
    return out


@lru_cache(maxsize=4)
def kernel(q, n):
    return list(zip(*(poly(n, r, q*q-1) for r in range(n+1))))


def squares(total, boxes):
    a, b = divmod(total, boxes)
    return (boxes-b)*a*a + b*(a+1)**2


def plotkin(n, d, w, size):
    # Balance zero occurrences across n boxes and other occurrences across 3n.
    collisions = squares(size*(n-w), n) + squares(size*w, 3*n)
    return size*(size-1)*d <= n*size**2 - collisions


@lru_cache(maxsize=None)
def cap(n, d, w):
    """Johnson recursion with an integer Plotkin test for constant weight w."""
    if w < 0 or w > n:
        return 0
    if n < d or 2*w < d:
        return 1
    if 2*w == d:
        return n // w
    bound = 3*n*cap(n-1, d, w-1) // w
    if w < n:
        bound = min(bound, n*cap(n-1, d, w) // (n-w))
    den = 3*n*d - 6*n*w + 4*w*w
    if den > 0:
        bound = min(bound, 3*n*d // den)
    while bound > 1 and not plotkin(n, d, w, bound):
        bound -= 1
    return bound


def finish(columns, rhs):
    require(rhs < 0, "nonnegative right side")
    require(min(columns) >= 0, "negative column")
    return -rhs


def short(d, start=1):
    return range(start, (d+1)//2)


def self_dual(n, d, c):
    mode = c["proof_mode"]
    require(mode in ("triangle", "s_branch", "jp_s_branch"), "self-dual mode")
    weights = range(n % 2, n+1, 2)
    # The needed coefficients are [z^r](1+z)^w(1-3z)^(n-w).
    # Reversing the signs of z in poly(n,w,3) gives precisely this basis.
    basis = {w: [v * (-1)**r for r, v in enumerate(poly(n, w, 3))] for w in weights}
    if mode == "triangle":
        branches = {None: c["dual"]}
    else:
        cases = [-1] + list(short(d, n % 2)[::2])
        keys(c["branches"], map(str, cases))
        branches = {s: c["branches"][str(s)] for s in cases}
    margins = []
    for s, b in branches.items():
        fields = {"y_eq", "y_A"}
        if s is None:
            fields.add("y_tri")
        if mode == "jp_s_branch" and "y_jp" in b:
            fields.add("y_jp")
        keys(b, fields)
        terms = dict(indexed(b["y_eq"], range(d), True))
        terms.update((r, -v) for r, v in indexed(b["y_A"], range(d, n+1)))
        triangle = number(b.get("y_tri", "0"))
        require(triangle >= 0, "triangle sign")
        forced = s is not None and s >= 0
        free = [w for w in weights if s is None or (w >= d-s if forced else 2*w >= d)]
        jp = dict(indexed(b.get("y_jp", {}), [w for w in free if 2*w >= d]))
        rhs = (1 << n)*terms.get(0, 0) + triangle
        for w, y in jp.items():
            rhs += y * cap(n-s if forced and w == d-s else n, d, w)

        def column(w):
            return (sum(y*basis[w][r] for r, y in terms.items())
                    + (triangle if 2*w < d else 0) + jp.get(w, 0))

        if forced:
            rhs -= column(s)
        margins.append(finish([column(w) for w in free], rhs))
    return margins


def interval(q, n, k):
    """The archive uses prime alphabets only, so p=q here."""
    m = n-k
    require(q in (2, 3) and m >= 4, "quotient domain")
    holes = (q**(m-2) - 1 - (n-1)*(q*q-1)) // (q-1)
    require(holes >= 0, "negative hole count")
    high = q**(m-4)
    return high - holes//q, high


BASE = "a0 sum macwilliams_eq macwilliams_ub shadow_ub degen_ub"
PARITY = "s0_eq shadow_eq shadow_pack_ub shadow_jp_ub"
IMPURE = ("impure_shadow_pack_ub impure_shadow_bp_ub impure_s_lb "
          "impure_sw_ub impure_st_ub impure_sds_ub")


def check_branch(params, batch, label, b, style="", s=None):
    """Accumulate a <= combination on A_r, with free signs for equalities."""
    q, n, k, d = params
    size = q**(n-k)
    pure = label == "pure"
    impure = label == "impure"
    mixed = batch != 33 and label != "even"
    positive = s is not None and s > 0
    names = {31: PARITY, 32: PARITY+" "+IMPURE, 33: "tau_plotkin_ub"}
    keys(b, ["y_"+key for key in (BASE+" "+names[batch]).split()])
    all_r = range(n+1)
    active = [r for r in all_r if not ((label == "even" and r % 2) or (pure and 0 < r < d))]
    if batch == 33 and pure:
        low, high = interval(q, n, k)
        active = [r for r in active if r in (0, n) or low <= r <= high]
    K = kernel(q, n)
    col = [0]*(n+1)
    rhs = 0

    def add(y, bound, coeff):
        nonlocal rhs
        if y:
            rhs += y*bound
            for r in active:
                col[r] += y*coeff(r)

    def scalar(name, legal=True, signed=False):
        y = number(b.get("y_"+name, "0"))
        require((legal or not y) and (signed or y >= 0), "illegal "+name)
        return y

    def items(name, domain, signed=False):
        return indexed(b.get("y_"+name, {}), domain, signed)

    def shadow(j, r):
        return (-1)**r * K[j][r]

    def mac(j, r):
        return K[j][r] - size*(r == j)

    add(scalar("a0", signed=True), 1, lambda r: int(r == 0))
    add(scalar("sum", signed=True), size, lambda r: 1)
    for j, y in items("macwilliams_eq", range(1, d), True):
        add(y, 0, lambda r: mac(j, r))
    for j, y in items("macwilliams_ub", range(d, n+1)):
        add(-y, 0, lambda r: mac(j, r))
    # No ternary certificate uses a shadow row.
    for j, y in items("shadow_ub", all_r if q == 2 else ()):
        add(-y, 0, lambda r: shadow(j, r))
    add(scalar("degen_ub", impure), -(q-1), lambda r: -int(0 < r < d))
    a = q*q-1
    for t, y in items("tau_plotkin_ub", range(1, n+1)):
        add(y, a*t, lambda r: (a*t-(a-1)*n)*(r == n) - a*(t-r)*(0 < r < t))

    add(scalar("s0_eq", mixed, True), 0, lambda r: shadow(0, r))
    fixed = () if s is None else short(d) if s == -1 else range(1, d-s if pure else s)
    for j, y in items("shadow_eq", fixed, True):
        add(y, size*(j == s), lambda r: shadow(j, r))
    add(scalar("shadow_pack_ub", pure and style in ("sp", "jp")), size,
        lambda r: sum(shadow(j, r) for j in short(d, 0)))
    first = d-s if positive else (d+1)//2
    jp = pure and style in ("jp", "sbranch")
    for j, y in items("shadow_jp_ub", range(first, n+1) if jp else ()):
        length = n-s if positive and j == d-s else n
        add(y, size*cap(length, d, j), lambda r: shadow(j, r))

    pack = impure and style in ("ip", "sbranch")
    for j, y in items("impure_shadow_pack_ub", short(d) if pack else ()):
        add(y, size, lambda r: sum(shadow(i, r) for i in range(1, j+1)) - size*(1 <= r <= 2*j))
    for w, y in items("impure_shadow_bp_ub", range((d+1)//2, n+1) if pack else ()):
        scale = size*cap(n, d, w)
        add(y, scale, lambda r: shadow(w, r) - scale*(0 < r < d))
    special = impure and positive
    add(scalar("impure_s_lb", special), -size, lambda r: -shadow(s, r))
    for w, y in items("impure_sw_ub", range(s+1, d-s) if special else ()):
        add(y, 0, lambda r: shadow(w, r) - size*(w-s <= r <= w+s))
    for t, y in items("impure_st_ub", range(s, d-s) if special else ()):
        add(y, size, lambda r: sum(shadow(i, r) for i in range(s, t+1)) - size*(1 <= r <= t+s))
    y = scalar("impure_sds_ub", special)
    if y:
        scale = size*cap(n-s, d, d-s)
        add(y, scale, lambda r: shadow(d-s, r) - size*(d-2*s <= r < d) - scale*(0 < r < d))
    return finish([col[r] for r in active], rhs)


def parity_cases(c, batch):
    b, d, mode = c["branches"], c["d"], c["split_mode"]
    if mode == "two_branch_parity":
        keys(b, ["even", "mixed"])
        for label in ("even", "mixed"):
            yield label, b[label], "", None
        return
    if batch == 31:
        require(mode in ("even__mixed_sp", "even__mixed_sbranch"), "parity mode")
        pure, impure = mode.split("_")[-1], "plain"
    else:
        match = re.fullmatch(r"even__mp_(sp|jp|sbranch)__mi_(plain|ip|sbranch)", mode)
        require(match, "parity mode")
        pure, impure = match.groups()
    parts = {"mixed_"+tag+("_sbranch" if style == "sbranch" else ""): (tag, style)
             for tag, style in (("pure", pure), ("impure", impure))}
    keys(b, ["even", *parts])
    yield "even", b["even"], "", None
    for name, (tag, style) in parts.items():
        if style != "sbranch":
            yield tag, b[name], style, None
            continue
        cases = [-1, *short(d)]
        keys(b[name], [str(s) for s in cases])
        for s in cases:
            yield tag, b[name][str(s)], style, s


def upper(c, batch):
    q, n, k, d = params = parameters(c)
    common = "q n k d id kind".split()
    if batch == 33:
        require(k > 0 and n-k >= 4 and d >= 4, "quotient parameters")
        tag, kind = "qh", "quotient_hyperplane_split_farkas"
        keys(c, common+["branches"])
    else:
        require(batch in (31, 32) and q == 2, "binary parameters")
        if k:
            tag, kind = "kpos", "binary_even_mixed_split_farkas"
            keys(c, common+["split_mode", "branches"])
        else:
            tag, kind = "k0sh", "binary_k0_shadow_coset_farkas"
            keys(c, common+["proof_mode", "dual" if c.get("proof_mode") == "triangle" else "branches"])
    expected = f"w{batch}-{tag}-q{q}-n{n}-k{k}-d{d}"
    require(c["id"] == expected and c["kind"] == kind, "certificate identity")
    if k == 0:
        return self_dual(n, d, c)
    if batch == 33:
        keys(c["branches"], ["pure", "impure"])
        return [check_branch(params, batch, name, b) for name, b in c["branches"].items()]
    return [check_branch(params, batch, *branch) for branch in parity_cases(c, batch)]


def independent(rows, q):
    basis = {}
    for v in rows:
        for j in sorted(basis):
            if v[j]:
                v = [(x-v[j]*y) % q for x, y in zip(v, basis[j])]
        require(any(v), "rank defect")
        j = next(i for i, x in enumerate(v) if x)
        basis[j] = [x*pow(v[j], -1, q) % q for x in v]


def lower(obj):
    """Check pure distance via syndromes of all errors of weight up to two."""
    q, n, k, d = parameters(obj)
    keys(obj, ["q", "n", "k", "d", "rows"])
    require(k and (d == 3 or (q == 2 and d in (4, 5))), "matrix distance domain")
    strings = obj["rows"]
    require(type(strings) is list and len(strings) == n-k, "matrix height")
    require(all(type(v) is str and len(v) == 2*n and set(v) <= set("012"[:q])
                for v in strings), "matrix entries")
    rows = [list(map(int, v)) for v in strings]
    independent(rows, q)
    for u, v in combinations(rows, 2):
        form = sum(u[i]*v[n+i]-u[n+i]*v[i] for i in range(n))
        require(form % q == 0, "noncommuting rows")
    seen = {0}
    sites = []
    for i in range(n):
        site = []
        for x, z in product(range(q), repeat=2):
            if x or z:
                value = sum(((v[i]*z-v[n+i]*x) % q)*q**j for j, v in enumerate(rows))
                require(value not in seen, "single-site collision")
                site.append(value)
                seen.add(value)
        sites.append(site)
    if d >= 4:  # binary only, packed syndrome addition is XOR
        for left, right in combinations(sites, 2):
            for a, b in product(left, right):
                require(a ^ b not in seen, "two-site collision")
                if d == 5:
                    seen.add(a ^ b)
    return len(seen)


def catalogue(raw):
    reader = csv.reader(io.StringIO(raw.decode("ascii")))
    require(next(reader, []) == "batch q n k ref_lo ref_hi upper matched".split(), "header")
    result = {}
    for line in reader:
        require(len(line) == 8 and all(re.fullmatch("0|[1-9][0-9]*", t) for t in line), "row")
        batch, q, n, k, lo, hi, u, flag = map(int, line)
        require(1 <= lo <= hi <= n and lo <= u <= n and flag in (0, 1), "table interval")
        key = q, n, k
        require(key not in result, "duplicate cell")
        result[key] = batch, lo, hi, u, flag
    return result


def replay(root=ROOT):
    require({p.name for p in root.iterdir()} == set(DIGEST), "archive inventory")
    data = {}
    for name, expected in DIGEST.items():
        path = root/name
        require(path.is_file() and not path.is_symlink(), name)
        raw = path.read_bytes()
        require(hashlib.sha256(raw).hexdigest() == expected, "digest mismatch "+name)
        data[name] = raw
    table = catalogue(data.pop("comparison.csv"))
    matrices = data.pop("matrices.jsonl.gz")
    proofs, witnesses, margins = {}, {}, []
    for file, blob in data.items():
        for line in gzip.decompress(blob).splitlines():
            c = decode(line)
            q, n, k, d = parameters(c)
            key = q, n, k
            require(key in table and key not in proofs, "unexpected or repeated proof")
            batch = table[key][0]
            require(file == f"{batch}-q{q}.jsonl.gz", "wrong shard")
            margins.extend(upper(c, batch))
            proofs[key] = d-1
    require(proofs == {key: row[3] for key, row in table.items()}, "upper coverage")
    for line in gzip.decompress(matrices).splitlines():
        obj = decode(line)
        q, n, k, d = parameters(obj)
        key = q, n, k
        require(key not in witnesses, "duplicate matrix")
        lower(obj)
        witnesses[key] = d
    require(witnesses == {key: proofs[key] for key in table if table[key][4]}, "matrix coverage")
    counts = Counter()
    for key, u in proofs.items():
        batch, _, hi, _, _ = table[key]
        counts[batch, "upper"] += 1
        counts[batch, "strict"] += u < hi
        counts[batch, "exact"] += key in witnesses
    return counts, margins


def main():
    require(len(sys.argv) == 1, "usage: python3 verify.py")
    counts, margins = replay()
    print("batch  upper  strict  exact")
    batches = sorted({b for b, name in counts})
    for batch in batches + ["total"]:
        group = batches if batch == "total" else [batch]
        row = [sum(counts[b, name] for b in group) for name in ("upper", "strict", "exact")]
        print(f"{batch:>5} {row[0]:6} {row[1]:7} {row[2]:6}")
    print(f"{len(margins)} branches checked, minimum negative-RHS magnitude {min(margins)}")
    print("Strict means below the archived table upper entry. Exact requires a checked matrix.")


if __name__ == "__main__":
    main()
