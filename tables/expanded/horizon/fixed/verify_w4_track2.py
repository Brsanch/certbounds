"""Exact stabilizer construction checks for w4 track2."""

from __future__ import annotations
import math
import re
from typing import Any

TARGET_HORIZON_BY_Q: dict[int, int] = {2: 256}

VALID_STABILIZER_FAMILIES: frozenset[str] = frozenset({
    "fq2_hermitian",
    "css",
    "graph_state",
    "fq_linear_stabilizer",
    "additive_stabilizer",
})

WITNESS_ID_RE = re.compile(r"^[a-z0-9][a-z0-9_-]{1,63}$")

HT_CERT_KEYS: frozenset[str] = frozenset({"z0", "c1", "c2", "delta", "s"})

ROOS_CERT_KEYS: frozenset[str] = frozenset({"z0", "c1", "c2", "delta", "J"})

VLW_CERT_KEYS: frozenset[str] = frozenset({"kind", "target_d", "tree"})

MAX_VLW_NODES = 512

MAX_GRAY_DIM = 18

_POP16 = [bin(i).count("1") for i in range(65536)]


def _popcount(x: int) -> int:
    c = 0
    while x:
        c += _POP16[x & 65535]
        x >>= 16
    return c


def _is_strict_int(val: Any) -> bool:
    return isinstance(val, int) and not isinstance(val, bool)


def _require_int(val: Any, name: str) -> int:
    if not _is_strict_int(val):
        raise ValueError(f"{name}: expected int, got {type(val).__name__}")
    return int(val)


def _require_bool(val: Any, name: str) -> bool:
    if not isinstance(val, bool):
        raise ValueError(f"{name}: expected bool, got {type(val).__name__}")
    return val


def _is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    if n % 3 == 0:
        return n == 3
    d = 5
    while d * d <= n:
        if n % d == 0 or n % (d + 2) == 0:
            return False
        d += 6
    return True


def _quantum_singleton(n: int, k: int) -> int:
    return (n - k) // 2 + 1


def _comb(n: int, k: int) -> int:
    if k < 0 or k > n:
        return 0
    return math.comb(n, k)


def _rm_dim(r: int, m: int) -> int:
    if r < 0:
        return 0
    if r >= m:
        return 1 << m
    return sum(_comb(m, i) for i in range(r + 1))


def _f2_invert_and_transpose(rows: list[int], n: int) -> list[int]:
    """Given n invertible binary rows of length n, return rows of F = (E^{-1})^T.

    Satisfies E_i . F_j == delta_{i, j} (mod 2).
    """
    if len(rows) != n:
        raise ValueError(f"Expected {n} rows for square binary matrix, got {len(rows)}")
    aug = [rows[i] | (1 << (n + i)) for i in range(n)]
    for c in range(n):
        bit = 1 << c
        piv = -1
        for i in range(c, n):
            if aug[i] & bit:
                piv = i
                break
        if piv < 0:
            raise ValueError("Binary matrix E is singular over F_2")
        if piv != c:
            aug[c], aug[piv] = aug[piv], aug[c]
        prow = aug[c]
        for i in range(n):
            if i != c and (aug[i] & bit):
                aug[i] ^= prow
    # Left half is I_n; right half (shifted by n) is E^{-1}.
    inv_rows = [aug[i] >> n for i in range(n)]
    # Transpose inv_rows to get F = (E^{-1})^T: F[i] has bit j set iff (E^{-1})[j][i] == 1.
    f_rows = [0] * n
    for j in range(n):
        row_j = inv_rows[j]
        for i in range(n):
            if (row_j >> i) & 1:
                f_rows[i] |= 1 << j
    return f_rows


def _f2_exact_min_weight_gray(basis: list[int], n_cols: int) -> int:
    """Exact minimum nonzero Hamming weight of span(basis) via Gray code (dim <= MAX_GRAY_DIM)."""
    k = len(basis)
    if k == 0:
        return n_cols + 1
    if k > MAX_GRAY_DIM:
        raise ValueError(f"Gray enumeration dim={k} exceeds cap {MAX_GRAY_DIM}")
    cur = 0
    best = n_cols + 1
    total = 1 << k
    for step in range(1, total):
        # Lowest set bit index (Python 3.9+ safe)
        lsb = step & -step
        idx = lsb.bit_length() - 1
        cur ^= basis[idx]
        w = _popcount(cur)
        if w < best:
            best = w
            if best == 1:
                return 1
    return best


def _f2_poly_gcd(a: int, b: int) -> int:
    while b:
        da = a.bit_length() - 1
        db = b.bit_length() - 1
        if da < db:
            a, b = b, a
            da, db = db, da
        a ^= b << (da - db)
    return a


def _f2_binary_cyclic_generator_from_z(zset: set[int], n_len: int) -> int:
    """Compute exact binary generator polynomial g(x) | (x^{n_len} - 1) over F_2 from defining set Z."""
    # Find multiplicative order m of 2 mod n_len
    m = 1
    cur = 2 % n_len
    while cur != 1:
        cur = (cur * 2) % n_len
        m += 1
        if m > 24:
            raise ValueError(f"ord_2({n_len}) > 24 too large for exact polynomial factorization")
    # Build F_{2^m} via first irreducible polynomial of degree m over F_2
    irred = _first_irred_f2(m)
    # Find primitive element alpha of F_{2^m}
    order_full = (1 << m) - 1
    facs = _distinct_prime_factors(order_full)
    prim = 0
    for cand in range(2, 1 << m):
        ok = True
        for pf in facs:
            if _f2m_pow(cand, order_full // pf, irred, m) == 1:
                ok = False
                break
        if ok:
            prim = cand
            break
    if prim == 0:
        raise ValueError(f"Failed to find primitive element of F_{{2^{m}}}")
    beta = _f2m_pow(prim, order_full // n_len, irred, m)
    # Partition zset into 2-cyclotomic cosets and multiply minimal polynomials
    rem = set(zset)
    g = 1
    while rem:
        rep = min(rem)
        coset: list[int] = []
        c = rep
        while c in rem:
            rem.remove(c)
            coset.append(c)
            c = (c * 2) % n_len
        # Minimal polynomial = prod_{e in coset} (x - beta^e) in F_{2^m}[x], coeffs land in F_2
        poly = [1]
        for e in coset:
            root = _f2m_pow(beta, e, irred, m)
            nxt = [0] * (len(poly) + 1)
            for i, coeff in enumerate(poly):
                nxt[i] ^= _f2m_mul(coeff, root, irred, m)
                nxt[i + 1] ^= coeff
            poly = nxt
        mp = 0
        for i, coeff in enumerate(poly):
            if coeff not in (0, 1):
                raise ValueError("Minimal polynomial failed to land in F_2[x]")
            if coeff:
                mp |= 1 << i
        # Multiply g *= mp over F_2[x]
        prod = 0
        tmp = g
        shift = 0
        while tmp:
            if tmp & 1:
                prod ^= mp << shift
            tmp >>= 1
            shift += 1
        g = prod
    if g.bit_length() - 1 != len(zset):
        raise ValueError(f"deg(g)={g.bit_length() - 1} != |Z|={len(zset)}")
    return g


def _distinct_prime_factors(n: int) -> list[int]:
    out: list[int] = []
    d = 2
    x = n
    while d * d <= x:
        if x % d == 0:
            out.append(d)
            while x % d == 0:
                x //= d
        d += 1 if d == 2 else 2
    if x > 1:
        out.append(x)
    return out


def _f2m_mul(a: int, b: int, irred: int, m: int) -> int:
    res = 0
    while b:
        if b & 1:
            res ^= a
        b >>= 1
        a <<= 1
        if (a >> m) & 1:
            a ^= irred
    return res


def _f2m_pow(a: int, e: int, irred: int, m: int) -> int:
    res = 1
    base = a
    while e > 0:
        if e & 1:
            res = _f2m_mul(res, base, irred, m)
        base = _f2m_mul(base, base, irred, m)
        e >>= 1
    return res


_IRRED_CACHE: dict[int, int] = {
    1: 0b11,
    2: 0b111,
    3: 0b1011,
    4: 0b10011,
    5: 0b100101,
    6: 0b1000011,
    7: 0b10001001,
    8: 0b100011101,
    9: 0b1000010001,
    10: 0b10000001001,
    11: 0b100000000101,
    12: 0b1000001010011,
}


def _first_irred_f2(m: int) -> int:
    if m in _IRRED_CACHE:
        return _IRRED_CACHE[m]
    # Rabin irreducibility test over F_2
    facs = _distinct_prime_factors(m)
    for cand in range((1 << m) | 1, 1 << (m + 1), 2):
        # Compute x^{2^m} mod cand
        xpow = 2
        ok = True
        for step in range(1, m + 1):
            xpow = _f2m_mul(xpow, xpow, cand, m)
            if step in {m // pf for pf in facs}:
                if _f2_poly_gcd(xpow ^ 2, cand) != 1:
                    ok = False
                    break
        if ok and xpow == 2:
            _IRRED_CACHE[m] = cand
            return cand
    raise ValueError(f"No irreducible polynomial found for degree {m}")


def _cyclic_code_basis_f2(zset: set[int], n_len: int, extended: bool) -> list[int]:
    """Return exact binary generator basis rows for binary cyclic (or extended cyclic) code."""
    dim = n_len - len(zset)
    if dim <= 0:
        return []
    g = _f2_binary_cyclic_generator_from_z(zset, n_len)
    rows: list[int] = []
    for shift in range(dim):
        v = g << shift
        if extended:
            par = _popcount(v) & 1
            v |= par << n_len
        rows.append(v)
    return rows


def _validate_defining_set(
    raw: Any,
    name: str,
    *,
    modulus: int,
    mult: int,
    allow_empty: bool = False,
    residue_mod: tuple[int, int] | None = None,
) -> set[int]:
    if not isinstance(raw, list):
        raise ValueError(f"{name}: must be a list of ints")
    if not raw and not allow_empty:
        raise ValueError(f"{name}: must be non-empty")
    zset: set[int] = set()
    for idx, val in enumerate(raw):
        z = _require_int(val, f"{name}[{idx}]")
        if not (0 <= z < modulus):
            raise ValueError(f"{name}[{idx}]={z} out of [0, {modulus})")
        if residue_mod is not None:
            r_mod, r_rem = residue_mod
            if z % r_mod != r_rem:
                raise ValueError(f"{name}[{idx}]={z} violates z % {r_mod} == {r_rem}")
        if z in zset:
            raise ValueError(f"{name}: duplicate exponent {z}")
        zset.add(z)
    for z in sorted(zset):
        mate = (z * mult) % modulus
        if mate not in zset:
            raise ValueError(f"{name}: not closed under *{mult} mod {modulus}: {z} -> {mate}")
    return zset


def _verify_ht_roos_cert(
    cert: Any,
    name: str,
    *,
    zeros: set[int],
    n_len: int,
    step: int = 1,
) -> int:
    if not isinstance(cert, dict):
        raise ValueError(f"{name}: certificate must be an object")
    if not zeros:
        raise ValueError(f"{name}: empty defining set cannot certify d >= 2")
    keys = set(cert.keys())
    if keys != HT_CERT_KEYS and keys != ROOS_CERT_KEYS:
        raise ValueError(f"{name}: invalid HT/Roos cert keys {sorted(keys)}")
    n_mod = step * n_len
    z0 = _require_int(cert["z0"], f"{name}.z0")
    c1 = _require_int(cert["c1"], f"{name}.c1")
    c2 = _require_int(cert["c2"], f"{name}.c2")
    delta = _require_int(cert["delta"], f"{name}.delta")
    if not (0 <= z0 < n_mod) or z0 % step != 1 % step:
        raise ValueError(f"{name}.z0={z0} invalid")
    if not (1 <= c1 < n_len) or math.gcd(c1, n_len) != 1:
        raise ValueError(f"{name}.c1={c1} invalid")
    if not (1 <= c2 < n_len) or math.gcd(c2, n_len) != 1:
        raise ValueError(f"{name}.c2={c2} invalid")
    if delta < 2:
        raise ValueError(f"{name}.delta={delta} < 2")

    if keys == HT_CERT_KEYS:
        s = _require_int(cert["s"], f"{name}.s")
        if s < 0:
            raise ValueError(f"{name}.s={s} < 0")
        bound = delta + s
        if bound > n_len or bound > len(zeros) + 1:
            raise ValueError(f"{name}: HT bound {bound} exceeds cap")
        j_list = list(range(s + 1))
    else:
        raw_j = cert["J"]
        if not isinstance(raw_j, list) or len(raw_j) < 2:
            raise ValueError(f"{name}.J invalid")
        j_list = [_require_int(v, f"{name}.J[{i}]") for i, v in enumerate(raw_j)]
        if j_list[0] != 0 or any(j_list[i] <= j_list[i - 1] for i in range(1, len(j_list))):
            raise ValueError(f"{name}.J must be strictly increasing starting at 0")
        if j_list[-1] >= n_len:
            raise ValueError(f"{name}.J[-1] >= n_len")
        gaps = (j_list[-1] + 1) - len(j_list)
        if gaps > delta - 2:
            raise ValueError(f"{name}: Roos gap count {gaps} > delta - 2")
        bound = delta + len(j_list) - 1
        if bound > n_len or bound > len(zeros) + 1:
            raise ValueError(f"{name}: Roos bound {bound} exceeds cap")

    for j in j_list:
        base_j = (z0 + j * c2 * step) % n_mod
        for i in range(delta - 1):
            idx = (base_j + i * c1 * step) % n_mod
            if idx not in zeros:
                raise ValueError(f"{name}: missing root {idx} at (i={i}, j={j})")
    return bound


def _cyclotomic_coset(rep: int, modulus: int, mult: int) -> frozenset[int]:
    c: set[int] = set()
    cur = rep % modulus
    while cur not in c:
        c.add(cur)
        cur = (cur * mult) % modulus
    return frozenset(c)


def _verify_vlw_cert(
    cert: Any,
    name: str,
    *,
    zeros: set[int],
    n_len: int,
    mult: int,
    step: int = 1,
) -> int:
    """Independently verify a van Lint-Wilson (1986) shift-branching proof tree."""
    if not isinstance(cert, dict) or set(cert.keys()) != VLW_CERT_KEYS or cert.get("kind") != "vlw":
        raise ValueError(f"{name}: malformed vLW certificate")
    target_d = _require_int(cert["target_d"], f"{name}.target_d")
    if target_d < 2 or target_d > n_len or target_d > len(zeros) + 1:
        raise ValueError(f"{name}: target_d={target_d} out of range")
    n_mod = step * n_len
    nodes_seen = [0]

    def check_node(node: Any, z_in: frozenset[int], z_out: frozenset[int]) -> None:
        nodes_seen[0] += 1
        if nodes_seen[0] > MAX_VLW_NODES:
            raise ValueError(f"{name}: vLW tree exceeds max node cap {MAX_VLW_NODES}")
        if not isinstance(node, dict) or "t" not in node:
            raise ValueError(f"{name}: malformed vLW node")
        t = node["t"]
        if t == "full":
            if len(z_in) != n_len:
                raise ValueError(f"{name}: 'full' leaf requires |Z_in| == {n_len}, got {len(z_in)}")
            return
        if t == "ht":
            if set(node.keys()) != {"t", "cert"}:
                raise ValueError(f"{name}: invalid 'ht' leaf keys")
            bd = _verify_ht_roos_cert(node["cert"], f"{name}.ht", zeros=set(z_in), n_len=n_len, step=step)
            if bd < target_d:
                raise ValueError(f"{name}: 'ht' leaf bound {bd} < target_d={target_d}")
            return
        if t == "chain":
            if set(node.keys()) != {"t", "ops"} or not isinstance(node["ops"], list):
                raise ValueError(f"{name}: invalid 'chain' leaf")
            A: set[int] = set()
            for step_idx, raw_op in enumerate(node["ops"]):
                if not isinstance(raw_op, list) or len(raw_op) != 2:
                    raise ValueError(f"{name}.ops[{step_idx}]: expected [s, b]")
                s = _require_int(raw_op[0], f"{name}.ops[{step_idx}][0]")
                b = _require_int(raw_op[1], f"{name}.ops[{step_idx}][1]")
                if not (0 <= s < n_len) or not (0 <= b < n_mod) or b % step != 1 % step:
                    raise ValueError(f"{name}.ops[{step_idx}]: invalid s={s} or b={b}")
                diff = (s * step) % n_mod
                shifted = {(a + diff) % n_mod for a in A}
                if not (shifted <= z_in):
                    raise ValueError(f"{name}.ops[{step_idx}]: shifted A not subset of Z_in")
                if b not in z_out:
                    raise ValueError(f"{name}.ops[{step_idx}]: extension b={b} not in Z_out")
                if b in shifted:
                    raise ValueError(f"{name}.ops[{step_idx}]: b={b} already in shifted A")
                A = shifted | {b}
            if len(A) < target_d:
                raise ValueError(f"{name}: chain reached |A|={len(A)} < target_d={target_d}")
            return
        if t == "branch":
            if set(node.keys()) != {"t", "rep", "out", "in"}:
                raise ValueError(f"{name}: invalid 'branch' node keys")
            rep = _require_int(node["rep"], f"{name}.rep")
            if not (0 <= rep < n_mod) or rep % step != 1 % step:
                raise ValueError(f"{name}: invalid branch rep={rep}")
            coset = _cyclotomic_coset(rep, n_mod, mult)
            if (coset & z_in) or (coset & z_out):
                raise ValueError(f"{name}: branch coset of {rep} already decided")
            check_node(node["out"], z_in, z_out | coset)
            check_node(node["in"], z_in | coset, z_out)
            return
        raise ValueError(f"{name}: unknown vLW node type {t!r}")

    check_node(cert["tree"], frozenset(zeros), frozenset())
    return target_d


def verify_distance_cert(
    cert: Any,
    name: str,
    *,
    zeros: set[int],
    n_len: int,
    mult: int,
    step: int = 1,
    allow_exact_gray: bool = False,
) -> int:
    """Verify HT/Roos, van Lint-Wilson, or (for binary cyclic dim <= 18) exact Gray-code cert."""
    if isinstance(cert, dict) and cert.get("kind") == "vlw":
        return _verify_vlw_cert(cert, name, zeros=zeros, n_len=n_len, mult=mult, step=step)
    if allow_exact_gray and isinstance(cert, dict) and cert.get("kind") == "exact_gray":
        if mult != 2 or step != 1 or set(cert.keys()) != {"kind", "d"}:
            raise ValueError(f"{name}: exact_gray only valid for binary cyclic codes with keys {{kind, d}}")
        d_claim = _require_int(cert["d"], f"{name}.d")
        dim = n_len - len(zeros)
        if not (1 <= dim <= MAX_GRAY_DIM):
            raise ValueError(f"{name}: exact_gray requires 1 <= dim <= {MAX_GRAY_DIM}, got {dim}")
        basis = _cyclic_code_basis_f2(zeros, n_len, extended=False)
        d_exact = _f2_exact_min_weight_gray(basis, n_len)
        if d_claim < 1 or d_claim > d_exact:
            raise ValueError(f"{name}: claimed exact_gray d={d_claim} > exact {d_exact}")
        return d_exact
    return _verify_ht_roos_cert(cert, name, zeros=zeros, n_len=n_len, step=step)


def verify_css_gcc_chain(chain: Any) -> dict[str, Any]:
    """Independently verify a binary inner chain F_2^{n_in} = A_0 > A_1 > ... > A_L = {0}.

    Returns verified ``n_in``, ``deltas`` (``[s_1..s_L]``), ``d_A`` (``[d(A_0)..d(A_{L-1})]``),
    and ``d_B`` (``[d(A_1^perp)..d(A_L^perp)]``).
    """
    if not isinstance(chain, dict):
        raise ValueError("CSS-GCC chain must be a JSON object")
    cid = chain.get("chain_id")
    if not isinstance(cid, str) or not WITNESS_ID_RE.fullmatch(cid):
        raise ValueError(f"Invalid chain_id: {cid!r}")
    ctype = chain.get("chain_type")

    if ctype == "rm_canonical":
        if set(chain.keys()) != {"chain_id", "chain_type", "m", "n_in", "deltas", "d_A", "d_B"}:
            raise ValueError(f"{cid}: rm_canonical keys mismatch")
        m = _require_int(chain["m"], f"{cid}.m")
        if not (2 <= m <= 6):
            raise ValueError(f"{cid}: rm_canonical requires 2 <= m <= 6, got {m}")
        n_in = 1 << m
        if _require_int(chain["n_in"], f"{cid}.n_in") != n_in:
            raise ValueError(f"{cid}: n_in mismatch")
        # A_0 = RM(m,m), A_1 = RM(m-1,m), ..., A_m = RM(0,m), A_{m+1} = {0}
        # L = m + 1 levels: i = 0..m corresponds to A_i / A_{i+1} = RM(m-i,m)/RM(m-i-1,m)
        # s_i = C(m, m - i) = C(m, i), d(A_i) = 2^i, d(A_{i+1}^perp) = d(RM(i, m)) = 2^{m - i}!
        deltas = [_comb(m, i) for i in range(m + 1)]
        d_A = [1 << i for i in range(m + 1)]
        d_B = [1 << (m - i) for i in range(m + 1)]
        if [_require_int(x, "d") for x in chain["deltas"]] != deltas:
            raise ValueError(f"{cid}: deltas mismatch")
        if [_require_int(x, "d") for x in chain["d_A"]] != d_A:
            raise ValueError(f"{cid}: d_A mismatch")
        if [_require_int(x, "d") for x in chain["d_B"]] != d_B:
            raise ValueError(f"{cid}: d_B mismatch")
        return {"chain_id": cid, "n_in": n_in, "deltas": deltas, "d_A": d_A, "d_B": d_B}

    if ctype == "binary_cyclic_nested":
        exp_keys = {
            "chain_id", "chain_type", "n_0", "extended", "n_in",
            "Z_chain", "certs_A", "certs_B", "deltas", "d_A", "d_B",
        }
        if set(chain.keys()) != exp_keys:
            raise ValueError(f"{cid}: binary_cyclic_nested keys mismatch")
        n_0 = _require_int(chain["n_0"], f"{cid}.n_0")
        extended = _require_bool(chain["extended"], f"{cid}.extended")
        if n_0 < 3 or n_0 % 2 == 0:
            raise ValueError(f"{cid}: n_0={n_0} must be odd >= 3")
        n_in = n_0 + (1 if extended else 0)
        if _require_int(chain["n_in"], f"{cid}.n_in") != n_in:
            raise ValueError(f"{cid}: n_in mismatch")
        raw_zc = chain["Z_chain"]
        raw_ca = chain["certs_A"]
        raw_cb = chain["certs_B"]
        if not isinstance(raw_zc, list) or len(raw_zc) < 1:
            raise ValueError(f"{cid}: Z_chain must be non-empty")
        if not isinstance(raw_ca, list) or len(raw_ca) != len(raw_zc):
            raise ValueError(f"{cid}: certs_A length mismatch")
        if not isinstance(raw_cb, list) or len(raw_cb) != len(raw_zc):
            raise ValueError(f"{cid}: certs_B length mismatch")

        # Validate A_1 > A_2 > ... > A_{L-1} defined by Z_1 < Z_2 < ... < Z_{L-1}
        z_sets: list[set[int]] = []
        dims: list[int] = [n_in]  # dim(A_0) = n_in
        d_A: list[int] = [1]      # d(A_0) = 1
        d_B: list[int] = []       # d(A_1^perp), ..., d(A_{L-1}^perp), d(A_L^perp)=1
        all_roots = set(range(n_0))

        for idx, (rz, ca, cb) in enumerate(zip(raw_zc, raw_ca, raw_cb)):
            zs = _validate_defining_set(rz, f"{cid}.Z_chain[{idx}]", modulus=n_0, mult=2, allow_empty=False)
            if extended and 0 in zs:
                raise ValueError(f"{cid}.Z_chain[{idx}]: extended binary cyclic chain requires 0 not in Z")
            if idx > 0 and not (z_sets[-1] < zs):
                raise ValueError(f"{cid}: Z_chain must be strictly increasing")
            dim_j = n_0 - len(zs)
            if dim_j < 1:
                raise ValueError(f"{cid}.Z_chain[{idx}]: A_j has dim {dim_j} < 1")
            da_j = verify_distance_cert(
                ca, f"{cid}.certs_A[{idx}]", zeros=zs, n_len=n_0, mult=2, step=1, allow_exact_gray=True
            )
            if extended:
                da_j += da_j & 1
            # Dual defining set:
            # Non-extended: Z(A_j^perp) = {0..n_0-1} \ (-Z_j)
            # Extended (0 not in Z_j): Z((A_j^{ext})^perp) = ({0..n_0-1} \ (-Z_j)) \ {0} (extended)
            neg_zs = {(-z) % n_0 for z in zs}
            z_dual = all_roots - neg_zs
            if extended:
                z_dual.discard(0)
            if not z_dual:
                if extended and cb is None:
                    # zs == {1..n_0-1} => A_j is repetition [n_0+1,1,n_0+1], dual is even-weight [n_0+1,n_0,2]
                    db_j = 2
                else:
                    raise ValueError(f"{cid}.Z_chain[{idx}]: dual defining set unexpectedly empty")
            else:
                db_j = verify_distance_cert(
                    cb, f"{cid}.certs_B[{idx}]", zeros=z_dual, n_len=n_0, mult=2, step=1, allow_exact_gray=True
                )
                if extended:
                    db_j += db_j & 1
            z_sets.append(zs)
            dims.append(dim_j)
            d_A.append(da_j)
            d_B.append(db_j)

        dims.append(0)
        d_B.append(1)  # d(A_L^perp) = d(F_2^{n_in}) = 1
        deltas = [dims[i] - dims[i + 1] for i in range(len(dims) - 1)]
        if any(s < 1 for s in deltas) or sum(deltas) != n_in:
            raise ValueError(f"{cid}: invalid deltas={deltas}")
        if [_require_int(x, "d") for x in chain["deltas"]] != deltas:
            raise ValueError(f"{cid}: deltas mismatch")
        claimed_da = [_require_int(x, "d") for x in chain["d_A"]]
        claimed_db = [_require_int(x, "d") for x in chain["d_B"]]
        if len(claimed_da) != len(d_A) or any(c < 1 or c > e for c, e in zip(claimed_da, d_A)):
            raise ValueError(f"{cid}: claimed d_A exceeds certified")
        if len(claimed_db) != len(d_B) or any(c < 1 or c > e for c, e in zip(claimed_db, d_B)):
            raise ValueError(f"{cid}: claimed d_B exceeds certified")
        return {"chain_id": cid, "n_in": n_in, "deltas": deltas, "d_A": d_A, "d_B": d_B}

    if ctype == "binary_matrix_chain":
        exp_keys = {"chain_id", "chain_type", "n_in", "E_rows", "deltas", "d_A", "d_B"}
        if set(chain.keys()) != exp_keys:
            raise ValueError(f"{cid}: binary_matrix_chain keys mismatch")
        n_in = _require_int(chain["n_in"], f"{cid}.n_in")
        if not (2 <= n_in <= 32):
            raise ValueError(f"{cid}: binary_matrix_chain requires 2 <= n_in <= 32")
        raw_e = chain["E_rows"]
        if not isinstance(raw_e, list) or len(raw_e) != n_in:
            raise ValueError(f"{cid}: E_rows must have length {n_in}")
        mask_all = (1 << n_in) - 1
        e_rows: list[int] = []
        for idx, rv in enumerate(raw_e):
            v = _require_int(rv, f"{cid}.E_rows[{idx}]")
            if not (0 <= v <= mask_all):
                raise ValueError(f"{cid}.E_rows[{idx}] out of bit range")
            e_rows.append(v)
        f_rows = _f2_invert_and_transpose(e_rows, n_in)
        raw_deltas = chain["deltas"]
        if not isinstance(raw_deltas, list) or len(raw_deltas) < 2:
            raise ValueError(f"{cid}: deltas must have >= 2 levels")
        deltas = [_require_int(x, f"{cid}.deltas[{i}]") for i, x in enumerate(raw_deltas)]
        if any(x < 1 for x in deltas) or sum(deltas) != n_in:
            raise ValueError(f"{cid}: invalid deltas={deltas}")
        claimed_da = [_require_int(x, f"{cid}.d_A[{i}]") for i, x in enumerate(chain["d_A"])]
        claimed_db = [_require_int(x, f"{cid}.d_B[{i}]") for i, x in enumerate(chain["d_B"])]
        if len(claimed_da) != len(deltas) or len(claimed_db) != len(deltas):
            raise ValueError(f"{cid}: d_A/d_B length mismatch")

        # Verify A_i = span(E_rows[off_i : n_in]) and A_{i+1}^perp = span(F_rows[0 : off_{i+1}])
        offs = [0]
        for s in deltas:
            offs.append(offs[-1] + s)
        cert_da: list[int] = []
        cert_db: list[int] = []
        for i in range(len(deltas)):
            a_basis = e_rows[offs[i]:]
            if len(a_basis) <= MAX_GRAY_DIM:
                da = _f2_exact_min_weight_gray(a_basis, n_in)
            elif claimed_da[i] == 1:
                da = 1
            elif claimed_da[i] == 2:
                # Distance >= 2 iff every row has even weight (orthogonal to all-ones)
                if all((_popcount(row) & 1) == 0 for row in a_basis):
                    da = 2
                else:
                    raise ValueError(f"{cid}: A_{i} claimed d=2 but contains odd-weight row")
            else:
                raise ValueError(f"{cid}: A_{i} dim={len(a_basis)} > {MAX_GRAY_DIM} cannot verify d={claimed_da[i]}")
            if not (1 <= claimed_da[i] <= da):
                raise ValueError(f"{cid}: d_A[{i}]={claimed_da[i]} > verified {da}")
            cert_da.append(da)

            b_basis = f_rows[:offs[i + 1]]
            if len(b_basis) <= MAX_GRAY_DIM:
                db = _f2_exact_min_weight_gray(b_basis, n_in)
            elif claimed_db[i] == 1:
                db = 1
            elif claimed_db[i] == 2:
                if all((_popcount(row) & 1) == 0 for row in b_basis):
                    db = 2
                else:
                    raise ValueError(f"{cid}: B_{i} claimed d=2 but contains odd-weight row")
            else:
                raise ValueError(f"{cid}: B_{i} dim={len(b_basis)} > {MAX_GRAY_DIM} cannot verify d={claimed_db[i]}")
            if not (1 <= claimed_db[i] <= db):
                raise ValueError(f"{cid}: d_B[{i}]={claimed_db[i]} > verified {db}")
            cert_db.append(db)

        return {"chain_id": cid, "n_in": n_in, "deltas": deltas, "d_A": cert_da, "d_B": cert_db}

    raise ValueError(f"{cid}: unsupported chain_type={ctype!r}")


def _verify_css_gcc_outer_spec(
    spec: Any,
    *,
    N: int,
    s: int,
    ctx: str,
) -> dict[str, Any]:
    """Verify one outer code specification over F_{2^s} of length N.

    Returns {fam, K, D, D_dual, extra} where D is inf (None) when K == 0,
    and D_dual is minimum distance of O^perp (None when K == N, or 1 if unknown).
    """
    if not isinstance(spec, dict) or "kind" not in spec:
        raise ValueError(f"{ctx}: outer spec must be an object with 'kind'")
    kind = spec["kind"]

    if kind == "trivial":
        if set(spec.keys()) != {"kind", "K"}:
            raise ValueError(f"{ctx}: trivial keys mismatch")
        K = _require_int(spec["K"], f"{ctx}.K")
        if K == 0:
            return {"fam": "trivial", "K": 0, "D": None, "D_dual": 1, "extra": None}
        if K == N:
            return {"fam": "trivial", "K": N, "D": 1, "D_dual": None, "extra": None}
        raise ValueError(f"{ctx}: trivial requires K in {{0, {N}}}, got {K}")

    if kind == "grs_char2":
        if set(spec.keys()) != {"kind", "K"}:
            raise ValueError(f"{ctx}: grs_char2 keys mismatch")
        q_out = 1 << s
        if N > q_out:
            raise ValueError(f"{ctx}: grs_char2 requires N={N} <= 2^{s} = {q_out}")
        K = _require_int(spec["K"], f"{ctx}.K")
        if not (0 <= K <= N):
            raise ValueError(f"{ctx}: grs_char2 K={K} out of [0, {N}]")
        D = None if K == 0 else (N - K + 1)
        D_dual = None if K == N else (K + 1)
        return {"fam": "grs_char2", "K": K, "D": D, "D_dual": D_dual, "extra": None}

    if kind == "hermitian_ag":
        if s % 2 != 0 or s < 2:
            raise ValueError(f"{ctx}: hermitian_ag requires even s >= 2, got {s}")
        r = 1 << (s // 2)
        if N % r != 0 or not (1 <= N // r <= r * r):
            raise ValueError(f"{ctx}: hermitian_ag requires N={N} to be a fiber multiple t*{r} <= {r**3}")
        g = r * (r - 1) // 2
        if set(spec.keys()) == {"kind", "K"}:
            K = _require_int(spec["K"], f"{ctx}.K")
            if K == 0:
                return {"fam": "hermitian_ag", "K": 0, "D": None, "D_dual": 1, "extra": None}
            if K == N:
                return {"fam": "hermitian_ag", "K": N, "D": 1, "D_dual": None, "extra": None}
            raise ValueError(f"{ctx}: hermitian_ag with K key only supports K in {{0, {N}}}")
        if set(spec.keys()) != {"kind", "m"}:
            raise ValueError(f"{ctx}: hermitian_ag keys mismatch")
        m = _require_int(spec["m"], f"{ctx}.m")
        if not (2 * g - 1 <= m <= N - 1):
            raise ValueError(f"{ctx}: hermitian_ag m={m} outside [{2 * g - 1}, {N - 1}]")
        K = m - g + 1
        D = N - m
        m_dual = N + 2 * g - 2 - m
        D_dual = (N - m_dual) if m_dual <= N - 1 else 1
        return {"fam": "hermitian_ag", "K": K, "D": D, "D_dual": D_dual, "extra": m}

    if kind == "binary_rm":
        if s != 1:
            raise ValueError(f"{ctx}: binary_rm requires s == 1, got {s}")
        if N < 4 or (N & (N - 1)) != 0:
            raise ValueError(f"{ctx}: binary_rm requires power-of-2 N >= 4, got {N}")
        m_out = N.bit_length() - 1
        if set(spec.keys()) != {"kind", "r"}:
            raise ValueError(f"{ctx}: binary_rm keys mismatch")
        r_out = _require_int(spec["r"], f"{ctx}.r")
        if not (-1 <= r_out <= m_out):
            raise ValueError(f"{ctx}: binary_rm r={r_out} outside [-1, {m_out}]")
        K = _rm_dim(r_out, m_out)
        D = None if r_out < 0 else (1 << (m_out - r_out))
        r_dual = m_out - 1 - r_out
        D_dual = None if r_dual < 0 else (1 << (m_out - r_dual))
        return {"fam": "binary_rm", "K": K, "D": D, "D_dual": D_dual, "extra": r_out}

    if kind == "binary_cyclic_ext":
        if s != 1:
            raise ValueError(f"{ctx}: binary_cyclic_ext requires s == 1, got {s}")
        if set(spec.keys()) != {"kind", "n_out", "extended", "Z", "cert"}:
            raise ValueError(f"{ctx}: binary_cyclic_ext keys mismatch")
        n_out = _require_int(spec["n_out"], f"{ctx}.n_out")
        extended = _require_bool(spec["extended"], f"{ctx}.extended")
        if n_out < 3 or n_out % 2 == 0 or N != n_out + (1 if extended else 0):
            raise ValueError(f"{ctx}: invalid n_out={n_out}, extended={extended} for N={N}")
        Z = _validate_defining_set(spec["Z"], f"{ctx}.Z", modulus=n_out, mult=2, allow_empty=False)
        if extended and 0 in Z:
            raise ValueError(f"{ctx}: extended binary cyclic outer requires 0 not in Z")
        K = n_out - len(Z)
        if K < 1:
            raise ValueError(f"{ctx}: binary_cyclic_ext has K={K} < 1")
        D = verify_distance_cert(
            spec["cert"], f"{ctx}.cert", zeros=Z, n_len=n_out, mult=2, step=1, allow_exact_gray=True
        )
        if extended:
            D += D & 1
        return {
            "fam": "binary_cyclic_ext",
            "K": K,
            "D": D,
            "D_dual": 1,
            "extra": (n_out, extended, Z),
        }

    raise ValueError(f"{ctx}: unsupported outer kind {kind!r}")


_F4_MUL = ((0, 0, 0, 0), (0, 1, 2, 3), (0, 2, 3, 1), (0, 3, 1, 2))

_F4_INV = (0, 1, 3, 2)

_F4_CONJ = (0, 1, 3, 2)


def _f4_rank(mat: list[list[int]]) -> int:
    if not mat:
        return 0
    m = [list(row) for row in mat]
    nr = len(m)
    nc = len(m[0])
    rk = 0
    for c in range(nc):
        piv = -1
        for i in range(rk, nr):
            if m[i][c]:
                piv = i
                break
        if piv < 0:
            continue
        if piv != rk:
            m[rk], m[piv] = m[piv], m[rk]
        inv = _F4_INV[m[rk][c]]
        if inv != 1:
            m[rk] = [_F4_MUL[x][inv] for x in m[rk]]
        prow = m[rk]
        for i in range(rk + 1, nr):
            fac = m[i][c]
            if fac:
                mrow = _F4_MUL[fac]
                m[i] = [m[i][j] ^ mrow[prow[j]] for j in range(nc)]
        rk += 1
    return rk


def _scale_packed_f4(x: int, c: int, ell: int) -> int:
    if c == 1:
        return x
    if c == 0:
        return 0
    m0 = ((1 << (2 * ell)) - 1) // 3
    lo = x & m0
    hi = (x >> 1) & m0
    if c == 2:
        return hi | ((lo ^ hi) << 1)
    return (lo ^ hi) | (lo << 1)


_HEX_RE = re.compile(r"^[0-9a-f]+$")

_GP_CACHE: dict[tuple[int, frozenset[int]], int] = {}


def _f2_poly_mod(dividend: int, divisor: int) -> int:
    deg_d = divisor.bit_length() - 1
    rem = dividend
    while rem:
        deg_r = rem.bit_length() - 1
        if deg_r < deg_d:
            break
        rem ^= divisor << (deg_r - deg_d)
    return rem


def _verify_rains_puncture_hermitian(wit: dict[str, Any]) -> dict[str, Any]:
    """Verify a general Rains Puncture Code F_4-Hermitian stabilizer witness.

    Given any F_4-cyclic/constacyclic code C = [N_amb, N_amb - |Z|, >= d]_4 (not
    required to be dual-containing), let S = C^{perp_H}. Its puncture code P(S) is
    the binary cyclic code of length N_amb with defining set
      Z_P = closure_{*2}({ ((2*a + b) % (r*N_amb)) // r : a, b in Z }).
    Any binary codeword w in P(S) of Hamming weight n = wt(w) satisfies S_W <= (S_W)^{perp_H}
    and (S_W)^{perp_H} == C_{W^c} has minimum weight >= d(C) >= d (100% pure), yielding
    a pure [[n, k, d]]_2 F_4-Hermitian code for any 0 <= k <= n - 2*|Z| with (n - k) even.
    """
    exp_keys = {
        "id", "kind", "stage", "q", "n", "k", "d", "pure",
        "N_amb", "r", "Z", "cert", "w_hex",
    }
    if set(wit.keys()) != exp_keys:
        raise ValueError(f"rains_puncture_hermitian: keys mismatch {sorted(wit.keys())}")
    wid = wit["id"]
    q = _require_int(wit["q"], f"{wid}.q")
    n = _require_int(wit["n"], f"{wid}.n")
    k = _require_int(wit["k"], f"{wid}.k")
    d = _require_int(wit["d"], f"{wid}.d")
    pure = _require_bool(wit["pure"], f"{wid}.pure")
    n_amb = _require_int(wit["N_amb"], f"{wid}.N_amb")
    r_tw = _require_int(wit["r"], f"{wid}.r")
    if q != 2 or not pure or r_tw not in (1, 3) or n_amb < 3 or n_amb % 2 == 0 or n_amb > 2047:
        raise ValueError(f"{wid}: invalid rains_puncture_hermitian parameters")
    if not (2 <= n <= min(256, n_amb)) or not (0 <= k <= n) or (n - k) % 2 != 0:
        raise ValueError(f"{wid}: invalid (n, k)=({n}, {k})")
    n_mod = r_tw * n_amb
    Z = _validate_defining_set(wit["Z"], f"{wid}.Z", modulus=n_mod, mult=4, residue_mod=(r_tw, 1 % r_tw))
    if k > n - 2 * len(Z):
        raise ValueError(f"{wid}: claimed k={k} > n - 2*|Z| = {n - 2 * len(Z)}")
    d_cert = verify_distance_cert(wit["cert"], f"{wid}.cert", zeros=Z, n_len=n_amb, mult=4, step=r_tw)
    if d > d_cert:
        raise ValueError(f"{wid}: d={d} > certified d(C)={d_cert}")

    # Compute exact binary defining set Z_P of puncture code P(S)
    zp: set[int] = set()
    zl = list(Z)
    if r_tw == 1:
        for a in zl:
            a2 = (2 * a) % n_amb
            for b in zl:
                zp.add((a2 + b) % n_amb)
    else:
        for a in zl:
            a2 = (2 * a) % n_mod
            for b in zl:
                s_ab = (a2 + b) % n_mod
                if s_ab % 3 != 0:
                    raise ValueError(f"{wid}: constacyclic sum {s_ab} not divisible by 3")
                zp.add((s_ab // 3) % n_amb)
    todo = list(zp)
    while todo:
        nxt = (2 * todo.pop()) % n_amb
        if nxt not in zp:
            zp.add(nxt)
            todo.append(nxt)
    if len(zp) >= n_amb:
        raise ValueError(f"{wid}: puncture code P(S) is trivial")

    cache_key = (n_amb, frozenset(zp))
    g_p = _GP_CACHE.get(cache_key)
    if g_p is None:
        g_p = _f2_binary_cyclic_generator_from_z(zp, n_amb)
        _GP_CACHE[cache_key] = g_p

    w_hex = wit["w_hex"]
    if not isinstance(w_hex, str) or not _HEX_RE.fullmatch(w_hex):
        raise ValueError(f"{wid}.w_hex: must be non-empty lowercase hex string")
    w_int = int(w_hex, 16)
    if w_int <= 0 or w_int >= (1 << n_amb):
        raise ValueError(f"{wid}.w_hex: out of range for N_amb={n_amb}")
    if _popcount(w_int) != n:
        raise ValueError(f"{wid}.w_hex: popcount={_popcount(w_int)} != n={n}")
    if _f2_poly_mod(w_int, g_p) != 0:
        raise ValueError(f"{wid}.w_hex: w(x) not divisible by g_P(x) over F_2[x]")

    return {
        "q": 2, "n": n, "k": k, "d": d, "pure_to": d, "mode": "pure",
        "family": "fq2_hermitian", "parents": [],
    }


def _verify_exact_dc_hermitian(wit: dict[str, Any]) -> dict[str, Any]:
    expected_keys = {"id", "kind", "stage", "q", "n", "k", "d", "pure", "ell", "a_poly"}
    if set(wit.keys()) != expected_keys:
        raise ValueError(f"exact_dc_hermitian: keys mismatch {sorted(wit.keys())}")
    wid = wit["id"]
    q = _require_int(wit["q"], f"{wid}.q")
    n = _require_int(wit["n"], f"{wid}.n")
    k = _require_int(wit["k"], f"{wid}.k")
    d = _require_int(wit["d"], f"{wid}.d")
    pure = _require_bool(wit["pure"], f"{wid}.pure")
    ell = _require_int(wit["ell"], f"{wid}.ell")
    if q != 2 or not pure or ell < 2 or n != 2 * ell or not (2 <= d <= 7):
        raise ValueError(f"{wid}: invalid exact_dc_hermitian parameters")
    raw_a = wit["a_poly"]
    if not isinstance(raw_a, list) or len(raw_a) != ell:
        raise ValueError(f"{wid}.a_poly: expected list of length {ell}")
    a_full = [_require_int(c, f"{wid}.a_poly[{i}]") for i, c in enumerate(raw_a)]
    if any(not (0 <= c <= 3) for c in a_full) or not any(a_full):
        raise ValueError(f"{wid}.a_poly: invalid F_4 coefficients")

    b_full = [0] * ell
    for i, c in enumerate(a_full):
        if c:
            b_full[(-i) % ell] = _F4_CONJ[c]

    H = [[0] * (2 * ell) for _ in range(ell)]
    cols: list[int] = []
    for j in range(ell):
        packed = 0
        for t, c in enumerate(a_full):
            if c:
                row_idx = (j + t) % ell
                H[row_idx][j] = c
                packed |= c << (2 * row_idx)
        cols.append(packed)
    for j in range(ell):
        packed = 0
        for t, c in enumerate(b_full):
            if c:
                row_idx = (j + t) % ell
                H[row_idx][ell + j] = c
                packed |= c << (2 * row_idx)
        cols.append(packed)

    for r1 in range(ell):
        hr1 = H[r1]
        for r2 in range(r1, ell):
            hr2 = H[r2]
            acc = 0
            for j in range(2 * ell):
                if hr1[j] and hr2[j]:
                    acc ^= _F4_MUL[hr1[j]][_F4_CONJ[hr2[j]]]
            if acc != 0:
                raise ValueError(f"{wid}: H H^dagger != 0 at ({r1}, {r2})")

    rk = _f4_rank(H)
    if k != 2 * (ell - rk):
        raise ValueError(f"{wid}: k={k} != 2*(ell - rank)={2 * (ell - rk)}")

    if any(c == 0 for c in cols):
        raise ValueError(f"{wid}: zero column in H")
    cols_s = [(c, _scale_packed_f4(c, 2, ell), _scale_packed_f4(c, 3, ell)) for c in cols]
    max_w = d - 1
    L = (max_w - 1) // 2
    R = (max_w - 1) - L

    def check_case(c_fixed: int, pool_s: list[tuple[int, int, int]]) -> None:
        m = len(pool_s)
        tab: dict[int, int] = {0: 0}
        if L >= 1:
            for i in range(m):
                for v in pool_s[i]:
                    if v not in tab:
                        tab[v] = 1
        if L >= 2:
            for i in range(m):
                pi = pool_s[i]
                for j in range(i + 1, m):
                    pj = pool_s[j]
                    for vi in pi:
                        for vj in pj:
                            s = vi ^ vj
                            if s not in tab:
                                tab[s] = 2
        if c_fixed in tab and 1 + tab[c_fixed] <= max_w:
            raise ValueError(f"{wid}: found dual codeword of weight <= {max_w}")
        if R >= 1:
            for i in range(m):
                for vi in pool_s[i]:
                    wl = tab.get(c_fixed ^ vi)
                    if wl is not None and 2 + wl <= max_w:
                        raise ValueError(f"{wid}: found dual codeword of weight <= {max_w}")
        if R >= 2:
            for i in range(m):
                for vi in pool_s[i]:
                    t1 = c_fixed ^ vi
                    for j in range(i + 1, m):
                        for vj in pool_s[j]:
                            wl = tab.get(t1 ^ vj)
                            if wl is not None and 3 + wl <= max_w:
                                raise ValueError(f"{wid}: found dual codeword of weight <= {max_w}")
        if R >= 3:
            for i in range(m):
                for vi in pool_s[i]:
                    t1 = c_fixed ^ vi
                    for j in range(i + 1, m):
                        for vj in pool_s[j]:
                            t2 = t1 ^ vj
                            for k_i in range(j + 1, m):
                                for vk in pool_s[k_i]:
                                    wl = tab.get(t2 ^ vk)
                                    if wl is not None and 4 + wl <= max_w:
                                        raise ValueError(f"{wid}: found dual codeword of weight <= {max_w}")

    check_case(cols[0], cols_s[1:])
    check_case(cols[ell], cols_s[ell + 1:])
    return {
        "q": 2, "n": n, "k": k, "d": d, "pure_to": d, "mode": "pure",
        "family": "fq2_hermitian", "parents": [],
    }


def _verify_exact_css_cyclic(wit: dict[str, Any]) -> dict[str, Any]:
    """Verify exact-distance binary cyclic (or extended) CSS code via syndrome MITM (d <= 7)
    or Gray-code enumeration (dim <= MAX_GRAY_DIM)."""
    expected_keys = {
        "id", "kind", "stage", "q", "n", "k", "d", "pure",
        "n_cyc", "extended", "Z_1", "Z_2", "proof_mode",
    }
    if set(wit.keys()) != expected_keys:
        raise ValueError(f"exact_css_cyclic: keys mismatch {sorted(wit.keys())}")
    wid = wit["id"]
    q = _require_int(wit["q"], f"{wid}.q")
    n = _require_int(wit["n"], f"{wid}.n")
    k = _require_int(wit["k"], f"{wid}.k")
    d = _require_int(wit["d"], f"{wid}.d")
    pure = _require_bool(wit["pure"], f"{wid}.pure")
    n_cyc = _require_int(wit["n_cyc"], f"{wid}.n_cyc")
    extended = _require_bool(wit["extended"], f"{wid}.extended")
    pmode = wit["proof_mode"]
    if q != 2 or not pure or n_cyc < 3 or n_cyc % 2 == 0:
        raise ValueError(f"{wid}: invalid exact_css_cyclic params")
    if n != n_cyc + (1 if extended else 0):
        raise ValueError(f"{wid}: n mismatch")
    Z1 = _validate_defining_set(wit["Z_1"], f"{wid}.Z_1", modulus=n_cyc, mult=2)
    Z2 = _validate_defining_set(wit["Z_2"], f"{wid}.Z_2", modulus=n_cyc, mult=2)
    if extended and (0 in Z1 or 0 in Z2):
        raise ValueError(f"{wid}: extended requires 0 not in Z_1, Z_2")
    if Z1 & {(-z) % n_cyc for z in Z2}:
        raise ValueError(f"{wid}: CSS orthogonality violated")
    exp_k = n_cyc - len(Z1) - len(Z2) - (1 if extended else 0)
    if exp_k < 0 or k != exp_k:
        raise ValueError(f"{wid}: k={k} != {exp_k}")

    def exact_d_of(Z: set[int]) -> int:
        dim = n_cyc - len(Z)
        if pmode == "gray":
            if dim > MAX_GRAY_DIM:
                raise ValueError(f"{wid}: gray dim={dim} > {MAX_GRAY_DIM}")
            basis = _cyclic_code_basis_f2(Z, n_cyc, extended=False)
            d_raw = _f2_exact_min_weight_gray(basis, n_cyc)
            return d_raw + (d_raw & 1) if extended else d_raw
        if pmode == "syndrome":
            max_w = (d - 2 if (extended and (d % 2 == 0)) else d - 1)
            if max_w < 1 or max_w > 6:
                raise ValueError(f"{wid}: syndrome MITM supports max_w in 1..6, got {max_w}")
            # Parity-check columns of cyclic code with defining set Z:
            # dual has defining set Z_perp = {0..n_cyc-1} \ (-Z), dim = |Z|
            g = _f2_binary_cyclic_generator_from_z(Z, n_cyc)
            deg_g = len(Z)
            # Column j is x^j mod g(x) (cyclic syndrome!). By cyclic symmetry, fix coord 0 in codeword!
            cols = [0] * n_cyc
            cur = 1
            for j in range(n_cyc):
                cols[j] = cur
                cur <<= 1
                if (cur >> deg_g) & 1:
                    cur ^= g
            # Check no weight 1..max_w codeword with bit 0 set:
            # That is cols[0] + sum_{t in S} cols[t] == 0 with |S| <= max_w - 1, S subset {1..n_cyc-1}.
            L = (max_w - 1) // 2
            R = (max_w - 1) - L
            pool = cols[1:]
            m = len(pool)
            tab: dict[int, int] = {0: 0}
            if L >= 1:
                for i in range(m):
                    v = pool[i]
                    if v not in tab:
                        tab[v] = 1
            if L >= 2:
                for i in range(m):
                    vi = pool[i]
                    for j in range(i + 1, m):
                        s = vi ^ pool[j]
                        if s not in tab:
                            tab[s] = 2
            if L >= 3:
                for i in range(m):
                    vi = pool[i]
                    for j in range(i + 1, m):
                        vij = vi ^ pool[j]
                        for k_i in range(j + 1, m):
                            s = vij ^ pool[k_i]
                            if s not in tab:
                                tab[s] = 3
            c0 = cols[0]
            if c0 in tab and 1 + tab[c0] <= max_w:
                raise ValueError(f"{wid}: syndrome found codeword of weight <= {max_w}")
            if R >= 1:
                for i in range(m):
                    wl = tab.get(c0 ^ pool[i])
                    if wl is not None and 2 + wl <= max_w:
                        raise ValueError(f"{wid}: syndrome found codeword of weight <= {max_w}")
            if R >= 2:
                for i in range(m):
                    t1 = c0 ^ pool[i]
                    for j in range(i + 1, m):
                        wl = tab.get(t1 ^ pool[j])
                        if wl is not None and 3 + wl <= max_w:
                            raise ValueError(f"{wid}: syndrome found codeword of weight <= {max_w}")
            if R >= 3:
                for i in range(m):
                    t1 = c0 ^ pool[i]
                    for j in range(i + 1, m):
                        t2 = t1 ^ pool[j]
                        for k_i in range(j + 1, m):
                            wl = tab.get(t2 ^ pool[k_i])
                            if wl is not None and 4 + wl <= max_w:
                                raise ValueError(f"{wid}: syndrome found codeword of weight <= {max_w}")
            d_raw = max_w + 1
            return d_raw + (d_raw & 1) if extended else d_raw
        raise ValueError(f"{wid}: unsupported proof_mode={pmode!r}")

    d1 = exact_d_of(Z1)
    d2 = d1 if Z2 == Z1 else exact_d_of(Z2)
    if d > min(d1, d2):
        raise ValueError(f"{wid}: claimed d={d} > verified min({d1}, {d2})")
    return {"q": 2, "n": n, "k": k, "d": d, "pure_to": d, "mode": "pure", "family": "css", "parents": []}


def _cell_pure_to_int(cell: dict[str, Any]) -> int:
    k = int(cell["k"])
    n = int(cell["n"])
    d_lo = int(cell["d_lo"])
    if k == n:
        return max(1, d_lo)
    if k == 0:
        return d_lo
    pt = cell.get("lo_pure_to")
    if _is_strict_int(pt) and int(pt) >= 1:
        return min(int(pt), d_lo)
    if cell.get("lo_mode") == "pure":
        return d_lo
    return 1


def _verify_parent_cell(
    cid: str,
    available_cells: dict[str, dict[str, Any]],
    ctx: str,
) -> tuple[int, int, int, int, int, str]:
    if not isinstance(cid, str) or cid not in available_cells:
        raise ValueError(f"{ctx}: parent cell {cid!r} has no verified premise")
    c = available_cells[cid]
    fam = str(c["lo_fam"])
    if fam not in VALID_STABILIZER_FAMILIES:
        raise ValueError(f"{ctx}: parent {cid} has non-stabilizer family {fam!r}")
    return (
        int(c["q"]),
        int(c["n"]),
        int(c["k"]),
        int(c["d_lo"]),
        _cell_pure_to_int(c),
        fam,
    )


def verify_witness_record(
    wit: Any,
    *,
    available_cells: dict[str, dict[str, Any]],
    verified_chains: dict[str, dict[str, Any]],
) -> dict[str, Any]:
    """Verify any single Wave 4 Track 2 witness record fail-closed."""
    if not isinstance(wit, dict):
        raise ValueError("Witness must be a JSON object")
    wid = wit.get("id")
    if not isinstance(wid, str) or not WITNESS_ID_RE.fullmatch(wid):
        raise ValueError(f"Invalid witness id: {wid!r}")
    kind = wit.get("kind")
    stage = _require_int(wit.get("stage"), f"{wid}.stage")
    if stage not in (1, 2):
        raise ValueError(f"{wid}: stage must be 1 or 2, got {stage}")

    q = _require_int(wit.get("q"), f"{wid}.q")
    n = _require_int(wit.get("n"), f"{wid}.n")
    k = _require_int(wit.get("k"), f"{wid}.k")
    d = _require_int(wit.get("d"), f"{wid}.d")
    if q != 2 or not (1 <= n <= 256) or not (0 <= k <= n) or not (2 <= d <= _quantum_singleton(n, k)):
        raise ValueError(f"{wid}: invalid (q,n,k,d)=({q},{n},{k},{d})")

    # --- 1A. Deep Multi-Level Binary CSS-GCC ---
    if kind == "css_gcc_algebraic":
        exp_keys = {
            "id", "kind", "stage", "q", "n", "k", "d", "pure_to", "mode",
            "chain_id", "N", "outer_X", "outer_Z",
        }
        if set(wit.keys()) != exp_keys:
            raise ValueError(f"{wid}: css_gcc_algebraic keys mismatch {sorted(wit.keys())}")
        ch_id = wit["chain_id"]
        if not isinstance(ch_id, str) or ch_id not in verified_chains:
            raise ValueError(f"{wid}: unknown chain_id {ch_id!r}")
        ch = verified_chains[ch_id]
        N = _require_int(wit["N"], f"{wid}.N")
        if N < 2 or n != N * ch["n_in"]:
            raise ValueError(f"{wid}: N={N}, n_in={ch['n_in']} mismatch n={n}")
        raw_ox = wit["outer_X"]
        raw_oz = wit["outer_Z"]
        L = len(ch["deltas"])
        if not isinstance(raw_ox, list) or not isinstance(raw_oz, list) or len(raw_ox) != L or len(raw_oz) != L:
            raise ValueError(f"{wid}: outer_X/outer_Z must have length {L}")

        ox_list = [
            _verify_css_gcc_outer_spec(raw_ox[i], N=N, s=ch["deltas"][i], ctx=f"{wid}.outer_X[{i}]")
            for i in range(L)
        ]
        oz_list = [
            _verify_css_gcc_outer_spec(raw_oz[i], N=N, s=ch["deltas"][i], ctx=f"{wid}.outer_Z[{i}]")
            for i in range(L)
        ]

        # Check exact trace-dual CSS compatibility O_i^perp <= O'_i at every level i
        active_levels: list[int] = []
        k_tot = 0
        for i in range(L):
            ox, oz = ox_list[i], oz_list[i]
            kx, kz = ox["K"], oz["K"]
            if kx + kz < N:
                raise ValueError(f"{wid}: level {i} violates K_X + K_Z >= N ({kx} + {kz} < {N})")
            fx, fz = ox["fam"], oz["fam"]
            if fx == "binary_cyclic_ext" or fz == "binary_cyclic_ext":
                if not (
                    (fx == "binary_cyclic_ext" and fz == "binary_cyclic_ext")
                    or (fx == "trivial" and kx == N)
                    or (fz == "trivial" and kz == N)
                ):
                    raise ValueError(f"{wid}: level {i} incompatible outer families {fx!r}, {fz!r}")
                if fx == "binary_cyclic_ext" and fz == "binary_cyclic_ext":
                    nx, ex_x, zx = ox["extra"]
                    nz, ex_z, zz = oz["extra"]
                    if nx != nz or ex_x != ex_z:
                        raise ValueError(f"{wid}: level {i} mismatched cyclic outer parameters")
                    if zx & {(-z) % nx for z in zz}:
                        raise ValueError(f"{wid}: level {i} cyclic CSS orthogonality violated")
            else:
                # For grs_char2, hermitian_ag, binary_rm: all are strictly nested chains with
                # code(K)^perp = code(N - K); trivial K=0 or K=N is the bottom/top of every chain.
                if fx != fz and fx != "trivial" and fz != "trivial":
                    raise ValueError(f"{wid}: level {i} incompatible outer families {fx!r}, {fz!r}")
            if kx + kz > N:
                active_levels.append(i)
                k_tot += (kx + kz - N) * ch["deltas"][i]

        if k != k_tot:
            raise ValueError(f"{wid}: k={k} != derived {k_tot}")

        d_A = ch["d_A"]
        d_B = ch["d_B"]
        pt_claim = _require_int(wit["pure_to"], f"{wid}.pure_to")
        mode_claim = wit["mode"]
        if mode_claim not in ("pure", "degenerate"):
            raise ValueError(f"{wid}: invalid mode {mode_claim!r}")

        if k_tot == 0:
            dx_terms = [d_A[i] * ox_list[i]["D"] for i in range(L) if ox_list[i]["D"] is not None]
            dz_terms = [d_B[i] * oz_list[i]["D"] for i in range(L) if oz_list[i]["D"] is not None]
            if not dx_terms or not dz_terms:
                raise ValueError(f"{wid}: empty distance terms at k=0")
            d_bound = min(min(dx_terms), min(dz_terms))
            pt_bound = d_bound
            if mode_claim != "pure" or pt_claim != d:
                raise ValueError(f"{wid}: k=0 requires mode='pure' and pure_to==d")
        else:
            i_min = active_levels[0]
            i_max = active_levels[-1]
            dx_terms = [d_A[i] * ox_list[i]["D"] for i in range(0, i_max + 1) if ox_list[i]["D"] is not None]
            dz_terms = [d_B[i] * oz_list[i]["D"] for i in range(i_min, L) if oz_list[i]["D"] is not None]
            if not dx_terms or not dz_terms:
                raise ValueError(f"{wid}: empty distance terms")
            d_bound = min(min(dx_terms), min(dz_terms))
            # Exact stabilizer minimum weight lower bound (pure_to)
            stx_terms = [d_A[i] * oz_list[i]["D_dual"] for i in range(L) if oz_list[i]["D_dual"] is not None]
            stz_terms = [d_B[i] * ox_list[i]["D_dual"] for i in range(L) if ox_list[i]["D_dual"] is not None]
            pt_bound = min([d_bound] + stx_terms + stz_terms)

        if d > d_bound:
            raise ValueError(f"{wid}: claimed d={d} > CSS-GCC bound {d_bound}")
        if not (1 <= pt_claim <= min(pt_bound, d)):
            raise ValueError(f"{wid}: pure_to={pt_claim} > certified {min(pt_bound, d)}")
        if mode_claim == "pure" and pt_claim < d:
            raise ValueError(f"{wid}: mode='pure' requires pure_to == d")
        return {
            "q": 2, "n": n, "k": k, "d": d, "pure_to": pt_claim, "mode": mode_claim,
            "family": "css", "parents": [],
        }

    # --- 1B. Explicit F_{2^s} Quantum GRS / Hermitian-AG Concatenation ---
    if kind == "qmds_concat":
        outer_kind = wit.get("outer_kind")
        if outer_kind == "grs_char2":
            exp_keys = {
                "id", "kind", "stage", "q", "n", "k", "d", "pure_to", "mode",
                "outer_kind", "s", "N", "K_out", "r_bundle", "inner_cell_id",
            }
            if set(wit.keys()) != exp_keys:
                raise ValueError(f"{wid}: qmds_concat(grs_char2) keys mismatch")
            s = _require_int(wit["s"], f"{wid}.s")
            N = _require_int(wit["N"], f"{wid}.N")
            K_out = _require_int(wit["K_out"], f"{wid}.K_out")
            r_bundle = _require_int(wit["r_bundle"], f"{wid}.r_bundle")
            if s < 1 or s > 16 or N < 2 or N > (1 << s) or not (1 <= K_out <= N - 1):
                raise ValueError(f"{wid}: invalid grs_char2 outer params")
            D_out = (N - K_out) // 2 + 1
        elif outer_kind == "hermitian_ag":
            exp_keys = {
                "id", "kind", "stage", "q", "n", "k", "d", "pure_to", "mode",
                "outer_kind", "s", "N", "K_out", "m_1", "m_2", "r_bundle", "inner_cell_id",
            }
            if set(wit.keys()) != exp_keys:
                raise ValueError(f"{wid}: qmds_concat(hermitian_ag) keys mismatch")
            s = _require_int(wit["s"], f"{wid}.s")
            N = _require_int(wit["N"], f"{wid}.N")
            K_out = _require_int(wit["K_out"], f"{wid}.K_out")
            m_1 = _require_int(wit["m_1"], f"{wid}.m_1")
            m_2 = _require_int(wit["m_2"], f"{wid}.m_2")
            r_bundle = _require_int(wit["r_bundle"], f"{wid}.r_bundle")
            if s < 2 or s % 2 != 0 or s > 12:
                raise ValueError(f"{wid}: invalid hermitian_ag s={s}")
            r_h = 1 << (s // 2)
            if N % r_h != 0 or not (1 <= N // r_h <= r_h * r_h):
                raise ValueError(f"{wid}: N={N} not a valid fiber multiple of {r_h}")
            g = r_h * (r_h - 1) // 2
            if not (2 * g - 1 <= m_2 <= m_1 <= N - 1):
                raise ValueError(f"{wid}: invalid (m_1, m_2)=({m_1}, {m_2}) for g={g}, N={N}")
            if K_out < 1 or m_1 + m_2 - N - 2 * g + 2 != K_out:
                raise ValueError(f"{wid}: K_out mismatch for Hermitian AG CSS code")
            D_out = N - m_1
            if D_out < 2:
                raise ValueError(f"{wid}: D_out={D_out} < 2")
        else:
            raise ValueError(f"{wid}: unsupported qmds_concat outer_kind={outer_kind!r}")

        if r_bundle < 1 or N % r_bundle != 0:
            raise ValueError(f"{wid}: invalid r_bundle={r_bundle} for N={N}")
        inner_cid = wit["inner_cell_id"]
        iq, in_n, in_k, in_d, in_pt, _ = _verify_parent_cell(inner_cid, available_cells, f"{wid}.inner")
        if iq != 2 or in_k != r_bundle * s or in_n <= in_k or in_d < 2:
            raise ValueError(f"{wid}: incompatible inner cell {inner_cid}")
        blocks = N // r_bundle
        d_blk = (D_out + r_bundle - 1) // r_bundle
        if n != blocks * in_n or k != K_out * s or d > d_blk * in_d:
            raise ValueError(f"{wid}: qmds_concat derived parameter violation")
        pt_claim = _require_int(wit["pure_to"], f"{wid}.pure_to")
        mode_claim = wit["mode"]
        if mode_claim != "degenerate":
            raise ValueError(f"{wid}: qmds_concat must have mode='degenerate'")
        pt_max = min(in_pt, d_blk * in_d, d)
        if not (1 <= pt_claim <= pt_max):
            raise ValueError(f"{wid}: pure_to={pt_claim} > {pt_max}")
        return {
            "q": 2, "n": n, "k": k, "d": d, "pure_to": pt_claim, "mode": "degenerate",
            "family": "fq_linear_stabilizer", "parents": [inner_cid],
        }

    # --- 2A. Hermitian Constacyclic (q = 2, r in {1, 3}, optional extended) ---
    if kind == "cyclic_vlw_hermitian":
        exp_keys = {"id", "kind", "stage", "q", "n", "k", "d", "pure", "n_cyc", "r", "extended", "Z", "cert"}
        if set(wit.keys()) != exp_keys:
            raise ValueError(f"{wid}: keys mismatch {sorted(wit.keys())}")
        pure = _require_bool(wit["pure"], f"{wid}.pure")
        n_cyc = _require_int(wit["n_cyc"], f"{wid}.n_cyc")
        r_tw = _require_int(wit["r"], f"{wid}.r")
        extended = _require_bool(wit["extended"], f"{wid}.extended")
        if not pure or n_cyc < 3 or n_cyc % 2 == 0 or r_tw not in (1, 3):
            raise ValueError(f"{wid}: invalid header/twist")
        if extended:
            if r_tw != 1 or n != n_cyc + 1:
                raise ValueError(f"{wid}: extended Hermitian requires r=1, n=n_cyc+1")
        elif n != n_cyc:
            raise ValueError(f"{wid}: n != n_cyc")
        n_mod = r_tw * n_cyc
        Z = _validate_defining_set(wit["Z"], f"{wid}.Z", modulus=n_mod, mult=4, residue_mod=(r_tw, 1 % r_tw))
        if extended and 0 in Z:
            raise ValueError(f"{wid}: extended Hermitian requires 0 not in Z")
        if Z & {(-2 * z) % n_mod for z in Z}:
            raise ValueError(f"{wid}: Hermitian dual containment violated")
        exp_k = (n_cyc - 1 - 2 * len(Z)) if extended else (n_cyc - 2 * len(Z))
        if exp_k < 0 or k != exp_k:
            raise ValueError(f"{wid}: k={k} != {exp_k}")
        d_cert = verify_distance_cert(wit["cert"], f"{wid}.cert", zeros=Z, n_len=n_cyc, mult=4, step=r_tw)
        if d > d_cert:
            raise ValueError(f"{wid}: d={d} > certified {d_cert}")
        return {"q": 2, "n": n, "k": k, "d": d, "pure_to": d, "mode": "pure", "family": "fq2_hermitian", "parents": []}

    # --- 2B. Symmetric / Asymmetric / Extended Binary CSS Cyclic ---
    if kind == "cyclic_vlw_css":
        exp_keys = {"id", "kind", "stage", "q", "n", "k", "d", "pure", "n_cyc", "extended", "Z_1", "Z_2", "cert1", "cert2"}
        if set(wit.keys()) != exp_keys:
            raise ValueError(f"{wid}: keys mismatch {sorted(wit.keys())}")
        pure = _require_bool(wit["pure"], f"{wid}.pure")
        n_cyc = _require_int(wit["n_cyc"], f"{wid}.n_cyc")
        extended = _require_bool(wit["extended"], f"{wid}.extended")
        if not pure or n_cyc < 3 or n_cyc % 2 == 0 or n != n_cyc + (1 if extended else 0):
            raise ValueError(f"{wid}: invalid n_cyc/extended")
        Z1 = _validate_defining_set(wit["Z_1"], f"{wid}.Z_1", modulus=n_cyc, mult=2)
        Z2 = _validate_defining_set(wit["Z_2"], f"{wid}.Z_2", modulus=n_cyc, mult=2)
        if extended and (0 in Z1 or 0 in Z2):
            raise ValueError(f"{wid}: extended CSS requires 0 not in Z_1, Z_2")
        if Z1 & {(-z) % n_cyc for z in Z2}:
            raise ValueError(f"{wid}: CSS orthogonality violated")
        exp_k = n_cyc - len(Z1) - len(Z2) - (1 if extended else 0)
        if exp_k < 0 or k != exp_k:
            raise ValueError(f"{wid}: k={k} != {exp_k}")
        d1 = verify_distance_cert(wit["cert1"], f"{wid}.cert1", zeros=Z1, n_len=n_cyc, mult=2, step=1)
        d2 = verify_distance_cert(wit["cert2"], f"{wid}.cert2", zeros=Z2, n_len=n_cyc, mult=2, step=1)
        if extended:
            d1 += d1 & 1
            d2 += d2 & 1
        if d > min(d1, d2):
            raise ValueError(f"{wid}: d={d} > {min(d1, d2)}")
        return {"q": 2, "n": n, "k": k, "d": d, "pure_to": d, "mode": "pure", "family": "css", "parents": []}

    # --- 2C. Binary Steane Enlargement (Cyclic & Extended Cyclic) ---
    if kind == "steane_vlw_css":
        exp_keys = {"id", "kind", "stage", "q", "n", "k", "d", "pure", "n_cyc", "extended", "Z_2", "Z_1", "cert2", "cert1"}
        if set(wit.keys()) != exp_keys:
            raise ValueError(f"{wid}: keys mismatch {sorted(wit.keys())}")
        pure = _require_bool(wit["pure"], f"{wid}.pure")
        n_cyc = _require_int(wit["n_cyc"], f"{wid}.n_cyc")
        extended = _require_bool(wit["extended"], f"{wid}.extended")
        if not pure or n_cyc < 3 or n_cyc % 2 == 0 or n != n_cyc + (1 if extended else 0):
            raise ValueError(f"{wid}: invalid steane_vlw_css params")
        Z2 = _validate_defining_set(wit["Z_2"], f"{wid}.Z_2", modulus=n_cyc, mult=2)
        Z1 = _validate_defining_set(wit["Z_1"], f"{wid}.Z_1", modulus=n_cyc, mult=2)
        if not (Z1 < Z2) or len(Z2) - len(Z1) < 2:
            raise ValueError(f"{wid}: Steane enlargement requires Z_1 < Z_2 and |Z_2|-|Z_1| >= 2")
        if extended and 0 in Z2:
            raise ValueError(f"{wid}: extended Steane requires 0 not in Z_2")
        if Z2 & {(-z) % n_cyc for z in Z2}:
            raise ValueError(f"{wid}: Z_2 violates Euclidean dual containment")
        exp_k = n_cyc - len(Z1) - len(Z2) - (1 if extended else 0)
        if exp_k < 0 or k != exp_k:
            raise ValueError(f"{wid}: k={k} != {exp_k}")
        d2 = verify_distance_cert(wit["cert2"], f"{wid}.cert2", zeros=Z2, n_len=n_cyc, mult=2, step=1)
        d1 = verify_distance_cert(wit["cert1"], f"{wid}.cert1", zeros=Z1, n_len=n_cyc, mult=2, step=1)
        if extended:
            d2 += d2 & 1
            d1 += d1 & 1
        d_bound = min(d2, (3 * d1 + 1) // 2)
        if d > d_bound:
            raise ValueError(f"{wid}: d={d} > Steane bound {d_bound}")
        return {"q": 2, "n": n, "k": k, "d": d, "pure_to": d, "mode": "pure", "family": "fq_linear_stabilizer", "parents": []}

    # --- 2D. Prime Quadratic Residue Square-Root & Doubly-Even Gleason Bound ---
    if kind == "qr_gleason_binary":
        exp_keys = {"id", "kind", "stage", "q", "n", "k", "d", "pure", "submode", "p_prime", "extended"}
        if set(wit.keys()) != exp_keys:
            raise ValueError(f"{wid}: keys mismatch {sorted(wit.keys())}")
        pure = _require_bool(wit["pure"], f"{wid}.pure")
        sub = wit["submode"]
        p_pr = _require_int(wit["p_prime"], f"{wid}.p_prime")
        extended = _require_bool(wit["extended"], f"{wid}.extended")
        if not pure or not _is_prime(p_pr):
            raise ValueError(f"{wid}: p_prime={p_pr} must be prime and pure=true")
        exp_n = p_pr + (1 if extended else 0)
        exp_k = 0 if extended else 1
        if n != exp_n or k != exp_k:
            raise ValueError(f"{wid}: (n,k) mismatch for QR prime {p_pr}")
        if sub == "binary_qr":
            if p_pr % 8 != 7:
                raise ValueError(f"{wid}: binary_qr requires p == 7 (mod 8), got {p_pr}")
            # Square-root bound d^2 - d + 1 >= p AND doubly-even extended Q_hat => d == 3 (mod 4)
            d_min = 3
            while d_min * d_min - d_min + 1 < p_pr:
                d_min += 4
            d_bound = d_min + (1 if extended else 0)
            if d > d_bound:
                raise ValueError(f"{wid}: d={d} > binary QR bound {d_bound}")
            return {"q": 2, "n": n, "k": k, "d": d, "pure_to": d, "mode": "pure", "family": "css", "parents": []}
        if sub == "hermitian_qr":
            if p_pr % 8 != 5:
                raise ValueError(f"{wid}: hermitian_qr requires p == 5 (mod 8), got {p_pr}")
            d_min = math.isqrt(p_pr)
            if d_min * d_min < p_pr:
                d_min += 1
            if d > d_min:
                raise ValueError(f"{wid}: d={d} > Hermitian QR square-root bound {d_min}")
            return {"q": 2, "n": n, "k": k, "d": d, "pure_to": d, "mode": "pure", "family": "fq2_hermitian", "parents": []}
        raise ValueError(f"{wid}: unsupported qr_gleason_binary submode {sub!r}")

    # --- 3A. Generalized Non-SO Hermitian Plotkin ---
    if kind == "plotkin_hermitian_general":
        exp_keys = {"id", "kind", "stage", "q", "n", "k", "d", "pure", "n_base", "r", "Z_1", "Z_2", "cert1", "cert2"}
        if set(wit.keys()) != exp_keys:
            raise ValueError(f"{wid}: keys mismatch {sorted(wit.keys())}")
        pure = _require_bool(wit["pure"], f"{wid}.pure")
        n_base = _require_int(wit["n_base"], f"{wid}.n_base")
        r_tw = _require_int(wit["r"], f"{wid}.r")
        if not pure or n_base < 3 or n_base % 2 == 0 or n != 2 * n_base or r_tw not in (1, 3):
            raise ValueError(f"{wid}: invalid plotkin_hermitian_general params")
        n_mod = r_tw * n_base
        Z1 = _validate_defining_set(wit["Z_1"], f"{wid}.Z_1", modulus=n_mod, mult=4, residue_mod=(r_tw, 1 % r_tw))
        Z2 = _validate_defining_set(wit["Z_2"], f"{wid}.Z_2", modulus=n_mod, mult=4, residue_mod=(r_tw, 1 % r_tw))
        if not (Z1 <= Z2):
            raise ValueError(f"{wid}: require Z_1 <= Z_2")
        if Z2 & {(-2 * z) % n_mod for z in Z1}:
            raise ValueError(f"{wid}: Hermitian Plotkin orthogonality Z_2 cap (-2*Z_1) == empty violated")
        exp_k = 2 * n_base - 2 * len(Z1) - 2 * len(Z2)
        if exp_k < 0 or k != exp_k:
            raise ValueError(f"{wid}: k={k} != {exp_k}")
        d1 = verify_distance_cert(wit["cert1"], f"{wid}.cert1", zeros=Z1, n_len=n_base, mult=4, step=r_tw)
        d2 = verify_distance_cert(wit["cert2"], f"{wid}.cert2", zeros=Z2, n_len=n_base, mult=4, step=r_tw)
        if d > min(2 * d1, d2):
            raise ValueError(f"{wid}: d={d} > min(2*d1, d2)={min(2 * d1, d2)}")
        return {"q": 2, "n": n, "k": k, "d": d, "pure_to": d, "mode": "pure", "family": "fq2_hermitian", "parents": []}

    # --- 3B. Generalized Asymmetric / Extended CSS Plotkin ---
    if kind == "plotkin_css_general":
        exp_keys = {
            "id", "kind", "stage", "q", "n", "k", "d", "pure",
            "n_base", "extended", "Z_c1", "Z_c2", "Z_d1", "Z_d2",
            "cert_c1", "cert_c2", "cert_d1", "cert_d2",
        }
        if set(wit.keys()) != exp_keys:
            raise ValueError(f"{wid}: keys mismatch {sorted(wit.keys())}")
        pure = _require_bool(wit["pure"], f"{wid}.pure")
        n_base = _require_int(wit["n_base"], f"{wid}.n_base")
        extended = _require_bool(wit["extended"], f"{wid}.extended")
        if not pure or n_base < 3 or n_base % 2 == 0 or n != 2 * (n_base + (1 if extended else 0)):
            raise ValueError(f"{wid}: invalid plotkin_css_general params")
        Zc1 = _validate_defining_set(wit["Z_c1"], f"{wid}.Z_c1", modulus=n_base, mult=2)
        Zc2 = _validate_defining_set(wit["Z_c2"], f"{wid}.Z_c2", modulus=n_base, mult=2)
        Zd1 = _validate_defining_set(wit["Z_d1"], f"{wid}.Z_d1", modulus=n_base, mult=2)
        Zd2 = _validate_defining_set(wit["Z_d2"], f"{wid}.Z_d2", modulus=n_base, mult=2)
        if extended and (0 in Zc1 or 0 in Zc2 or 0 in Zd1 or 0 in Zd2):
            raise ValueError(f"{wid}: extended CSS Plotkin requires 0 not in defining sets")
        neg_Zc1 = {(-z) % n_base for z in Zc1}
        neg_Zc2 = {(-z) % n_base for z in Zc2}
        if (Zd1 & neg_Zc1) or (Zd1 & neg_Zc2) or (Zd2 & neg_Zc1):
            raise ValueError(f"{wid}: CSS Plotkin orthogonality violated")
        exp_k = (2 * n_base - 2 if extended else 2 * n_base) - len(Zc1) - len(Zc2) - len(Zd1) - len(Zd2)
        if exp_k < 0 or k != exp_k:
            raise ValueError(f"{wid}: k={k} != {exp_k}")
        dc1 = verify_distance_cert(wit["cert_c1"], f"{wid}.cert_c1", zeros=Zc1, n_len=n_base, mult=2, step=1)
        dc2 = verify_distance_cert(wit["cert_c2"], f"{wid}.cert_c2", zeros=Zc2, n_len=n_base, mult=2, step=1)
        dd1 = verify_distance_cert(wit["cert_d1"], f"{wid}.cert_d1", zeros=Zd1, n_len=n_base, mult=2, step=1)
        dd2 = verify_distance_cert(wit["cert_d2"], f"{wid}.cert_d2", zeros=Zd2, n_len=n_base, mult=2, step=1)
        if extended:
            dc1 += dc1 & 1
            dc2 += dc2 & 1
            dd1 += dd1 & 1
            dd2 += dd2 & 1
        d_bd = min(2 * dc1, dc2, 2 * dd1, dd2)
        if d > d_bd:
            raise ValueError(f"{wid}: d={d} > {d_bd}")
        return {"q": 2, "n": n, "k": k, "d": d, "pure_to": d, "mode": "pure", "family": "css", "parents": []}

    # --- 3C. Turyn / Cubic Plotkin (u+v+w | u+v | u+w), length 3 * n_base ---
    if kind == "turyn_cubic_plotkin":
        exp_keys = {
            "id", "kind", "stage", "q", "n", "k", "d", "pure",
            "submode", "n_base", "r", "Z_1", "Z_2", "Z_3", "cert1", "cert2", "cert3",
        }
        if set(wit.keys()) != exp_keys:
            raise ValueError(f"{wid}: keys mismatch {sorted(wit.keys())}")
        pure = _require_bool(wit["pure"], f"{wid}.pure")
        sub = wit["submode"]
        n_base = _require_int(wit["n_base"], f"{wid}.n_base")
        r_tw = _require_int(wit["r"], f"{wid}.r")
        if not pure or n_base < 3 or n_base % 2 == 0 or n != 3 * n_base:
            raise ValueError(f"{wid}: invalid turyn_cubic_plotkin params")
        if sub == "hermitian":
            if r_tw not in (1, 3):
                raise ValueError(f"{wid}: hermitian Turyn requires r in {{1, 3}}")
            mult, dual_m = 4, -2
            fam = "fq2_hermitian"
        elif sub == "css":
            if r_tw != 1:
                raise ValueError(f"{wid}: css Turyn requires r == 1")
            mult, dual_m = 2, -1
            fam = "css"
        else:
            raise ValueError(f"{wid}: invalid turyn submode {sub!r}")
        n_mod = r_tw * n_base
        Z1 = _validate_defining_set(wit["Z_1"], f"{wid}.Z_1", modulus=n_mod, mult=mult, residue_mod=(r_tw, 1 % r_tw))
        Z2 = _validate_defining_set(wit["Z_2"], f"{wid}.Z_2", modulus=n_mod, mult=mult, residue_mod=(r_tw, 1 % r_tw))
        Z3 = _validate_defining_set(wit["Z_3"], f"{wid}.Z_3", modulus=n_mod, mult=mult, residue_mod=(r_tw, 1 % r_tw))
        # C_1 <= C_2 <= C_3  <==>  Z_3 <= Z_2 <= Z_1
        if not (Z3 <= Z2 <= Z1):
            raise ValueError(f"{wid}: require Z_3 <= Z_2 <= Z_1 (C_1 <= C_2 <= C_3)")
        # Dual containment P_3^perp = P_3(C_1^perp, C_3^perp, C_2^perp) <= P_3(C_1, C_2, C_3)
        # iff C_1^perp <= C_1 (Z_1 cap dual_m*Z_1 == empty) AND C_3^perp <= C_2 (Z_2 cap dual_m*Z_3 == empty)
        if Z1 & {(dual_m * z) % n_mod for z in Z1}:
            raise ValueError(f"{wid}: C_1 dual containment violated")
        if Z2 & {(dual_m * z) % n_mod for z in Z3}:
            raise ValueError(f"{wid}: C_3^perp <= C_2 violated")
        exp_k = 3 * n_base - 2 * (len(Z1) + len(Z2) + len(Z3))
        if exp_k < 0 or k != exp_k:
            raise ValueError(f"{wid}: k={k} != {exp_k}")
        d1 = verify_distance_cert(wit["cert1"], f"{wid}.cert1", zeros=Z1, n_len=n_base, mult=mult, step=r_tw)
        d2 = verify_distance_cert(wit["cert2"], f"{wid}.cert2", zeros=Z2, n_len=n_base, mult=mult, step=r_tw)
        d3 = verify_distance_cert(wit["cert3"], f"{wid}.cert3", zeros=Z3, n_len=n_base, mult=mult, step=r_tw)
        # Exact weight lower bound for (u+v+w | u+v | u+w), u in C_1, v in C_2, w in C_3, C_1<=C_2<=C_3:
        #   v=w=0, u!=0: 3*d1; w=0, v!=0 or v=w!=0: min(d1, 2*d2); v=0, w!=0: min(d1, 2*d3);
        #   v!=0, w!=0, v!=w: 2*wt >= d3 + d2 + d3 => wt >= ceil((d2 + 2*d3)/2).
        d_bd = min(d1, 2 * d3, (d2 + 2 * d3 + 1) // 2)
        if d > d_bd:
            raise ValueError(f"{wid}: d={d} > Turyn bound {d_bd}")
        return {"q": 2, "n": n, "k": k, "d": d, "pure_to": d, "mode": "pure", "family": fam, "parents": []}

    # --- 4A. Catalytic Construction X (Hermitian & CSS) ---
    if kind == "cx_lab_aux":
        sub = wit.get("submode")
        if sub == "hermitian":
            exp_keys = {
                "id", "kind", "stage", "submode", "q", "n", "k", "d", "pure_to", "mode",
                "n_0", "r", "Z_0", "cert0", "cert_clean", "aux_cell_id",
            }
            if set(wit.keys()) != exp_keys:
                raise ValueError(f"{wid}: keys mismatch {sorted(wit.keys())}")
            n_0 = _require_int(wit["n_0"], f"{wid}.n_0")
            r_tw = _require_int(wit["r"], f"{wid}.r")
            if n_0 < 3 or n_0 % 2 == 0 or r_tw not in (1, 3):
                raise ValueError(f"{wid}: invalid n_0/r")
            n_mod = r_tw * n_0
            Z_0 = _validate_defining_set(wit["Z_0"], f"{wid}.Z_0", modulus=n_mod, mult=4, residue_mod=(r_tw, 1 % r_tw))
            ov = Z_0 & {(-2 * z) % n_mod for z in Z_0}
            e = len(ov)
            if e < 1:
                raise ValueError(f"{wid}: require defect e >= 1")
            d0 = verify_distance_cert(wit["cert0"], f"{wid}.cert0", zeros=Z_0, n_len=n_0, mult=4, step=r_tw)
            Z_clean = Z_0 - ov
            if not Z_clean:
                if wit["cert_clean"] is not None:
                    raise ValueError(f"{wid}: cert_clean must be null when Z_clean is empty")
                d_clean = 1
            else:
                d_clean = verify_distance_cert(wit["cert_clean"], f"{wid}.cert_clean", zeros=Z_clean, n_len=n_0, mult=4, step=r_tw)
            exp_k = n_0 - 2 * len(Z_0) + e
        elif sub == "css":
            exp_keys = {
                "id", "kind", "stage", "submode", "q", "n", "k", "d", "pure_to", "mode",
                "n_0", "Z_1", "Z_2", "cert1", "cert2", "cert1_clean", "cert2_clean", "aux_cell_id",
            }
            if set(wit.keys()) != exp_keys:
                raise ValueError(f"{wid}: keys mismatch {sorted(wit.keys())}")
            n_0 = _require_int(wit["n_0"], f"{wid}.n_0")
            if n_0 < 3 or n_0 % 2 == 0:
                raise ValueError(f"{wid}: invalid n_0")
            Z1 = _validate_defining_set(wit["Z_1"], f"{wid}.Z_1", modulus=n_0, mult=2)
            Z2 = _validate_defining_set(wit["Z_2"], f"{wid}.Z_2", modulus=n_0, mult=2)
            neg_Z2 = {(-z) % n_0 for z in Z2}
            neg_Z1 = {(-z) % n_0 for z in Z1}
            ov1 = Z1 & neg_Z2
            e = len(ov1)
            if e < 1:
                raise ValueError(f"{wid}: require defect e >= 1")
            d0 = min(
                verify_distance_cert(wit["cert1"], f"{wid}.cert1", zeros=Z1, n_len=n_0, mult=2, step=1),
                verify_distance_cert(wit["cert2"], f"{wid}.cert2", zeros=Z2, n_len=n_0, mult=2, step=1),
            )
            Z1c, Z2c = Z1 - neg_Z2, Z2 - neg_Z1
            d1c = 1 if not Z1c else verify_distance_cert(wit["cert1_clean"], f"{wid}.cert1_clean", zeros=Z1c, n_len=n_0, mult=2, step=1)
            if not Z1c and wit["cert1_clean"] is not None:
                raise ValueError(f"{wid}: cert1_clean must be null")
            d2c = 1 if not Z2c else verify_distance_cert(wit["cert2_clean"], f"{wid}.cert2_clean", zeros=Z2c, n_len=n_0, mult=2, step=1)
            if not Z2c and wit["cert2_clean"] is not None:
                raise ValueError(f"{wid}: cert2_clean must be null")
            d_clean = min(d1c, d2c)
            exp_k = n_0 - len(Z1) - len(Z2) + e
        else:
            raise ValueError(f"{wid}: unsupported cx_lab_aux submode {sub!r}")

        aux_id = wit["aux_cell_id"]
        pt_claim = _require_int(wit["pure_to"], f"{wid}.pure_to")
        mode_claim = wit["mode"]
        if aux_id == "identity":
            if n != n_0 + e or exp_k < 0 or k != exp_k or d > min(d0, d_clean + 1):
                raise ValueError(f"{wid}: identity CX mismatch")
            if mode_claim != "pure" or pt_claim != d:
                raise ValueError(f"{wid}: identity CX must be pure with pure_to == d")
            return {"q": 2, "n": n, "k": k, "d": d, "pure_to": d, "mode": "pure", "family": "fq_linear_stabilizer", "parents": []}

        aq, na, ka, da, _, _ = _verify_parent_cell(aux_id, available_cells, f"{wid}.aux")
        if aq != 2 or ka < e:
            raise ValueError(f"{wid}: aux {aux_id} incompatible (aq={aq}, ka={ka}, e={e})")
        if n != n_0 + na or exp_k < 1 or k != exp_k:
            raise ValueError(f"{wid}: non-identity CX requires k >= 1 and n == n_0 + n_a")
        if mode_claim != "degenerate" or pt_claim != 1:
            raise ValueError(f"{wid}: non-identity CX must have mode='degenerate', pure_to=1")
        if d > min(d0, d_clean + da):
            raise ValueError(f"{wid}: d={d} > min(d0={d0}, d_clean+da={d_clean + da})")
        return {
            "q": 2, "n": n, "k": k, "d": d, "pure_to": 1, "mode": "degenerate",
            "family": "fq_linear_stabilizer", "parents": [aux_id],
        }

    # --- 4B. Two-Auxiliary Construction X4 (Hermitian) ---
    if kind == "cx4_lab_aux":
        if wit.get("submode") != "hermitian":
            raise ValueError(f"{wid}: unsupported cx4_lab_aux submode {wit.get('submode')!r}")
        exp_keys = {
            "id", "kind", "stage", "submode", "q", "n", "k", "d", "pure_to", "mode",
            "n_0", "r", "Z_0", "E_1", "cert0", "cert1", "cert2", "cert_clean",
            "aux1_cell_id", "aux2_cell_id",
        }
        if set(wit.keys()) != exp_keys:
            raise ValueError(f"{wid}: keys mismatch {sorted(wit.keys())}")
        n_0 = _require_int(wit["n_0"], f"{wid}.n_0")
        r_tw = _require_int(wit["r"], f"{wid}.r")
        if n_0 < 3 or n_0 % 2 == 0 or r_tw not in (1, 3):
            raise ValueError(f"{wid}: invalid n_0/r")
        n_mod = r_tw * n_0
        Z_0 = _validate_defining_set(wit["Z_0"], f"{wid}.Z_0", modulus=n_mod, mult=4, residue_mod=(r_tw, 1 % r_tw))
        ov = Z_0 & {(-2 * z) % n_mod for z in Z_0}
        E_1 = _validate_defining_set(wit["E_1"], f"{wid}.E_1", modulus=n_mod, mult=4, residue_mod=(r_tw, 1 % r_tw))
        if not E_1 or not (E_1 < ov):
            raise ValueError(f"{wid}: E_1 must be a non-empty proper subset of overlap")
        if {(-2 * z) % n_mod for z in E_1} != E_1:
            raise ValueError(f"{wid}: E_1 must be closed under -2 mod {n_mod}")
        E_2 = ov - E_1
        e1, e2 = len(E_1), len(E_2)
        exp_k = n_0 - 2 * len(Z_0) + e1 + e2
        if exp_k < 1 or k != exp_k:
            raise ValueError(f"{wid}: X4 requires k={exp_k} >= 1")
        d0 = verify_distance_cert(wit["cert0"], f"{wid}.cert0", zeros=Z_0, n_len=n_0, mult=4, step=r_tw)
        Z_1, Z_2, Z_clean = Z_0 - E_1, Z_0 - E_2, Z_0 - ov
        d1 = 1 if not Z_1 else verify_distance_cert(wit["cert1"], f"{wid}.cert1", zeros=Z_1, n_len=n_0, mult=4, step=r_tw)
        if not Z_1 and wit["cert1"] is not None:
            raise ValueError(f"{wid}: cert1 must be null")
        d2 = 1 if not Z_2 else verify_distance_cert(wit["cert2"], f"{wid}.cert2", zeros=Z_2, n_len=n_0, mult=4, step=r_tw)
        if not Z_2 and wit["cert2"] is not None:
            raise ValueError(f"{wid}: cert2 must be null")
        d_clean = 1 if not Z_clean else verify_distance_cert(wit["cert_clean"], f"{wid}.cert_clean", zeros=Z_clean, n_len=n_0, mult=4, step=r_tw)
        if not Z_clean and wit["cert_clean"] is not None:
            raise ValueError(f"{wid}: cert_clean must be null")

        parents: list[str] = []

        def resolve_aux(aux_id: Any, e_req: int, tag: str) -> tuple[int, int]:
            if aux_id == "identity":
                return e_req, 1
            aq, na, ka, da, _, _ = _verify_parent_cell(aux_id, available_cells, f"{wid}.{tag}")
            if aq != 2 or ka < e_req:
                raise ValueError(f"{wid}.{tag}: aux {aux_id} incompatible")
            parents.append(aux_id)
            return na, da

        na1, da1 = resolve_aux(wit["aux1_cell_id"], e1, "aux1")
        na2, da2 = resolve_aux(wit["aux2_cell_id"], e2, "aux2")
        if n != n_0 + na1 + na2:
            raise ValueError(f"{wid}: n mismatch")
        d_bound = min(d0, d1 + da1, d2 + da2, d_clean + da1 + da2)
        if d > d_bound:
            raise ValueError(f"{wid}: d={d} > X4 bound {d_bound}")
        pt_claim = _require_int(wit["pure_to"], f"{wid}.pure_to")
        if wit["mode"] != "degenerate" or pt_claim != 1:
            raise ValueError(f"{wid}: cx4_lab_aux must have mode='degenerate', pure_to=1")
        return {
            "q": 2, "n": n, "k": k, "d": d, "pure_to": 1, "mode": "degenerate",
            "family": "fq_linear_stabilizer", "parents": parents,
        }

    # --- 5. Exact-Distance Double-Circulant Hermitian, Binary Cyclic CSS & Rains Puncture ---
    if kind == "exact_dc_hermitian":
        return _verify_exact_dc_hermitian(wit)
    if kind == "exact_css_cyclic":
        return _verify_exact_css_cyclic(wit)
    if kind == "rains_puncture_hermitian":
        return _verify_rains_puncture_hermitian(wit)

    raise ValueError(f"{wid}: unsupported witness kind {kind!r}")
