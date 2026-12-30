"""Exact stabilizer construction checks for w6 track3."""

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

FQ_LINEAR_FAMILIES: frozenset[str] = frozenset({
    "fq2_hermitian",
    "css",
    "graph_state",
    "fq_linear_stabilizer",
})

WITNESS_ID_RE = re.compile(r"^[a-z0-9][a-z0-9_-]{1,63}$")

HEX_RE = re.compile(r"^[0-9a-f]+$")

HT_CERT_KEYS: frozenset[str] = frozenset({"z0", "c1", "c2", "delta", "s"})

ROOS_CERT_KEYS: frozenset[str] = frozenset({"z0", "c1", "c2", "delta", "J"})

VLW_CERT_KEYS: frozenset[str] = frozenset({"kind", "target_d", "tree"})

MAX_ENUM_STATES = 2_000_000

MAX_VLW_NODES = 512

_POP16 = [bin(i).count("1") for i in range(65536)]

_F4_MUL = ((0, 0, 0, 0), (0, 1, 2, 3), (0, 2, 3, 1), (0, 3, 1, 2))

_F4_INV = (0, 1, 3, 2)

_F4_CONJ = (0, 1, 3, 2)

_GP_CACHE: dict[tuple[int, frozenset[int]], int] = {}

_IRRED_F2_CACHE: dict[int, int] = {}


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


def _f2_poly_mul(a: int, b: int) -> int:
    res = 0
    while b:
        if b & 1:
            res ^= a
        a <<= 1
        b >>= 1
    return res


def _f2_poly_mod(dividend: int, divisor: int) -> int:
    if divisor == 0:
        raise ValueError("Division by zero polynomial over F_2")
    deg_d = divisor.bit_length() - 1
    rem = dividend
    while rem:
        deg_r = rem.bit_length() - 1
        if deg_r < deg_d:
            break
        rem ^= divisor << (deg_r - deg_d)
    return rem


def _f2_poly_gcd(a: int, b: int) -> int:
    while b:
        a, b = b, _f2_poly_mod(a, b)
    return a


def _f2m_mul(a: int, b: int, irred: int, m: int) -> int:
    res = 0
    hi = 1 << m
    while b:
        if b & 1:
            res ^= a
        a <<= 1
        if a & hi:
            a ^= irred
        b >>= 1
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


def _is_irred_f2(poly: int, m: int) -> bool:
    if poly.bit_length() - 1 != m or not (poly & 1):
        return False
    # Check x^(2^m) == x mod poly and gcd(x^(2^(m/p)) + x, poly) == 1 for prime p | m
    def x_pow_2k_mod(k: int) -> int:
        cur = 2  # x
        for _ in range(k):
            cur = _f2m_mul(cur, cur, poly, m)
        return cur

    if x_pow_2k_mod(m) != 2:
        return False
    rem = m
    d = 2
    while d * d <= rem:
        if rem % d == 0:
            if _f2_poly_gcd(x_pow_2k_mod(m // d) ^ 2, poly) != 1:
                return False
            while rem % d == 0:
                rem //= d
        d += 1
    if rem > 1:
        if _f2_poly_gcd(x_pow_2k_mod(m // rem) ^ 2, poly) != 1:
            return False
    return True


def _first_irred_f2(m: int) -> int:
    cached = _IRRED_F2_CACHE.get(m)
    if cached is not None:
        return cached
    if m == 1:
        _IRRED_F2_CACHE[1] = 0b11
        return 0b11
    lo = (1 << m) | 1
    hi = 1 << (m + 1)
    for cand in range(lo, hi, 2):
        if _is_irred_f2(cand, m):
            _IRRED_F2_CACHE[m] = cand
            return cand
    raise ValueError(f"No irreducible polynomial found of degree {m}")


def _primitive_element_f2m(irred: int, m: int) -> int:
    order = (1 << m) - 1
    # Prime divisors of order
    pdivs: list[int] = []
    rem = order
    d = 2
    while d * d <= rem:
        if rem % d == 0:
            pdivs.append(d)
            while rem % d == 0:
                rem //= d
        d += 1
    if rem > 1:
        pdivs.append(rem)
    for g in range(2, 1 << m):
        if all(_f2m_pow(g, order // pd, irred, m) != 1 for pd in pdivs):
            return g
    raise ValueError(f"No primitive element found for F_{{2^{m}}}")


def _f2_binary_cyclic_generator_from_z(zset: set[int], n_cyc: int) -> int:
    """Compute exact binary cyclic generator polynomial g(x) in F_2[x] for defining set zset."""
    if not zset:
        return 1
    # Find smallest m >= 1 such that n_cyc | (2^m - 1)
    m = 1
    rem = 2 % n_cyc
    while rem != 1:
        rem = (rem * 2) % n_cyc
        m += 1
        if m > 30:
            raise ValueError(f"Order of 2 mod {n_cyc} exceeds cap 30")
    irred = _first_irred_f2(m)
    prim = _primitive_element_f2m(irred, m)
    alpha = _f2m_pow(prim, ((1 << m) - 1) // n_cyc, irred, m)

    # Multiply minimal polynomials of alpha^rep for each 2-cyclotomic coset in zset
    seen: set[int] = set()
    g_poly = 1
    for z in sorted(zset):
        if z in seen:
            continue
        coset: list[int] = []
        cur = z
        while cur not in seen:
            seen.add(cur)
            coset.append(cur)
            cur = (cur * 2) % n_cyc
        # Build prod_{e in coset} (x + alpha^e) over F_{2^m}[x]; result has coefficients in {0, 1}!
        coeffs = [1]  # low-to-high
        for e in coset:
            root = _f2m_pow(alpha, e, irred, m)
            nxt = [0] * (len(coeffs) + 1)
            for idx, c in enumerate(coeffs):
                nxt[idx] ^= _f2m_mul(c, root, irred, m)
                nxt[idx + 1] ^= c
            coeffs = nxt
        min_poly = 0
        for idx, c in enumerate(coeffs):
            if c not in (0, 1):
                raise ValueError(f"Minimal polynomial over F_2 failed integrality check: coeff={c}")
            if c:
                min_poly |= 1 << idx
        g_poly = _f2_poly_mul(g_poly, min_poly)
    if g_poly.bit_length() - 1 != len(zset):
        raise ValueError(f"Generator polynomial degree {g_poly.bit_length() - 1} != |Z|={len(zset)}")
    return g_poly


def _f2_rref_rows(rows: list[int], n_cols: int) -> tuple[list[int], list[int]]:
    mat = list(rows)
    nr = len(mat)
    pivs: list[int] = []
    r = 0
    for c in range(n_cols):
        bit = 1 << c
        piv = -1
        for i in range(r, nr):
            if mat[i] & bit:
                piv = i
                break
        if piv < 0:
            continue
        if piv != r:
            mat[r], mat[piv] = mat[piv], mat[r]
        prow = mat[r]
        for i in range(nr):
            if i != r and (mat[i] & bit):
                mat[i] ^= prow
        pivs.append(c)
        r += 1
        if r == nr:
            break
    return mat[:r], pivs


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


def _f2_symplectic_ip(u: list[int], v: list[int]) -> int:
    half = len(u) // 2
    s = 0
    for i in range(half):
        s ^= (u[i] & v[half + i]) ^ (u[half + i] & v[i])
    return s & 1


def _exact_min_wt_coset_diff_f2(
    base_rows: list[list[int]],
    extra_rows: list[list[int]],
    n_in: int,
) -> int:
    nb = len(base_rows)
    ne = len(extra_rows)
    if ne == 0:
        raise ValueError("extra_rows must be non-empty")
    two_n = 2 * n_in
    if nb == 0 and ne == two_n:
        masks = []
        for row in extra_rows:
            m = 0
            for i, b in enumerate(row):
                if b:
                    m |= 1 << i
            masks.append(m)
        if len(_f2_rref_rows(masks, two_n)[0]) == two_n:
            return 1
    if (1 << (nb + ne)) > MAX_ENUM_STATES:
        raise ValueError(f"Chain enumeration size 2^{nb + ne} exceeds cap {MAX_ENUM_STATES}")

    def to_pair(v: list[int]) -> tuple[int, int]:
        hx = 0
        hz = 0
        for idx in range(n_in):
            if v[idx]:
                hx |= 1 << idx
            if v[n_in + idx]:
                hz |= 1 << idx
        return hx, hz

    base_span = [(0, 0)]
    for bx, bz in (to_pair(v) for v in base_rows):
        base_span += [(x ^ bx, z ^ bz) for x, z in base_span]
    extra_span = [(0, 0)]
    for ex, ez in (to_pair(v) for v in extra_rows):
        extra_span += [(x ^ ex, z ^ ez) for x, z in extra_span]
    extra_span = extra_span[1:]
    best = n_in + 1
    for ex, ez in extra_span:
        for bx, bz in base_span:
            w = _popcount((ex ^ bx) | (ez ^ bz))
            if w < best:
                best = w
    return best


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


def _cyclotomic_coset(rep: int, modulus: int, mult: int) -> frozenset[int]:
    c: set[int] = set()
    cur = rep % modulus
    while cur not in c:
        c.add(cur)
        cur = (cur * mult) % modulus
    return frozenset(c)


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


def _verify_vlw_cert(
    cert: Any,
    name: str,
    *,
    zeros: set[int],
    n_len: int,
    mult: int,
    step: int = 1,
) -> int:
    if not isinstance(cert, dict) or set(cert.keys()) != VLW_CERT_KEYS or cert.get("kind") != "vlw":
        raise ValueError(f"{name}: malformed vLW certificate")
    if step > 1 and mult % step != 1 % step:
        raise ValueError(f"{name}: mult={mult} incompatible with step={step}")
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
            if set(node.keys()) != {"t"} or len(z_in) != n_len:
                raise ValueError(f"{name}: invalid 'full' leaf")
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
                if not isinstance(raw_op, list) or len(raw_op) not in (2, 3):
                    raise ValueError(f"{name}.ops[{step_idx}]: expected [s, b] or [s, b, f_pow]")
                s = _require_int(raw_op[0], f"{name}.ops[{step_idx}][0]")
                b = _require_int(raw_op[1], f"{name}.ops[{step_idx}][1]")
                f_pow = 0 if len(raw_op) == 2 else _require_int(raw_op[2], f"{name}.ops[{step_idx}][2]")
                if not (0 <= s < n_len) or not (0 <= b < n_mod) or b % step != 1 % step:
                    raise ValueError(f"{name}.ops[{step_idx}]: invalid s={s} or b={b}")
                if not (0 <= f_pow < n_mod):
                    raise ValueError(f"{name}.ops[{step_idx}]: invalid f_pow={f_pow}")
                f_scale = pow(mult, f_pow, n_mod) if f_pow else 1
                diff = (s * step) % n_mod
                shifted = {(a * f_scale + diff) % n_mod for a in A}
                if len(shifted) != len(A):
                    raise ValueError(f"{name}.ops[{step_idx}]: Frobenius map collapsed independent set")
                if not (shifted <= z_in) or b not in z_out or b in shifted:
                    raise ValueError(f"{name}.ops[{step_idx}]: vLW shift-extension invariant violated")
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
) -> int:
    if isinstance(cert, dict) and cert.get("kind") == "vlw":
        return _verify_vlw_cert(cert, name, zeros=zeros, n_len=n_len, mult=mult, step=step)
    return _verify_ht_roos_cert(cert, name, zeros=zeros, n_len=n_len, step=step)


def mceliece_weight_divisor_binary(zeros: set[int], n_cyc: int) -> int:
    """Exact McEliece (1972) binary cyclic weight divisor 2^(ell - 1) for odd n_cyc.

    ell is the smallest positive integer such that ell (not necessarily distinct)
    nonzeros in N_C = Z_{n_cyc} \\ zeros sum to 0 mod n_cyc.
    """
    if n_cyc < 3 or n_cyc % 2 == 0:
        raise ValueError(f"McEliece divisibility requires odd n_cyc >= 3, got {n_cyc}")
    nc = [x for x in range(n_cyc) if x not in zeros]
    if not nc:
        return n_cyc
    nc_set = set(nc)
    if 0 in nc_set:
        return 1
    # ell = 2?
    cur_sums: set[int] = set()
    for a in nc:
        for b in nc:
            v = (a + b) % n_cyc
            if v == 0:
                return 2
            cur_sums.add(v)
    # Iterative sumset: cur_sums holds (ell - 1)-sums before each step, producing ell-sums
    for ell in range(3, 6):
        nxt_sums: set[int] = set()
        for s in cur_sums:
            for a in nc:
                v = (s + a) % n_cyc
                if v == 0:
                    return 1 << (ell - 1)
                nxt_sums.add(v)
        cur_sums = nxt_sums
    return 16


def verify_gqcc_inner_chain(chain: Any) -> dict[str, Any]:
    if not isinstance(chain, dict):
        raise ValueError("GQCC chain must be a JSON object")
    cid = chain.get("chain_id")
    if not isinstance(cid, str) or not WITNESS_ID_RE.fullmatch(cid):
        raise ValueError(f"Invalid chain_id: {cid!r}")
    ctype = chain.get("chain_type")
    q = _require_int(chain.get("q"), f"{cid}.q")
    n_in = _require_int(chain.get("n_in"), f"{cid}.n_in")
    if q != 2 or n_in < 2:
        raise ValueError(f"{cid}: expected q=2 and n_in >= 2")

    if ctype == "symplectic_matrix":
        exp_keys = {"chain_id", "chain_type", "q", "n_in", "S0", "V_blocks", "deltas", "ds", "has_s0"}
        if set(chain.keys()) != exp_keys:
            raise ValueError(f"{cid}: keys mismatch: {sorted(chain.keys())}")
        two_n = 2 * n_in
        raw_s0 = chain["S0"]
        raw_vb = chain["V_blocks"]
        if not isinstance(raw_s0, list) or not isinstance(raw_vb, list) or len(raw_vb) < 2:
            raise ValueError(f"{cid}: invalid S0 or V_blocks")

        def parse_vec(v: Any, name: str) -> list[int]:
            if not isinstance(v, list) or len(v) != two_n:
                raise ValueError(f"{name}: expected vector of length {two_n}")
            out = []
            for idx, x in enumerate(v):
                ix = _require_int(x, f"{name}[{idx}]")
                if ix not in (0, 1):
                    raise ValueError(f"{name}[{idx}]={ix} not in {{0, 1}}")
                out.append(ix)
            return out

        def vec_mask(v: list[int]) -> int:
            m = 0
            for idx, b in enumerate(v):
                if b:
                    m |= 1 << idx
            return m

        s0_rows = [parse_vec(row, f"{cid}.S0[{i}]") for i, row in enumerate(raw_s0)]
        if len(_f2_rref_rows([vec_mask(r) for r in s0_rows], two_n)[0]) != len(s0_rows):
            raise ValueError(f"{cid}: S0 rows not linearly independent")
        for i, a in enumerate(s0_rows):
            for b in s0_rows[i:]:
                if _f2_symplectic_ip(a, b) != 0:
                    raise ValueError(f"{cid}: S0 is not isotropic")

        v_blocks: list[list[tuple[list[int], list[int]]]] = []
        all_vecs: list[list[int]] = list(s0_rows)
        for bi, raw_blk in enumerate(raw_vb):
            if not isinstance(raw_blk, list) or not raw_blk:
                raise ValueError(f"{cid}.V_blocks[{bi}]: empty block")
            blk: list[tuple[list[int], list[int]]] = []
            for pi, raw_pair in enumerate(raw_blk):
                if not isinstance(raw_pair, list) or len(raw_pair) != 2:
                    raise ValueError(f"{cid}.V_blocks[{bi}][{pi}]: expected [x, z]")
                xv = parse_vec(raw_pair[0], f"{cid}.V_blocks[{bi}][{pi}][0]")
                zv = parse_vec(raw_pair[1], f"{cid}.V_blocks[{bi}][{pi}][1]")
                if _f2_symplectic_ip(xv, zv) != 1:
                    raise ValueError(f"{cid}.V_blocks[{bi}][{pi}]: <x, z> != 1")
                for srow in s0_rows:
                    if _f2_symplectic_ip(xv, srow) != 0 or _f2_symplectic_ip(zv, srow) != 0:
                        raise ValueError(f"{cid}.V_blocks[{bi}][{pi}]: not orthogonal to S0")
                blk.append((xv, zv))
                all_vecs.extend([xv, zv])
            v_blocks.append(blk)

        for b1, blk1 in enumerate(v_blocks):
            for i1, (x1, z1) in enumerate(blk1):
                for j1 in range(i1 + 1, len(blk1)):
                    x2, z2 = blk1[j1]
                    if (
                        _f2_symplectic_ip(x1, x2) or _f2_symplectic_ip(x1, z2)
                        or _f2_symplectic_ip(z1, x2) or _f2_symplectic_ip(z1, z2)
                    ):
                        raise ValueError(f"{cid}: non-orthogonal pairs inside V_blocks[{b1}]")
                for b2 in range(b1 + 1, len(v_blocks)):
                    for x2, z2 in v_blocks[b2]:
                        if (
                            _f2_symplectic_ip(x1, x2) or _f2_symplectic_ip(x1, z2)
                            or _f2_symplectic_ip(z1, x2) or _f2_symplectic_ip(z1, z2)
                        ):
                            raise ValueError(f"{cid}: V_blocks[{b1}] not orthogonal to V_blocks[{b2}]")

        if len(_f2_rref_rows([vec_mask(v) for v in all_vecs], two_n)[0]) != len(all_vecs):
            raise ValueError(f"{cid}: S0 + V_blocks not linearly independent")

        computed_deltas = [len(blk) for blk in v_blocks]
        if len(s0_rows) + sum(computed_deltas) != n_in:
            raise ValueError(f"{cid}: incomplete symplectic decomposition")
        computed_ds: list[int] = []
        for j in range(len(v_blocks)):
            extra = [v for b2 in range(j, len(v_blocks)) for pair in v_blocks[b2] for v in pair]
            computed_ds.append(_exact_min_wt_coset_diff_f2(s0_rows, extra, n_in))

        has_s0 = _require_bool(chain["has_s0"], f"{cid}.has_s0")
        if has_s0 != (len(s0_rows) > 0):
            raise ValueError(f"{cid}: has_s0 mismatch")
        if [_require_int(x, f"{cid}.deltas[{i}]") for i, x in enumerate(chain["deltas"])] != computed_deltas:
            raise ValueError(f"{cid}: deltas mismatch")
        claimed_ds = [_require_int(x, f"{cid}.ds[{i}]") for i, x in enumerate(chain["ds"])]
        if len(claimed_ds) != len(computed_ds) or any(c > e or c < 1 for c, e in zip(claimed_ds, computed_ds)):
            raise ValueError(f"{cid}: claimed ds {claimed_ds} exceeds computed {computed_ds}")
        return {
            "chain_id": cid, "q": 2, "n_in": n_in, "has_s0": has_s0,
            "deltas": computed_deltas, "ds": computed_ds,
        }

    if ctype == "nested_hermitian_cyclic":
        base_keys = {
            "chain_id", "chain_type", "q", "n_in", "r_twist",
            "Z_chain", "certs", "prepend_s0_zero", "deltas", "ds", "has_s0",
        }
        if not (set(chain.keys()) == base_keys or set(chain.keys()) == (base_keys | {"level_splits"})):
            raise ValueError(f"{cid}: keys mismatch: {sorted(chain.keys())}")
        r_tw = _require_int(chain["r_twist"], f"{cid}.r_twist")
        if n_in % 2 == 0 or r_tw not in (1, 3):
            raise ValueError(f"{cid}: invalid n_in={n_in}, r_twist={r_tw}")
        n_mod = r_tw * n_in
        raw_zc = chain["Z_chain"]
        raw_certs = chain["certs"]
        prepend_zero = _require_bool(chain["prepend_s0_zero"], f"{cid}.prepend_s0_zero")
        if not isinstance(raw_zc, list) or len(raw_zc) < 2 or not isinstance(raw_certs, list) or len(raw_certs) != len(raw_zc):
            raise ValueError(f"{cid}: invalid Z_chain / certs")
        z_sets: list[set[int]] = []
        d_levels: list[int] = []
        m_levels: list[int] = []
        for idx, (rz, rc) in enumerate(zip(raw_zc, raw_certs)):
            zs = _validate_defining_set(
                rz, f"{cid}.Z_chain[{idx}]", modulus=n_mod, mult=4, residue_mod=(r_tw, 1 % r_tw)
            )
            if zs & {(-2 * x) % n_mod for x in zs}:
                raise ValueError(f"{cid}.Z_chain[{idx}]: Hermitian dual containment violated")
            if idx > 0 and not (z_sets[-1] < zs):
                raise ValueError(f"{cid}: Z_chain must be strictly increasing")
            mj = n_in - 2 * len(zs)
            if mj < 1:
                raise ValueError(f"{cid}.Z_chain[{idx}]: m_j={mj} < 1")
            dj = verify_distance_cert(rc, f"{cid}.certs[{idx}]", zeros=zs, n_len=n_in, mult=4, step=r_tw)
            z_sets.append(zs)
            m_levels.append(mj)
            d_levels.append(dj)

        raw_deltas: list[int] = []
        raw_ds: list[int] = []
        if prepend_zero:
            raw_deltas.append(n_in - m_levels[0])
            raw_ds.append(1)
        for j in range(len(m_levels) - 1):
            raw_deltas.append(m_levels[j] - m_levels[j + 1])
            raw_ds.append(d_levels[j])
        raw_deltas.append(m_levels[-1])
        raw_ds.append(d_levels[-1])

        if "level_splits" in chain:
            splits = chain["level_splits"]
            if not isinstance(splits, list) or len(splits) != len(raw_deltas):
                raise ValueError(f"{cid}: level_splits length mismatch")
            deltas: list[int] = []
            ds: list[int] = []
            for j, (rd, dj, sp) in enumerate(zip(raw_deltas, raw_ds, splits)):
                if not isinstance(sp, list) or not sp:
                    raise ValueError(f"{cid}.level_splits[{j}]: invalid")
                sp_ints = [_require_int(x, f"{cid}.level_splits[{j}][{k}]") for k, x in enumerate(sp)]
                if any(x < 1 for x in sp_ints) or sum(sp_ints) != rd:
                    raise ValueError(f"{cid}.level_splits[{j}]: sum mismatch")
                for x in sp_ints:
                    deltas.append(x)
                    ds.append(dj)
        else:
            deltas, ds = raw_deltas, raw_ds

        has_s0 = not prepend_zero
        if _require_bool(chain["has_s0"], f"{cid}.has_s0") != has_s0:
            raise ValueError(f"{cid}: has_s0 mismatch")
        if [_require_int(x, "d") for x in chain["deltas"]] != deltas:
            raise ValueError(f"{cid}: deltas mismatch")
        claimed_ds = [_require_int(x, "d") for x in chain["ds"]]
        if len(claimed_ds) != len(ds) or any(c > e or c < 1 for c, e in zip(claimed_ds, ds)):
            raise ValueError(f"{cid}: ds mismatch")
        return {
            "chain_id": cid, "q": 2, "n_in": n_in, "has_s0": has_s0,
            "deltas": deltas, "ds": ds,
        }

    raise ValueError(f"{cid}: unsupported chain_type={ctype!r}")


def _get_gp_cached(n_amb: int, zp: set[int]) -> int:
    key = (n_amb, frozenset(zp))
    g_p = _GP_CACHE.get(key)
    if g_p is None:
        g_p = _f2_binary_cyclic_generator_from_z(zp, n_amb)
        _GP_CACHE[key] = g_p
    return g_p


def _verify_rains_puncture_hermitian(wit: dict[str, Any]) -> dict[str, Any]:
    exp_keys = {"id", "kind", "stage", "q", "n", "k", "d", "pure", "N_amb", "r", "Z", "cert", "w_hex"}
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

    g_p = _get_gp_cached(n_amb, zp)
    w_hex = wit["w_hex"]
    if not isinstance(w_hex, str) or not HEX_RE.fullmatch(w_hex):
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


def _verify_rains_puncture_css(wit: dict[str, Any]) -> dict[str, Any]:
    exp_keys = {
        "id", "kind", "stage", "q", "n", "k", "d", "pure",
        "N_amb", "Z_1", "Z_2", "cert1", "cert2", "w_hex",
    }
    if set(wit.keys()) != exp_keys:
        raise ValueError(f"rains_puncture_css: keys mismatch {sorted(wit.keys())}")
    wid = wit["id"]
    q = _require_int(wit["q"], f"{wid}.q")
    n = _require_int(wit["n"], f"{wid}.n")
    k = _require_int(wit["k"], f"{wid}.k")
    d = _require_int(wit["d"], f"{wid}.d")
    pure = _require_bool(wit["pure"], f"{wid}.pure")
    n_amb = _require_int(wit["N_amb"], f"{wid}.N_amb")
    if q != 2 or not pure or n_amb < 3 or n_amb % 2 == 0 or n_amb > 2047:
        raise ValueError(f"{wid}: invalid rains_puncture_css parameters")
    if not (2 <= n <= min(256, n_amb)) or not (0 <= k <= n):
        raise ValueError(f"{wid}: invalid (n, k)=({n}, {k})")
    Z1 = _validate_defining_set(wit["Z_1"], f"{wid}.Z_1", modulus=n_amb, mult=2)
    Z2 = _validate_defining_set(wit["Z_2"], f"{wid}.Z_2", modulus=n_amb, mult=2)
    if k > n - len(Z1) - len(Z2):
        raise ValueError(f"{wid}: claimed k={k} > n - |Z_1| - |Z_2|")
    d1 = verify_distance_cert(wit["cert1"], f"{wid}.cert1", zeros=Z1, n_len=n_amb, mult=2, step=1)
    d2 = verify_distance_cert(wit["cert2"], f"{wid}.cert2", zeros=Z2, n_len=n_amb, mult=2, step=1)
    div1 = mceliece_weight_divisor_binary(Z1, n_amb)
    div2 = mceliece_weight_divisor_binary(Z2, n_amb)
    d1 = ((d1 + div1 - 1) // div1) * div1
    d2 = ((d2 + div2 - 1) // div2) * div2
    if d > min(d1, d2):
        raise ValueError(f"{wid}: d={d} > min({d1}, {d2})")

    zp: set[int] = set()
    for a in Z1:
        for b in Z2:
            zp.add((a + b) % n_amb)
    if len(zp) >= n_amb:
        raise ValueError(f"{wid}: CSS puncture code P_CSS is trivial")
    g_p = _get_gp_cached(n_amb, zp)
    w_hex = wit["w_hex"]
    if not isinstance(w_hex, str) or not HEX_RE.fullmatch(w_hex):
        raise ValueError(f"{wid}.w_hex: invalid hex")
    w_int = int(w_hex, 16)
    if w_int <= 0 or w_int >= (1 << n_amb):
        raise ValueError(f"{wid}.w_hex: out of range")
    if _popcount(w_int) != n:
        raise ValueError(f"{wid}.w_hex: popcount mismatch")
    if _f2_poly_mod(w_int, g_p) != 0:
        raise ValueError(f"{wid}.w_hex: w(x) not divisible by g_P(x)")
    return {
        "q": 2, "n": n, "k": k, "d": d, "pure_to": d, "mode": "pure",
        "family": "css", "parents": [],
    }


def _f2m_poly_eval(coeffs: list[int], x: int, irred: int, m: int) -> int:
    acc = 0
    for c in reversed(coeffs):
        acc = _f2m_mul(acc, x, irred, m) ^ c
    return acc


def _f2m_poly_trim(p: list[int]) -> list[int]:
    out = list(p)
    while out and out[-1] == 0:
        out.pop()
    return out


def _f2m_poly_gcd(a: list[int], b: list[int], irred: int, m: int) -> list[int]:
    a = _f2m_poly_trim(a)
    b = _f2m_poly_trim(b)
    q = 1 << m
    while b:
        # Polynomial mod a % b over F_{2^m}
        rem = list(a)
        db = len(b) - 1
        inv_lb = _f2m_pow(b[-1], q - 2, irred, m)
        while len(rem) - 1 >= db and rem:
            shift = len(rem) - 1 - db
            fac = _f2m_mul(rem[-1], inv_lb, irred, m)
            for i in range(db + 1):
                rem[shift + i] ^= _f2m_mul(fac, b[i], irred, m)
            rem = _f2m_poly_trim(rem)
        a, b = b, rem
    return a


def _verify_goppa_css_exact(wit: dict[str, Any]) -> dict[str, Any]:
    exp_keys = {
        "id", "kind", "stage", "q", "n", "k", "d", "pure",
        "m", "irred", "L", "g1", "g2", "extended",
    }
    if set(wit.keys()) != exp_keys:
        raise ValueError(f"goppa_css_exact: keys mismatch {sorted(wit.keys())}")
    wid = wit["id"]
    q = _require_int(wit["q"], f"{wid}.q")
    n = _require_int(wit["n"], f"{wid}.n")
    k = _require_int(wit["k"], f"{wid}.k")
    d = _require_int(wit["d"], f"{wid}.d")
    pure = _require_bool(wit["pure"], f"{wid}.pure")
    m = _require_int(wit["m"], f"{wid}.m")
    irred = _require_int(wit["irred"], f"{wid}.irred")
    extended = _require_bool(wit["extended"], f"{wid}.extended")
    if q != 2 or not pure or not (4 <= m <= 8) or not _is_irred_f2(irred, m):
        raise ValueError(f"{wid}: invalid field params")
    field_sz = 1 << m
    raw_L = wit["L"]
    if not isinstance(raw_L, list) or len(raw_L) < 2:
        raise ValueError(f"{wid}.L: invalid support")
    L = [_require_int(x, f"{wid}.L[{i}]") for i, x in enumerate(raw_L)]
    if len(set(L)) != len(L) or any(not (0 <= x < field_sz) for x in L):
        raise ValueError(f"{wid}.L: elements must be distinct in [0, {field_sz})")
    n_base = len(L)
    if n != n_base + (1 if extended else 0):
        raise ValueError(f"{wid}: n mismatch")

    def build_goppa_h(raw_g: Any, tag: str) -> tuple[list[int], int]:
        if not isinstance(raw_g, list) or len(raw_g) < 2:
            raise ValueError(f"{wid}.{tag}: invalid polynomial")
        g = [_require_int(c, f"{wid}.{tag}[{i}]") for i, c in enumerate(raw_g)]
        if g[-1] != 1 or any(not (0 <= c < field_sz) for c in g):
            raise ValueError(f"{wid}.{tag}: must be monic over F_{{2^{m}}}")
        t = len(g) - 1
        # Formal derivative g' in char 2: coeff of z^(i-1) is g[i] for odd i
        gp = [g[i] if (i & 1) else 0 for i in range(1, len(g))]
        if len(_f2m_poly_gcd(g, gp, irred, m)) != 1:
            raise ValueError(f"{wid}.{tag}: g(z) is not square-free")
        rows: list[int] = []
        inv_vals = []
        for a in L:
            v = _f2m_poly_eval(g, a, irred, m)
            if v == 0:
                raise ValueError(f"{wid}.{tag}: g has root {a} in L")
            inv_vals.append(_f2m_pow(v, field_sz - 2, irred, m))
        for deg_i in range(t):
            col_vals = [_f2m_mul(_f2m_pow(L[j], deg_i, irred, m), inv_vals[j], irred, m) for j in range(n_base)]
            for bit in range(m):
                row_mask = 0
                for j, cv in enumerate(col_vals):
                    if (cv >> bit) & 1:
                        row_mask |= 1 << j
                rows.append(row_mask)
        if extended:
            rows.append((1 << n) - 1)
        rref, _ = _f2_rref_rows(rows, n)
        d_lb = 2 * t + 1 + (1 if extended else 0)
        return rref, d_lb

    H1, d1 = build_goppa_h(wit["g1"], "g1")
    H2, d2 = build_goppa_h(wit["g2"], "g2")
    for r1 in H1:
        for r2 in H2:
            if _popcount(r1 & r2) & 1:
                raise ValueError(f"{wid}: CSS orthogonality H1 H2^T != 0 over F_2")
    exp_k = n - len(H1) - len(H2)
    if exp_k < 0 or k != exp_k:
        raise ValueError(f"{wid}: k={k} != {exp_k}")
    if d > min(d1, d2):
        raise ValueError(f"{wid}: d={d} > separable Goppa bound {min(d1, d2)}")
    return {"q": 2, "n": n, "k": k, "d": d, "pure_to": d, "mode": "pure", "family": "css", "parents": []}


def _verify_exact_qc_distance(
    cols3: list[tuple[int, int, int]],
    *,
    ell: int,
    n_blocks: int,
    border: int,
    d: int,
    f4_linear: bool,
    wid: str,
) -> None:
    """Exact fail-closed syndrome MITM distance proof for QC codes with block size ell."""
    n = len(cols3)
    if n != n_blocks * ell + border:
        raise ValueError(f"{wid}: internal column count mismatch")

    # 1. Check d >= 3: all 3*n weight-1 syndromes nonzero and pairwise distinct
    wt1: set[int] = set()
    for c in cols3:
        for v in c:
            if v == 0 or v in wt1:
                raise ValueError(f"{wid}: dual codeword of weight <= 2 found")
            wt1.add(v)

    if d == 3:
        return

    # 2. Check d >= 4: no weight-3 dual codeword using exact cyclic symmetry
    if d == 4:
        for u in range(n_blocks):
            c0 = u * ell
            p0s = (cols3[c0][0],) if f4_linear else cols3[c0]
            for s0 in p0s:
                for c1 in range(c0 + 1, n):
                    p10, p11, p12 = cols3[c1]
                    if (s0 ^ p10) in wt1 or (s0 ^ p11) in wt1 or (s0 ^ p12) in wt1:
                        raise ValueError(f"{wid}: weight-3 dual codeword found")
        if border:
            cb = n - 1
            p0s = (cols3[cb][0],) if f4_linear else cols3[cb]
            for s0 in p0s:
                for c1 in range(cb):
                    p10, p11, p12 = cols3[c1]
                    if (s0 ^ p10) in wt1 or (s0 ^ p11) in wt1 or (s0 ^ p12) in wt1:
                        raise ValueError(f"{wid}: weight-3 dual codeword involving border found")
        return

    # 3. Check d >= 5: ALL weight-1 and weight-2 syndromes pairwise distinct and nonzero
    wt2: set[int] = set()
    for i in range(n):
        p0, p1, p2 = cols3[i]
        for j in range(i + 1, n):
            q0, q1, q2 = cols3[j]
            for vi in (p0, p1, p2):
                s0 = vi ^ q0
                s1 = vi ^ q1
                s2 = vi ^ q2
                if (
                    s0 in wt1 or s1 in wt1 or s2 in wt1
                    or s0 in wt2 or s1 in wt2 or s2 in wt2
                ):
                    raise ValueError(f"{wid}: dual codeword of weight <= 4 found")
                wt2.add(s0)
                wt2.add(s1)
                wt2.add(s2)

    if d == 5:
        return

    # 4. Check d >= 6: given d >= 5, no weight-3 syndrome hits wt2 (exact iff proof!)
    if d == 6:
        for u in range(n_blocks):
            c0 = u * ell
            p0s = (cols3[c0][0],) if f4_linear else cols3[c0]
            for s0 in p0s:
                for c1 in range(c0 + 1, n):
                    for s1 in cols3[c1]:
                        s01 = s0 ^ s1
                        for c2 in range(c1 + 1, n):
                            q0, q1, q2 = cols3[c2]
                            if (s01 ^ q0) in wt2 or (s01 ^ q1) in wt2 or (s01 ^ q2) in wt2:
                                raise ValueError(f"{wid}: weight-5 dual codeword found")
        if border:
            cb = n - 1
            p0s = (cols3[cb][0],) if f4_linear else cols3[cb]
            for s0 in p0s:
                for c1 in range(cb):
                    for s1 in cols3[c1]:
                        s01 = s0 ^ s1
                        for c2 in range(c1 + 1, cb):
                            q0, q1, q2 = cols3[c2]
                            if (s01 ^ q0) in wt2 or (s01 ^ q1) in wt2 or (s01 ^ q2) in wt2:
                                raise ValueError(f"{wid}: weight-5 dual codeword on border found")
        return

    # 5. Check d == 7 (L=2 in wt2, R=4: c0 fixed + c1 < c2 < c3): only for moderate n
    if d == 7:
        if n > 90:
            raise ValueError(f"{wid}: d=7 MITM capped at n <= 90, got n={n}")
        # First ensure no weight-5 (d >= 6)
        _verify_exact_qc_distance(
            cols3, ell=ell, n_blocks=n_blocks, border=border, d=6, f4_linear=f4_linear, wid=wid
        )
        # Now check no weight-6: given d >= 6, any weight-6 codeword splits as (c0, c1, c2, c3) + (a, b)
        # where p0 ^ p1 ^ p2 ^ p3 == pa ^ pb in wt2!
        # Wait: could {c0, c1, c2, c3} and {a, b} overlap?
        #   - overlap 0: weight 6 (caught!)
        #   - overlap 1: weight 4 or 5 (impossible since d >= 6!)
        #   - overlap 2: weight 2, 3, or 4 (impossible since d >= 6!)
        # Therefore checking s0^s1^s2^s3 not in wt2 is 100% EXACT IFF for d >= 7!
        for u in range(n_blocks):
            c0 = u * ell
            p0s = (cols3[c0][0],) if f4_linear else cols3[c0]
            for s0 in p0s:
                for c1 in range(c0 + 1, n):
                    for s1 in cols3[c1]:
                        s01 = s0 ^ s1
                        for c2 in range(c1 + 1, n):
                            for s2 in cols3[c2]:
                                s012 = s01 ^ s2
                                for c3 in range(c2 + 1, n):
                                    q0, q1, q2 = cols3[c3]
                                    if (s012 ^ q0) in wt2 or (s012 ^ q1) in wt2 or (s012 ^ q2) in wt2:
                                        raise ValueError(f"{wid}: weight-6 dual codeword found")
        if border:
            cb = n - 1
            p0s = (cols3[cb][0],) if f4_linear else cols3[cb]
            for s0 in p0s:
                for c1 in range(cb):
                    for s1 in cols3[c1]:
                        s01 = s0 ^ s1
                        for c2 in range(c1 + 1, cb):
                            for s2 in cols3[c2]:
                                s012 = s01 ^ s2
                                for c3 in range(c2 + 1, cb):
                                    q0, q1, q2 = cols3[c3]
                                    if (s012 ^ q0) in wt2 or (s012 ^ q1) in wt2 or (s012 ^ q2) in wt2:
                                        raise ValueError(f"{wid}: weight-6 dual codeword on border found")
        return

    raise ValueError(f"{wid}: unsupported exact QC distance d={d}")


def _verify_exact_qc_hermitian(wit: dict[str, Any]) -> dict[str, Any]:
    exp_keys = {"id", "kind", "stage", "q", "n", "k", "d", "pure", "ell", "a_polys"}
    if set(wit.keys()) != exp_keys:
        raise ValueError(f"exact_qc_hermitian: keys mismatch {sorted(wit.keys())}")
    wid = wit["id"]
    q = _require_int(wit["q"], f"{wid}.q")
    n = _require_int(wit["n"], f"{wid}.n")
    k = _require_int(wit["k"], f"{wid}.k")
    d = _require_int(wit["d"], f"{wid}.d")
    pure = _require_bool(wit["pure"], f"{wid}.pure")
    ell = _require_int(wit["ell"], f"{wid}.ell")
    raw_ap = wit["a_polys"]
    if q != 2 or not pure or ell < 3 or not isinstance(raw_ap, list) or not raw_ap:
        raise ValueError(f"{wid}: invalid exact_qc_hermitian params")
    if not (3 <= d <= 7):
        raise ValueError(f"{wid}: exact_qc_hermitian supports d in 3..7, got {d}")
    t_pairs = len(raw_ap)
    if n != 2 * t_pairs * ell:
        raise ValueError(f"{wid}: n={n} != 2*t*ell = {2 * t_pairs * ell}")

    H = [[0] * n for _ in range(ell)]
    cols3: list[tuple[int, int, int]] = []
    col_idx = 0

    def add_col(col_vec: list[int]) -> None:
        nonlocal col_idx
        lo = 0
        hi = 0
        for r in range(ell):
            v = col_vec[r]
            H[r][col_idx] = v
            if v & 1:
                lo |= 1 << r
            if v & 2:
                hi |= 1 << r
        v1 = lo | (hi << ell)
        v2 = hi | ((lo ^ hi) << ell)
        v3 = (lo ^ hi) | (lo << ell)
        cols3.append((v1, v2, v3))
        col_idx += 1

    for pi, raw_a in enumerate(raw_ap):
        if not isinstance(raw_a, list) or len(raw_a) != ell:
            raise ValueError(f"{wid}.a_polys[{pi}]: expected length {ell}")
        a = [_require_int(c, f"{wid}.a_polys[{pi}][{i}]") for i, c in enumerate(raw_a)]
        if any(not (0 <= c <= 3) for c in a):
            raise ValueError(f"{wid}.a_polys[{pi}]: invalid F_4 entries")
        b = [0] * ell
        for i, c in enumerate(a):
            if c:
                b[(-i) % ell] = _F4_CONJ[c]
        for j in range(ell):
            add_col([a[(r - j) % ell] for r in range(ell)])
        for j in range(ell):
            add_col([b[(r - j) % ell] for r in range(ell)])

    # Exact entry-by-entry Hermitian self-orthogonality H H^dagger == 0 over F_4
    for r1 in range(ell):
        hr1 = H[r1]
        for r2 in range(r1, ell):
            hr2 = H[r2]
            acc = 0
            for j in range(n):
                if hr1[j] and hr2[j]:
                    acc ^= _F4_MUL[hr1[j]][_F4_CONJ[hr2[j]]]
            if acc != 0:
                raise ValueError(f"{wid}: H H^dagger != 0 at ({r1}, {r2})")

    rk = _f4_rank(H)
    exp_k = n - 2 * rk
    if k != exp_k:
        raise ValueError(f"{wid}: k={k} != n - 2*rank = {exp_k}")

    _verify_exact_qc_distance(
        cols3, ell=ell, n_blocks=2 * t_pairs, border=0, d=d, f4_linear=True, wid=wid
    )
    return {
        "q": 2, "n": n, "k": k, "d": d, "pure_to": d, "mode": "pure",
        "family": "fq2_hermitian", "parents": [],
    }


def _verify_exact_qc_symplectic(wit: dict[str, Any]) -> dict[str, Any]:
    exp_keys = {"id", "kind", "stage", "q", "n", "k", "d", "pure", "ell", "blocks"}
    if set(wit.keys()) != exp_keys:
        raise ValueError(f"exact_qc_symplectic: keys mismatch {sorted(wit.keys())}")
    wid = wit["id"]
    q = _require_int(wit["q"], f"{wid}.q")
    n = _require_int(wit["n"], f"{wid}.n")
    k = _require_int(wit["k"], f"{wid}.k")
    d = _require_int(wit["d"], f"{wid}.d")
    pure = _require_bool(wit["pure"], f"{wid}.pure")
    ell = _require_int(wit["ell"], f"{wid}.ell")
    raw_blks = wit["blocks"]
    if q != 2 or not pure or ell < 3 or ell > 24 or not isinstance(raw_blks, list) or not raw_blks:
        raise ValueError(f"{wid}: invalid exact_qc_symplectic params")
    if not (3 <= d <= 6):
        raise ValueError(f"{wid}: exact_qc_symplectic supports d in 3..6, got {d}")

    mask = (1 << ell) - 1

    def rot_l(x: int, sh: int) -> int:
        sh %= ell
        return ((x << sh) | (x >> (ell - sh))) & mask

    def rev_p(x: int) -> int:
        r = 0
        for i in range(ell):
            if (x >> i) & 1:
                r |= 1 << ((-i) % ell)
        return r

    x_cols: list[int] = []
    z_cols: list[int] = []
    cols3: list[tuple[int, int, int]] = []
    n_blocks = 0

    for bi, item in enumerate(raw_blks):
        if not isinstance(item, list) or len(item) != 3:
            raise ValueError(f"{wid}.blocks[{bi}]: expected [is_self, a, b]")
        is_self = _require_int(item[0], f"{wid}.blocks[{bi}][0]")
        a = _require_int(item[1], f"{wid}.blocks[{bi}][1]")
        b = _require_int(item[2], f"{wid}.blocks[{bi}][2]")
        if is_self not in (0, 1) or not (0 <= a <= mask) or not (0 <= b <= mask):
            raise ValueError(f"{wid}.blocks[{bi}]: invalid block entry")
        if is_self == 1:
            for j in range(ell):
                xc = rot_l(a, j)
                zc = rot_l(b, j)
                x_cols.append(xc)
                z_cols.append(zc)
                cols3.append((xc, zc, xc ^ zc))
            n_blocks += 1
        else:
            ar = rev_p(a)
            br = rev_p(b)
            for aa, bb in ((a, b), (ar, br)):
                for j in range(ell):
                    xc = rot_l(aa, j)
                    zc = rot_l(bb, j)
                    x_cols.append(xc)
                    z_cols.append(zc)
                    cols3.append((xc, zc, xc ^ zc))
            n_blocks += 2

    if n != n_blocks * ell:
        raise ValueError(f"{wid}: n={n} != n_blocks*ell = {n_blocks * ell}")

    # Build ell rows of [X | Z] (each row is 2n bits) and check exact X Z^T + Z X^T == 0 mod 2
    x_rows = [0] * ell
    z_rows = [0] * ell
    for j in range(n):
        xc = x_cols[j]
        zc = z_cols[j]
        bit_j = 1 << j
        for r in range(ell):
            if (xc >> r) & 1:
                x_rows[r] |= bit_j
            if (zc >> r) & 1:
                z_rows[r] |= bit_j

    for r1 in range(ell):
        for r2 in range(r1, ell):
            ip = (_popcount(x_rows[r1] & z_rows[r2]) ^ _popcount(z_rows[r1] & x_rows[r2])) & 1
            if ip != 0:
                raise ValueError(f"{wid}: symplectic orthogonality X Z^T + Z X^T != 0 at ({r1}, {r2})")

    full_rows = [x_rows[r] | (z_rows[r] << n) for r in range(ell)]
    rk = len(_f2_rref_rows(full_rows, 2 * n)[0])
    if k != n - rk:
        raise ValueError(f"{wid}: k={k} != n - rank = {n - rk}")

    _verify_exact_qc_distance(
        cols3, ell=ell, n_blocks=n_blocks, border=0, d=d, f4_linear=False, wid=wid
    )
    return {
        "q": 2, "n": n, "k": k, "d": d, "pure_to": d, "mode": "pure",
        "family": "fq_linear_stabilizer", "parents": [],
    }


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

    # --- Engine 1: GQCC Symplectic ---
    if kind == "gqcc_symplectic":
        exp_keys = {"id", "kind", "stage", "q", "n", "k", "d", "pure_to", "mode", "chain_id", "outer_parents"}
        if set(wit.keys()) != exp_keys:
            raise ValueError(f"{wid}: gqcc_symplectic keys mismatch")
        ch_id = wit["chain_id"]
        if not isinstance(ch_id, str) or ch_id not in verified_chains:
            raise ValueError(f"{wid}: unknown chain_id {ch_id!r}")
        ch = verified_chains[ch_id]
        deltas = ch["deltas"]
        ds = ch["ds"]
        has_s0 = ch["has_s0"]
        n_in = ch["n_in"]
        outer_cids = wit["outer_parents"]
        if not isinstance(outer_cids, list) or len(outer_cids) != len(deltas):
            raise ValueError(f"{wid}: outer_parents length mismatch")
        N_val: int | None = None
        ks: list[int] = []
        d_outs: list[int] = []
        p_outs: list[int] = []
        for j, (dlt, ocid) in enumerate(zip(deltas, outer_cids)):
            qo_exp = 1 << dlt
            oq, on, ok, od, opt, _ = _verify_parent_cell(ocid, available_cells, f"{wid}.outer[{j}]")
            if oq != qo_exp:
                raise ValueError(f"{wid}.outer[{j}]: q={oq} != {qo_exp}")
            if N_val is None:
                N_val = on
            elif on != N_val:
                raise ValueError(f"{wid}.outer[{j}]: N={on} != {N_val}")
            ks.append(ok)
            d_outs.append(od)
            p_outs.append(opt)
        if not (N_val is not None):
            raise ValueError("invalid certificate invariant")
        if n != N_val * n_in or k != sum(dlt * kj for dlt, kj in zip(deltas, ks)):
            raise ValueError(f"{wid}: GQCC (n,k) mismatch")
        if has_s0 and k < 1:
            raise ValueError(f"{wid}: GQCC with S0 != {{0}} requires k >= 1")
        j_pos = [j for j, kj in enumerate(ks) if kj >= 1]
        if not j_pos:
            d_bound = min(p_outs[j] * ds[j] for j in range(len(deltas)))
            pt_bound = d_bound
        else:
            max_j = max(j_pos)
            terms = [d_outs[j] * ds[j] for j in j_pos]
            for ell in range(max_j):
                if ks[ell] < N_val:
                    terms.append(p_outs[ell] * ds[ell])
            d_bound = min(terms)
            if has_s0:
                pt_bound = 1
            else:
                pt_bound = min([d_bound] + [p_outs[j] * ds[j] for j in range(len(deltas)) if ks[j] < N_val])
        if d > d_bound:
            raise ValueError(f"{wid}: d={d} > GQCC bound {d_bound}")
        pt_claim = _require_int(wit["pure_to"], f"{wid}.pure_to")
        mode_claim = wit["mode"]
        if mode_claim not in ("pure", "degenerate"):
            raise ValueError(f"{wid}: invalid mode")
        if has_s0:
            if mode_claim != "degenerate" or pt_claim != 1:
                raise ValueError(f"{wid}: S0 != {{0}} requires degenerate, pure_to=1")
        else:
            if not (1 <= pt_claim <= min(pt_bound, d)):
                raise ValueError(f"{wid}: pure_to exceeds derived bound")
            if mode_claim == "pure" and pt_claim < d:
                raise ValueError(f"{wid}: mode='pure' requires pure_to == d")
            if k == 0 and (mode_claim != "pure" or pt_claim != d):
                raise ValueError(f"{wid}: k=0 requires mode='pure' and pure_to == d")
        return {
            "q": 2, "n": n, "k": k, "d": d, "pure_to": pt_claim, "mode": mode_claim,
            "family": "fq_linear_stabilizer", "parents": list(outer_cids),
        }

    # --- Engine 1B: Explicit F_{2^s} QMDS / Hermitian-AG Concat ---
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
                raise ValueError(f"{wid}: invalid fiber N={N}")
            g = r_h * (r_h - 1) // 2
            if not (2 * g - 1 <= m_2 <= m_1 <= N - 1) or K_out < 1 or m_1 + m_2 - N - 2 * g + 2 != K_out:
                raise ValueError(f"{wid}: invalid Hermitian AG outer params")
            D_out = N - m_1
            if D_out < 2:
                raise ValueError(f"{wid}: D_out < 2")
        else:
            raise ValueError(f"{wid}: unsupported outer_kind={outer_kind!r}")

        if r_bundle < 1 or N % r_bundle != 0:
            raise ValueError(f"{wid}: invalid r_bundle={r_bundle}")
        inner_cid = wit["inner_cell_id"]
        iq, in_n, in_k, in_d, in_pt, _ = _verify_parent_cell(inner_cid, available_cells, f"{wid}.inner")
        if iq != 2 or in_k != r_bundle * s or in_n <= in_k or in_d < 2:
            raise ValueError(f"{wid}: incompatible inner cell {inner_cid}")
        blocks = N // r_bundle
        d_blk = (D_out + r_bundle - 1) // r_bundle
        if n != blocks * in_n or k != K_out * s or d > d_blk * in_d:
            raise ValueError(f"{wid}: qmds_concat derived mismatch")
        pt_claim = _require_int(wit["pure_to"], f"{wid}.pure_to")
        if wit["mode"] != "degenerate" or not (1 <= pt_claim <= min(in_pt, d_blk * in_d, d)):
            raise ValueError(f"{wid}: qmds_concat purity/mode invalid")
        return {
            "q": 2, "n": n, "k": k, "d": d, "pure_to": pt_claim, "mode": "degenerate",
            "family": "fq_linear_stabilizer", "parents": [inner_cid],
        }

    # --- Engine 2: Rains Puncture Codes ---
    if kind == "rains_puncture_hermitian":
        return _verify_rains_puncture_hermitian(wit)
    if kind == "rains_puncture_css":
        return _verify_rains_puncture_css(wit)

    # --- Engine 3: Cyclic/Extended/Steane/Plotkin/Turyn + McEliece + Goppa ---
    if kind == "cyclic_vlw_hermitian":
        exp_keys = {"id", "kind", "stage", "q", "n", "k", "d", "pure", "n_cyc", "r", "extended", "Z", "cert"}
        if set(wit.keys()) != exp_keys:
            raise ValueError(f"{wid}: cyclic_vlw_hermitian keys mismatch")
        pure = _require_bool(wit["pure"], f"{wid}.pure")
        n_cyc = _require_int(wit["n_cyc"], f"{wid}.n_cyc")
        r_tw = _require_int(wit["r"], f"{wid}.r")
        extended = _require_bool(wit["extended"], f"{wid}.extended")
        if not pure or n_cyc < 3 or n_cyc % 2 == 0 or r_tw not in (1, 3):
            raise ValueError(f"{wid}: invalid cyclic_vlw_hermitian params")
        if extended and (r_tw != 1 or n != n_cyc + 1):
            raise ValueError(f"{wid}: extended Hermitian requires r=1, n=n_cyc+1")
        if not extended and n != n_cyc:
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

    if kind == "cyclic_vlw_css":
        exp_keys = {"id", "kind", "stage", "q", "n", "k", "d", "pure", "n_cyc", "extended", "Z_1", "Z_2", "cert1", "cert2"}
        if set(wit.keys()) != exp_keys:
            raise ValueError(f"{wid}: cyclic_vlw_css keys mismatch")
        pure = _require_bool(wit["pure"], f"{wid}.pure")
        n_cyc = _require_int(wit["n_cyc"], f"{wid}.n_cyc")
        extended = _require_bool(wit["extended"], f"{wid}.extended")
        if not pure or n_cyc < 3 or n_cyc % 2 == 0 or n != n_cyc + (1 if extended else 0):
            raise ValueError(f"{wid}: invalid cyclic_vlw_css params")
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
        div1 = mceliece_weight_divisor_binary(Z1, n_cyc)
        div2 = mceliece_weight_divisor_binary(Z2, n_cyc)
        d1 = ((d1 + div1 - 1) // div1) * div1
        d2 = ((d2 + div2 - 1) // div2) * div2
        if extended:
            d1 += d1 & 1
            d2 += d2 & 1
        if d > min(d1, d2):
            raise ValueError(f"{wid}: d={d} > {min(d1, d2)}")
        return {"q": 2, "n": n, "k": k, "d": d, "pure_to": d, "mode": "pure", "family": "css", "parents": []}

    if kind == "steane_vlw_css":
        exp_keys = {"id", "kind", "stage", "q", "n", "k", "d", "pure", "n_cyc", "extended", "Z_2", "Z_1", "cert2", "cert1"}
        if set(wit.keys()) != exp_keys:
            raise ValueError(f"{wid}: steane_vlw_css keys mismatch")
        pure = _require_bool(wit["pure"], f"{wid}.pure")
        n_cyc = _require_int(wit["n_cyc"], f"{wid}.n_cyc")
        extended = _require_bool(wit["extended"], f"{wid}.extended")
        if not pure or n_cyc < 3 or n_cyc % 2 == 0 or n != n_cyc + (1 if extended else 0):
            raise ValueError(f"{wid}: invalid steane_vlw_css params")
        Z2 = _validate_defining_set(wit["Z_2"], f"{wid}.Z_2", modulus=n_cyc, mult=2)
        Z1 = _validate_defining_set(wit["Z_1"], f"{wid}.Z_1", modulus=n_cyc, mult=2)
        if not (Z1 < Z2) or len(Z2) - len(Z1) < 2:
            raise ValueError(f"{wid}: require Z_1 < Z_2 with |Z_2|-|Z_1| >= 2")
        if extended and 0 in Z2:
            raise ValueError(f"{wid}: extended Steane requires 0 not in Z_2")
        if Z2 & {(-z) % n_cyc for z in Z2}:
            raise ValueError(f"{wid}: Z_2 violates Euclidean dual containment")
        exp_k = n_cyc - len(Z1) - len(Z2) - (1 if extended else 0)
        if exp_k < 0 or k != exp_k:
            raise ValueError(f"{wid}: k={k} != {exp_k}")
        d2 = verify_distance_cert(wit["cert2"], f"{wid}.cert2", zeros=Z2, n_len=n_cyc, mult=2, step=1)
        d1 = verify_distance_cert(wit["cert1"], f"{wid}.cert1", zeros=Z1, n_len=n_cyc, mult=2, step=1)
        div2 = mceliece_weight_divisor_binary(Z2, n_cyc)
        div1 = mceliece_weight_divisor_binary(Z1, n_cyc)
        d2 = ((d2 + div2 - 1) // div2) * div2
        d1 = ((d1 + div1 - 1) // div1) * div1
        if extended:
            d2 += d2 & 1
            d1 += d1 & 1
        d_bound = min(d2, (3 * d1 + 1) // 2)
        if d > d_bound:
            raise ValueError(f"{wid}: d={d} > Steane bound {d_bound}")
        return {"q": 2, "n": n, "k": k, "d": d, "pure_to": d, "mode": "pure", "family": "fq_linear_stabilizer", "parents": []}

    if kind == "goppa_css_exact":
        return _verify_goppa_css_exact(wit)

    # --- Engine 4: Catalytic Construction X & X4 ---
    if kind == "cx_lab_aux":
        sub = wit.get("submode")
        if sub == "hermitian":
            exp_keys = {
                "id", "kind", "stage", "submode", "q", "n", "k", "d", "pure_to", "mode",
                "n_0", "r", "Z_0", "cert0", "cert_clean", "aux_cell_id",
            }
            if set(wit.keys()) != exp_keys:
                raise ValueError(f"{wid}: keys mismatch")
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
                    raise ValueError(f"{wid}: cert_clean must be null")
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
                raise ValueError(f"{wid}: keys mismatch")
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
            d1_0 = verify_distance_cert(wit["cert1"], f"{wid}.cert1", zeros=Z1, n_len=n_0, mult=2, step=1)
            d2_0 = verify_distance_cert(wit["cert2"], f"{wid}.cert2", zeros=Z2, n_len=n_0, mult=2, step=1)
            dv1 = mceliece_weight_divisor_binary(Z1, n_0)
            dv2 = mceliece_weight_divisor_binary(Z2, n_0)
            d0 = min(((d1_0 + dv1 - 1) // dv1) * dv1, ((d2_0 + dv2 - 1) // dv2) * dv2)
            Z1c, Z2c = Z1 - neg_Z2, Z2 - neg_Z1
            if not Z1c:
                if wit["cert1_clean"] is not None:
                    raise ValueError(f"{wid}: cert1_clean must be null")
                d1c = 1
            else:
                d1c_r = verify_distance_cert(wit["cert1_clean"], f"{wid}.cert1_clean", zeros=Z1c, n_len=n_0, mult=2, step=1)
                dv1c = mceliece_weight_divisor_binary(Z1c, n_0)
                d1c = ((d1c_r + dv1c - 1) // dv1c) * dv1c
            if not Z2c:
                if wit["cert2_clean"] is not None:
                    raise ValueError(f"{wid}: cert2_clean must be null")
                d2c = 1
            else:
                d2c_r = verify_distance_cert(wit["cert2_clean"], f"{wid}.cert2_clean", zeros=Z2c, n_len=n_0, mult=2, step=1)
                dv2c = mceliece_weight_divisor_binary(Z2c, n_0)
                d2c = ((d2c_r + dv2c - 1) // dv2c) * dv2c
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
            raise ValueError(f"{wid}: aux {aux_id} incompatible")
        if n != n_0 + na or exp_k < 1 or k != exp_k:
            raise ValueError(f"{wid}: non-identity CX requires k >= 1 and n == n_0 + na")
        if mode_claim != "degenerate" or pt_claim != 1:
            raise ValueError(f"{wid}: non-identity CX must be degenerate, pure_to=1")
        if d > min(d0, d_clean + da):
            raise ValueError(f"{wid}: d={d} > min({d0}, {d_clean + da})")
        return {
            "q": 2, "n": n, "k": k, "d": d, "pure_to": 1, "mode": "degenerate",
            "family": "fq_linear_stabilizer", "parents": [aux_id],
        }

    if kind == "cx4_lab_aux":
        if wit.get("submode") != "hermitian":
            raise ValueError(f"{wid}: unsupported cx4_lab_aux submode {wit.get('submode')!r}")
        exp_keys = {
            "id", "kind", "stage", "submode", "q", "n", "k", "d", "pure_to", "mode",
            "n_0", "r", "Z_0", "E_1", "cert0", "cert1", "cert2", "cert_clean",
            "aux1_cell_id", "aux2_cell_id",
        }
        if set(wit.keys()) != exp_keys:
            raise ValueError(f"{wid}: keys mismatch")
        n_0 = _require_int(wit["n_0"], f"{wid}.n_0")
        r_tw = _require_int(wit["r"], f"{wid}.r")
        if n_0 < 3 or n_0 % 2 == 0 or r_tw not in (1, 3):
            raise ValueError(f"{wid}: invalid n_0/r")
        n_mod = r_tw * n_0
        Z_0 = _validate_defining_set(wit["Z_0"], f"{wid}.Z_0", modulus=n_mod, mult=4, residue_mod=(r_tw, 1 % r_tw))
        ov = Z_0 & {(-2 * z) % n_mod for z in Z_0}
        E_1 = _validate_defining_set(wit["E_1"], f"{wid}.E_1", modulus=n_mod, mult=4, residue_mod=(r_tw, 1 % r_tw))
        if not E_1 or not (E_1 < ov):
            raise ValueError(f"{wid}: E_1 must be non-empty proper subset of overlap")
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
        if d > min(d0, d1 + da1, d2 + da2, d_clean + da1 + da2):
            raise ValueError(f"{wid}: d exceeds X4 bound")
        pt_claim = _require_int(wit["pure_to"], f"{wid}.pure_to")
        if wit["mode"] != "degenerate" or pt_claim != 1:
            raise ValueError(f"{wid}: cx4_lab_aux must be degenerate, pure_to=1")
        return {
            "q": 2, "n": n, "k": k, "d": d, "pure_to": 1, "mode": "degenerate",
            "family": "fq_linear_stabilizer", "parents": parents,
        }

    # --- Engine 4: Exact Quasi-Cyclic Stabilizer Codes ---
    if kind == "exact_qc_hermitian":
        return _verify_exact_qc_hermitian(wit)
    if kind == "exact_qc_symplectic":
        return _verify_exact_qc_symplectic(wit)

    raise ValueError(f"{wid}: unsupported witness kind {kind!r}")
