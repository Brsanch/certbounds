"""Exact stabilizer construction checks for w3 track3."""

from __future__ import annotations
import math
import re
from typing import Any

TARGET_HORIZON_BY_Q: dict[int, int] = {
    2: 256,
    3: 160,
    4: 160,
    5: 160,
    7: 130,
    8: 130,
    9: 130,
    11: 130,
    13: 180,
    16: 100,
    17: 100,
    19: 100,
    23: 100,
    25: 100,
    27: 100,
    29: 100,
    31: 100,
    32: 100,
}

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

HT_CERT_KEYS: frozenset[str] = frozenset({"z0", "c1", "c2", "delta", "s"})

ROOS_CERT_KEYS: frozenset[str] = frozenset({"z0", "c1", "c2", "delta", "J"})

VLW_CERT_KEYS: frozenset[str] = frozenset({"kind", "target_d", "tree"})

MAX_ENUM_STATES = 2_000_000

MAX_VLW_NODES = 512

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


def _prime_power_factors(q: int) -> tuple[int, int]:
    if q < 2:
        raise ValueError(f"Invalid prime power q={q}")
    d = 2
    while d * d <= q:
        if q % d == 0:
            p = d
            r = 0
            rem = q
            while rem % p == 0:
                rem //= p
                r += 1
            if rem != 1:
                raise ValueError(f"q={q} is not a prime power")
            return p, r
        d += 1 if d == 2 else 2
    return q, 1


def _is_power_of(outer_q: int, inner_q: int) -> int | None:
    if inner_q < 2 or outer_q < inner_q:
        return None
    m = 1
    pw = inner_q
    while pw < outer_q:
        m += 1
        pw *= inner_q
    return m if pw == outer_q else None


def _quantum_singleton(n: int, k: int) -> int:
    return (n - k) // 2 + 1


def _ceil_steane_factor(q: int, d1: int) -> int:
    return ((q + 1) * d1 + q - 1) // q


def _fp_rref(rows: list[list[int]], p: int) -> tuple[list[list[int]], list[int]]:
    mat = [[x % p for x in r] for r in rows]
    if not mat:
        return [], []
    n_rows = len(mat)
    n_cols = len(mat[0])
    pivots: list[int] = []
    r = 0
    for c in range(n_cols):
        piv = -1
        for i in range(r, n_rows):
            if mat[i][c] != 0:
                piv = i
                break
        if piv < 0:
            continue
        if piv != r:
            mat[r], mat[piv] = mat[piv], mat[r]
        inv_v = pow(mat[r][c], p - 2, p)
        if inv_v != 1:
            mat[r] = [(x * inv_v) % p for x in mat[r]]
        prow = mat[r]
        for i in range(n_rows):
            if i != r and mat[i][c] != 0:
                fac = mat[i][c]
                irow = mat[i]
                mat[i] = [(irow[j] - fac * prow[j]) % p for j in range(n_cols)]
        pivots.append(c)
        r += 1
        if r == n_rows:
            break
    return mat[:r], pivots


def _fp_symplectic_ip(u: list[int], v: list[int], p: int) -> int:
    half = len(u) // 2
    s = 0
    for i in range(half):
        s += u[i] * v[half + i] - u[half + i] * v[i]
    return s % p


def _fp_symplectic_weight_q(vec: list[int], p: int, r: int, n_qudits: int) -> int:
    half = r * n_qudits
    w = 0
    for j in range(n_qudits):
        base = j * r
        if any(vec[base + t] % p != 0 or vec[half + base + t] % p != 0 for t in range(r)):
            w += 1
    return w


def _exact_min_wt_coset_diff(
    base_rows: list[list[int]],
    extra_rows: list[list[int]],
    p: int,
    r: int,
    n_in: int,
) -> int:
    """Compute exact min { wt_q(u + s) : u in span(extra_rows)\\{0}, s in span(base_rows) }."""
    nb = len(base_rows)
    ne = len(extra_rows)
    if ne == 0:
        raise ValueError("extra_rows must be non-empty")
    two_m = 2 * r * n_in
    # When S0 == {} and extra_rows spans the full 2*r*n_in space, every weight-1 vector is in span!
    if nb == 0 and ne == two_m and len(_fp_rref(extra_rows, p)[0]) == two_m:
        return 1
    if p ** (nb + ne) > MAX_ENUM_STATES:
        raise ValueError(f"Chain enumeration size {p}^{nb + ne} exceeds cap {MAX_ENUM_STATES}")
    if p == 2:
        half = r * n_in

        def to_pair(v: list[int]) -> tuple[int, int]:
            hx = 0
            hz = 0
            for idx in range(half):
                if v[idx]:
                    hx |= 1 << idx
                if v[half + idx]:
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
        if r == 1:
            for ex, ez in extra_span:
                for bx, bz in base_span:
                    w = _popcount((ex ^ bx) | (ez ^ bz))
                    if w < best:
                        best = w
        else:
            mask_r = (1 << r) - 1
            for ex, ez in extra_span:
                for bx, bz in base_span:
                    comb = (ex ^ bx) | (ez ^ bz)
                    w = 0
                    while comb:
                        if comb & mask_r:
                            w += 1
                        comb >>= r
                    if w < best:
                        best = w
        return best

    base_span_p: list[list[int]] = [[0] * two_m]
    for br in base_rows:
        base_span_p = [
            [(v[t] + c * br[t]) % p for t in range(two_m)]
            for c in range(p)
            for v in base_span_p
        ]
    extra_span_p: list[list[int]] = [[0] * two_m]
    for er in extra_rows:
        extra_span_p = [
            [(v[t] + c * er[t]) % p for t in range(two_m)]
            for c in range(p)
            for v in extra_span_p
        ]
    extra_span_p = extra_span_p[1:]
    best = n_in + 1
    for ev in extra_span_p:
        for bv in base_span_p:
            comb = [(ev[t] + bv[t]) % p for t in range(two_m)]
            w = _fp_symplectic_weight_q(comb, p, r, n_in)
            if w < best:
                best = w
    return best


def verify_gqcc_inner_chain(chain: Any) -> dict[str, Any]:
    """Independently verify a GQCC inner chain witness (matrix-enumerated OR nested cyclic)."""
    if not isinstance(chain, dict):
        raise ValueError("GQCC chain must be a JSON object")
    cid = chain.get("chain_id")
    if not isinstance(cid, str) or not WITNESS_ID_RE.fullmatch(cid):
        raise ValueError(f"Invalid chain_id: {cid!r}")
    ctype = chain.get("chain_type")
    q = _require_int(chain.get("q"), f"{cid}.q")
    p, r = _prime_power_factors(q)
    n_in = _require_int(chain.get("n_in"), f"{cid}.n_in")
    if n_in < 2:
        raise ValueError(f"{cid}: n_in must be >= 2")

    if ctype == "symplectic_matrix":
        expected_keys = {"chain_id", "chain_type", "q", "n_in", "S0", "V_blocks", "deltas", "ds", "has_s0"}
        if set(chain.keys()) != expected_keys:
            raise ValueError(f"{cid}: keys mismatch: {sorted(chain.keys())}")
        two_m = 2 * r * n_in
        raw_s0 = chain["S0"]
        raw_vb = chain["V_blocks"]
        if not isinstance(raw_s0, list) or not isinstance(raw_vb, list) or len(raw_vb) < 2:
            raise ValueError(f"{cid}: invalid S0 or V_blocks")

        def parse_vec(v: Any, name: str) -> list[int]:
            if not isinstance(v, list) or len(v) != two_m:
                raise ValueError(f"{name}: expected vector of length {two_m}")
            out = []
            for idx, x in enumerate(v):
                ix = _require_int(x, f"{name}[{idx}]")
                if not (0 <= ix < p):
                    raise ValueError(f"{name}[{idx}]={ix} out of [0, {p})")
                out.append(ix)
            return out

        s0_rows = [parse_vec(row, f"{cid}.S0[{i}]") for i, row in enumerate(raw_s0)]
        s0_rref, _ = _fp_rref(s0_rows, p)
        if len(s0_rref) != len(s0_rows):
            raise ValueError(f"{cid}: S0 rows are not linearly independent")
        for i, a in enumerate(s0_rref):
            for b in s0_rref[i:]:
                if _fp_symplectic_ip(a, b, p) != 0:
                    raise ValueError(f"{cid}: S0 is not isotropic")

        v_blocks: list[list[tuple[list[int], list[int]]]] = []
        all_vecs: list[list[int]] = list(s0_rref)
        for bi, raw_blk in enumerate(raw_vb):
            if not isinstance(raw_blk, list) or len(raw_blk) == 0 or len(raw_blk) % r != 0:
                raise ValueError(f"{cid}.V_blocks[{bi}]: invalid block")
            blk: list[tuple[list[int], list[int]]] = []
            for pi, raw_pair in enumerate(raw_blk):
                if not isinstance(raw_pair, list) or len(raw_pair) != 2:
                    raise ValueError(f"{cid}.V_blocks[{bi}][{pi}]: expected [x, z] pair")
                xv = parse_vec(raw_pair[0], f"{cid}.V_blocks[{bi}][{pi}][0]")
                zv = parse_vec(raw_pair[1], f"{cid}.V_blocks[{bi}][{pi}][1]")
                if _fp_symplectic_ip(xv, zv, p) != 1:
                    raise ValueError(f"{cid}.V_blocks[{bi}][{pi}]: <x, z> != 1 mod {p}")
                for srow in s0_rref:
                    if _fp_symplectic_ip(xv, srow, p) != 0 or _fp_symplectic_ip(zv, srow, p) != 0:
                        raise ValueError(f"{cid}.V_blocks[{bi}][{pi}]: not orthogonal to S0")
                blk.append((xv, zv))
                all_vecs.extend([xv, zv])
            v_blocks.append(blk)

        for b1, blk1 in enumerate(v_blocks):
            for i1, (x1, z1) in enumerate(blk1):
                for j1 in range(i1 + 1, len(blk1)):
                    x2, z2 = blk1[j1]
                    if (
                        _fp_symplectic_ip(x1, x2, p) != 0
                        or _fp_symplectic_ip(x1, z2, p) != 0
                        or _fp_symplectic_ip(z1, x2, p) != 0
                        or _fp_symplectic_ip(z1, z2, p) != 0
                    ):
                        raise ValueError(f"{cid}: non-orthogonal pairs inside V_blocks[{b1}]")
                for b2 in range(b1 + 1, len(v_blocks)):
                    for x2, z2 in v_blocks[b2]:
                        if (
                            _fp_symplectic_ip(x1, x2, p) != 0
                            or _fp_symplectic_ip(x1, z2, p) != 0
                            or _fp_symplectic_ip(z1, x2, p) != 0
                            or _fp_symplectic_ip(z1, z2, p) != 0
                        ):
                            raise ValueError(f"{cid}: V_blocks[{b1}] not orthogonal to V_blocks[{b2}]")

        rref_all, _ = _fp_rref(all_vecs, p)
        if len(rref_all) != len(all_vecs):
            raise ValueError(f"{cid}: S0 + V_blocks are not linearly independent")

        computed_deltas = [len(blk) // r for blk in v_blocks]
        if len(s0_rref) + r * sum(computed_deltas) != r * n_in:
            raise ValueError(
                f"{cid}: incomplete symplectic decomposition: "
                f"dim(S0)={len(s0_rref)} + r*sum(deltas)={r * sum(computed_deltas)} != r*n_in={r * n_in}"
            )
        computed_ds: list[int] = []
        for j in range(len(v_blocks)):
            extra = [v for b2 in range(j, len(v_blocks)) for pair in v_blocks[b2] for v in pair]
            computed_ds.append(_exact_min_wt_coset_diff(s0_rref, extra, p, r, n_in))

        has_s0 = _require_bool(chain["has_s0"], f"{cid}.has_s0")
        if has_s0 != (len(s0_rref) > 0):
            raise ValueError(f"{cid}: has_s0 mismatch")
        if not isinstance(chain["deltas"], list) or not isinstance(chain["ds"], list):
            raise ValueError(f"{cid}: deltas and ds must be lists")
        claimed_deltas = [_require_int(x, f"{cid}.deltas[{i}]") for i, x in enumerate(chain["deltas"])]
        claimed_ds = [_require_int(x, f"{cid}.ds[{i}]") for i, x in enumerate(chain["ds"])]
        if claimed_deltas != computed_deltas:
            raise ValueError(f"{cid}: deltas {claimed_deltas} != computed {computed_deltas}")
        if len(claimed_ds) != len(computed_ds) or any(c > e or c < 1 for c, e in zip(claimed_ds, computed_ds)):
            raise ValueError(f"{cid}: claimed ds {claimed_ds} exceeds computed {computed_ds}")
        return {
            "chain_id": cid,
            "q": q,
            "p": p,
            "r": r,
            "n_in": n_in,
            "has_s0": has_s0,
            "deltas": computed_deltas,
            "ds": computed_ds,
            "q_outs": [q ** dlt for dlt in computed_deltas],
        }

    if ctype == "nested_hermitian_cyclic":
        base_keys = {
            "chain_id", "chain_type", "q", "n_in", "r_twist",
            "Z_chain", "certs", "prepend_s0_zero", "deltas", "ds", "has_s0",
        }
        if not (set(chain.keys()) == base_keys or set(chain.keys()) == (base_keys | {"level_splits"})):
            raise ValueError(f"{cid}: keys mismatch: {sorted(chain.keys())}")
        r_tw = _require_int(chain["r_twist"], f"{cid}.r_twist")
        if math.gcd(n_in, p) != 1 or r_tw < 1 or (q + 1) % r_tw != 0:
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
                rz, f"{cid}.Z_chain[{idx}]", modulus=n_mod, mult=q * q, allow_empty=False, residue_mod=(r_tw, 1 % r_tw)
            )
            if zs & {(-q * x) % n_mod for x in zs}:
                raise ValueError(f"{cid}.Z_chain[{idx}]: Hermitian dual containment violated")
            if idx > 0 and not (z_sets[-1] < zs):
                raise ValueError(f"{cid}: Z_chain must be strictly increasing")
            mj = n_in - 2 * len(zs)
            if mj < 1:
                raise ValueError(f"{cid}.Z_chain[{idx}]: logical dim m_j={mj} < 1")
            dj = verify_distance_cert(rc, f"{cid}.certs[{idx}]", zeros=zs, n_len=n_in, mult=q * q, step=r_tw)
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

        # Optional symplectic orthogonal splitting of any level V_j into sub-blocks summing to raw_deltas[j],
        # each inheriting the exact same distance lower bound raw_ds[j]!
        if "level_splits" in chain:
            splits = chain["level_splits"]
            if not isinstance(splits, list) or len(splits) != len(raw_deltas):
                raise ValueError(f"{cid}: level_splits must have length {len(raw_deltas)}")
            deltas = []
            ds = []
            for j, (rd, dj, sp) in enumerate(zip(raw_deltas, raw_ds, splits)):
                if not isinstance(sp, list) or not sp:
                    raise ValueError(f"{cid}.level_splits[{j}]: must be non-empty list of positive ints")
                sp_ints = [_require_int(x, f"{cid}.level_splits[{j}][{k}]") for k, x in enumerate(sp)]
                if any(x < 1 for x in sp_ints) or sum(sp_ints) != rd:
                    raise ValueError(f"{cid}.level_splits[{j}]: {sp_ints} does not sum to {rd}")
                for x in sp_ints:
                    deltas.append(x)
                    ds.append(dj)
        else:
            deltas = raw_deltas
            ds = raw_ds

        has_s0 = not prepend_zero
        if _require_bool(chain["has_s0"], f"{cid}.has_s0") != has_s0:
            raise ValueError(f"{cid}: has_s0 mismatch")
        if not isinstance(chain["deltas"], list) or not isinstance(chain["ds"], list):
            raise ValueError(f"{cid}: deltas and ds must be lists")
        if [_require_int(x, "d") for x in chain["deltas"]] != deltas:
            raise ValueError(f"{cid}: deltas mismatch")
        claimed_ds = [_require_int(x, "d") for x in chain["ds"]]
        if len(claimed_ds) != len(ds) or any(c > e or c < 1 for c, e in zip(claimed_ds, ds)):
            raise ValueError(f"{cid}: ds mismatch")
        return {
            "chain_id": cid,
            "q": q,
            "p": p,
            "r": r,
            "n_in": n_in,
            "has_s0": has_s0,
            "deltas": deltas,
            "ds": ds,
            "q_outs": [q ** dlt for dlt in deltas],
        }

    raise ValueError(f"{cid}: unsupported chain_type={ctype!r}")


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
    """Independently verify a van Lint-Wilson (1986) shift-branching proof tree.

    Each chain op is either ``[s, b]`` (pure additive shift ``a -> (a + s*step) % n_mod``)
    or ``[s, b, f_pow]`` (Frobenius automorphism ``a -> mult^f_pow * a`` followed by
    additive shift ``+ s*step mod n_mod``, which preserves Vandermonde rank identically
    over the splitting field since ``x -> x^(mult^f_pow)`` is a field automorphism and
    ``mult == 1 (mod step)``).
    """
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
            if set(node.keys()) != {"t"}:
                raise ValueError(f"{name}: invalid 'full' leaf keys")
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
) -> int:
    """Verify either an HT/Roos certificate or a van Lint-Wilson shift-branching certificate."""
    if isinstance(cert, dict) and cert.get("kind") == "vlw":
        return _verify_vlw_cert(cert, name, zeros=zeros, n_len=n_len, mult=mult, step=step)
    return _verify_ht_roos_cert(cert, name, zeros=zeros, n_len=n_len, step=step)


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


def _check_gqcc_outer_math(
    *,
    wid: str,
    q: int,
    n_in: int,
    has_s0: bool,
    deltas: list[int],
    ds: list[int],
    outer_cids: list[str],
    available_cells: dict[str, dict[str, Any]],
    n_claim: int,
    k_claim: int,
    d_claim: int,
    pure_to_claim: int,
    mode_claim: str,
    allow_fq_linear_from_parents: bool,
) -> dict[str, Any]:
    s_lvls = len(deltas)
    if not isinstance(outer_cids, list) or len(outer_cids) != s_lvls:
        raise ValueError(f"{wid}: expected {s_lvls} outer parents, got {outer_cids!r}")
    N_val: int | None = None
    ks: list[int] = []
    d_outs: list[int] = []
    p_outs: list[int] = []
    all_parents_fq_lin = True
    for j, (dlt, dj, ocid) in enumerate(zip(deltas, ds, outer_cids)):
        qo_exp = q ** dlt
        oq, on, ok, od, opt, ofam = _verify_parent_cell(ocid, available_cells, f"{wid}.outer[{j}]")
        if oq != qo_exp:
            raise ValueError(f"{wid}.outer[{j}]: q={oq} != {qo_exp}")
        if N_val is None:
            N_val = on
        elif on != N_val:
            raise ValueError(f"{wid}.outer[{j}]: N={on} != {N_val}")
        ks.append(ok)
        d_outs.append(od)
        p_outs.append(opt)
        if ofam not in FQ_LINEAR_FAMILIES and not _is_prime(oq):
            all_parents_fq_lin = False

    if not (N_val is not None):
        raise ValueError("invalid certificate invariant")
    nt = N_val * n_in
    kt = sum(dlt * kj for dlt, kj in zip(deltas, ks))
    if n_claim != nt or k_claim != kt:
        raise ValueError(f"{wid}: (n,k)=({n_claim},{k_claim}) != ({nt},{kt})")
    if has_s0 and kt < 1:
        raise ValueError(f"{wid}: GQCC with non-empty S0 strictly requires K >= 1")

    j_pos = [j for j, kj in enumerate(ks) if kj >= 1]
    if not j_pos:
        if has_s0:
            raise ValueError(f"{wid}: K == 0 forbidden when S0 != {{0}}")
        d_bound = min(p_outs[j] * ds[j] for j in range(s_lvls))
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
            pt_terms = [d_bound] + [p_outs[j] * ds[j] for j in range(s_lvls) if ks[j] < N_val]
            pt_bound = min(pt_terms)

    if d_bound < 2 or d_bound > _quantum_singleton(nt, kt):
        raise ValueError(f"{wid}: derived d_bound={d_bound} outside [2, d_S]")
    if not (2 <= d_claim <= d_bound):
        raise ValueError(f"{wid}: claimed d={d_claim} > derived GQCC bound {d_bound}")

    if has_s0:
        if mode_claim != "degenerate" or pure_to_claim != 1:
            raise ValueError(f"{wid}: GQCC with S0 != {{0}} must have mode='degenerate' and pure_to=1")
    else:
        if not (1 <= pure_to_claim <= min(pt_bound, d_claim)):
            raise ValueError(f"{wid}: pure_to={pure_to_claim} exceeds derived {min(pt_bound, d_claim)}")
        if mode_claim == "pure" and kt >= 1 and pure_to_claim < d_claim:
            raise ValueError(f"{wid}: mode='pure' inconsistent with pure_to={pure_to_claim} < d={d_claim}")
        if kt == 0 and (mode_claim != "pure" or pure_to_claim != d_claim):
            raise ValueError(f"{wid}: K == 0 requires mode='pure' and pure_to == d")

    fq_lin = _is_prime(q) or (allow_fq_linear_from_parents and all_parents_fq_lin)
    fam = "fq_linear_stabilizer" if fq_lin else "additive_stabilizer"
    return {
        "q": q,
        "n": nt,
        "k": kt,
        "d": d_claim,
        "pure_to": pure_to_claim,
        "mode": mode_claim,
        "family": fam,
        "parents": list(outer_cids),
    }


def verify_witness_record(
    wit: Any,
    *,
    available_cells: dict[str, dict[str, Any]],
    verified_chains: dict[str, dict[str, Any]],
) -> dict[str, Any]:
    """Verify any single Wave 3 Track 3 witness record fail-closed."""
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
    p, _ = _prime_power_factors(q)
    if n < 1 or not (0 <= k <= n) or not (2 <= d <= _quantum_singleton(n, k)):
        raise ValueError(f"{wid}: invalid (q,n,k,d)=({q},{n},{k},{d})")

    # --- Part B1: Cross-q rules ---
    if kind in (
        "cross_q_basis_expand",
        "cross_q_concat",
        "cross_q_bundled_concat",
        "cross_q_tower_punctured_basis_expand",
    ):
        outer_cid = wit.get("outer")
        inner_cid = wit.get("inner")
        oq, on, ok, od, opt, ofam = _verify_parent_cell(outer_cid, available_cells, f"{wid}.outer")
        iq, in_n, in_k, in_d, in_pt, ifam = _verify_parent_cell(inner_cid, available_cells, f"{wid}.inner")
        if iq != q:
            raise ValueError(f"{wid}: inner q={iq} != {q}")
        m = _is_power_of(oq, q)
        if m is None or m < 2:
            raise ValueError(f"{wid}: q_out={oq} is not a proper power of q={q}")
        pt_claim = _require_int(wit.get("pure_to"), f"{wid}.pure_to")
        mode_claim = wit.get("mode")
        if mode_claim not in ("pure", "degenerate"):
            raise ValueError(f"{wid}: invalid mode {mode_claim!r}")

        if kind == "cross_q_basis_expand":
            if set(wit.keys()) != {"id", "kind", "stage", "q", "n", "k", "d", "pure_to", "mode", "outer", "inner"}:
                raise ValueError(f"{wid}: keys mismatch")
            if in_n != m or in_k != m or in_d < 1 or n != m * on or k != m * ok or d > od:
                raise ValueError(f"{wid}: cross_q_basis_expand parameter violation")
            pt_max = d if ok == 0 else min(opt, d)
            if not (1 <= pt_claim <= pt_max):
                raise ValueError(f"{wid}: pure_to={pt_claim} > {pt_max}")
            if mode_claim == "pure" and ok >= 1 and pt_claim < d:
                raise ValueError(f"{wid}: inconsistent mode='pure'")
            if k == 0 and (mode_claim != "pure" or pt_claim != d):
                raise ValueError(f"{wid}: k=0 requires mode='pure' and pure_to==d")
            fq_lin = _is_prime(q) or (ofam in FQ_LINEAR_FAMILIES)
            fam = "fq_linear_stabilizer" if fq_lin else "additive_stabilizer"

        elif kind == "cross_q_concat":
            if set(wit.keys()) != {"id", "kind", "stage", "q", "n", "k", "d", "pure_to", "mode", "outer", "inner"}:
                raise ValueError(f"{wid}: keys mismatch")
            if ok < 1 or in_k != m or in_n <= m or in_d < 2 or n != on * in_n or k != ok * m or d > od * in_d:
                raise ValueError(f"{wid}: cross_q_concat parameter violation")
            if mode_claim != "degenerate":
                raise ValueError(f"{wid}: cross_q_concat must be degenerate")
            pt_max = min(in_pt, opt * in_d, d)
            if not (1 <= pt_claim <= pt_max):
                raise ValueError(f"{wid}: pure_to={pt_claim} > {pt_max}")
            fam = "fq_linear_stabilizer" if _is_prime(q) else "additive_stabilizer"

        elif kind == "cross_q_bundled_concat":
            if set(wit.keys()) != {"id", "kind", "stage", "q", "n", "k", "d", "pure_to", "mode", "outer", "inner", "r_bundle"}:
                raise ValueError(f"{wid}: keys mismatch")
            rb = _require_int(wit["r_bundle"], f"{wid}.r_bundle")
            if rb < 2 or ok < 1 or on % rb != 0 or in_k != rb * m or in_n <= in_k or in_d < 2:
                raise ValueError(f"{wid}: cross_q_bundled_concat parameter violation")
            blocks = on // rb
            d_blk = (od + rb - 1) // rb
            if n != blocks * in_n or k != ok * m or d > d_blk * in_d:
                raise ValueError(f"{wid}: cross_q_bundled_concat derived mismatch")
            if mode_claim != "degenerate":
                raise ValueError(f"{wid}: cross_q_bundled_concat must be degenerate")
            pt_blk = (opt + rb - 1) // rb
            pt_max = min(in_pt, pt_blk * in_d, d)
            if not (1 <= pt_claim <= pt_max):
                raise ValueError(f"{wid}: pure_to={pt_claim} > {pt_max}")
            fam = "fq_linear_stabilizer" if _is_prime(q) else "additive_stabilizer"

        else:  # cross_q_tower_punctured_basis_expand
            if set(wit.keys()) != {
                "id", "kind", "stage", "q", "n", "k", "d", "pure_to", "mode",
                "outer", "inner", "via_q", "puncture_steps",
            }:
                raise ValueError(f"{wid}: keys mismatch")
            via_q = _require_int(wit["via_q"], f"{wid}.via_q")
            p_steps = _require_int(wit["puncture_steps"], f"{wid}.puncture_steps")
            m_out = _is_power_of(oq, via_q)
            m_in = _is_power_of(via_q, q)
            if ok != 0 or k != 0 or m_out is None or m_out < 2 or m_in is None or m_in < 2:
                raise ValueError(f"{wid}: invalid tower parameters")
            if in_n != m_out * m_in or in_k != m_out * m_in or not (1 <= p_steps < m_out):
                raise ValueError(f"{wid}: invalid tower inner/steps")
            if n != m_in * (m_out * on - p_steps) or d > od - p_steps or mode_claim != "pure" or pt_claim != d:
                raise ValueError(f"{wid}: tower derived mismatch")
            fq_lin = _is_prime(q) or (ofam in FQ_LINEAR_FAMILIES)
            fam = "fq_linear_stabilizer" if fq_lin else "additive_stabilizer"

        return {
            "q": q, "n": n, "k": k, "d": d, "pure_to": pt_claim, "mode": mode_claim,
            "family": fam, "parents": [outer_cid, inner_cid],
        }

    # --- Part B2: Concrete Matrix/Cyclic GQCC ---
    if kind == "gqcc_symplectic":
        expected_keys = {"id", "kind", "stage", "q", "n", "k", "d", "pure_to", "mode", "chain_id", "outer_parents"}
        if set(wit.keys()) != expected_keys:
            raise ValueError(f"{wid}: keys mismatch {sorted(wit.keys())}")
        ch_id = wit["chain_id"]
        if not isinstance(ch_id, str) or ch_id not in verified_chains:
            raise ValueError(f"{wid}: unknown GQCC chain_id {ch_id!r}")
        ch = verified_chains[ch_id]
        if ch["q"] != q:
            raise ValueError(f"{wid}: chain q={ch['q']} != {q}")
        pt_claim = _require_int(wit["pure_to"], f"{wid}.pure_to")
        mode_claim = wit["mode"]
        if mode_claim not in ("pure", "degenerate"):
            raise ValueError(f"{wid}: invalid mode {mode_claim!r}")
        return _check_gqcc_outer_math(
            wid=wid, q=q, n_in=ch["n_in"], has_s0=ch["has_s0"],
            deltas=ch["deltas"], ds=ch["ds"], outer_cids=wit["outer_parents"],
            available_cells=available_cells, n_claim=n, k_claim=k, d_claim=d,
            pure_to_claim=pt_claim, mode_claim=mode_claim,
            allow_fq_linear_from_parents=False,
        )

    # --- Part B3: Reed-Solomon / Vandermonde Multi-Level GQCC (S0 == {0}, q >= 3) ---
    if kind == "gqcc_rs":
        expected_keys = {"id", "kind", "stage", "q", "n", "k", "d", "pure_to", "mode", "n_in", "deltas", "outer_parents"}
        if set(wit.keys()) != expected_keys:
            raise ValueError(f"{wid}: keys mismatch {sorted(wit.keys())}")
        n_in = _require_int(wit["n_in"], f"{wid}.n_in")
        if q < 3 or not (2 <= n_in <= q - 1):
            raise ValueError(f"{wid}: gqcc_rs requires q >= 3 and 2 <= n_in <= q - 1, got q={q}, n_in={n_in}")
        raw_deltas = wit["deltas"]
        if not isinstance(raw_deltas, list) or len(raw_deltas) < 2:
            raise ValueError(f"{wid}: deltas must be a list of >= 2 positive ints")
        deltas = [_require_int(x, f"{wid}.deltas[{i}]") for i, x in enumerate(raw_deltas)]
        if any(x < 1 for x in deltas) or sum(deltas) != n_in:
            raise ValueError(f"{wid}: invalid deltas={deltas} for n_in={n_in}")
        ds: list[int] = []
        acc = 0
        for dlt in deltas:
            ds.append(acc + 1)
            acc += dlt
        pt_claim = _require_int(wit["pure_to"], f"{wid}.pure_to")
        mode_claim = wit["mode"]
        if mode_claim not in ("pure", "degenerate"):
            raise ValueError(f"{wid}: invalid mode {mode_claim!r}")
        return _check_gqcc_outer_math(
            wid=wid, q=q, n_in=n_in, has_s0=False,
            deltas=deltas, ds=ds, outer_cids=wit["outer_parents"],
            available_cells=available_cells, n_claim=n, k_claim=k, d_claim=d,
            pure_to_claim=pt_claim, mode_claim=mode_claim,
            allow_fq_linear_from_parents=True,
        )

    # --- Part A1: Hermitian Constacyclic (with HT/Roos/vLW & optional q=2 extended) ---
    if kind == "cyclic_vlw_hermitian":
        expected_keys = {"id", "kind", "stage", "q", "n", "k", "d", "pure", "n_cyc", "r", "extended", "Z", "cert"}
        if set(wit.keys()) != expected_keys:
            raise ValueError(f"{wid}: keys mismatch {sorted(wit.keys())}")
        pure = _require_bool(wit["pure"], f"{wid}.pure")
        n_cyc = _require_int(wit["n_cyc"], f"{wid}.n_cyc")
        r_tw = _require_int(wit["r"], f"{wid}.r")
        extended = _require_bool(wit["extended"], f"{wid}.extended")
        if not pure or n_cyc < 2 or math.gcd(n_cyc, p) != 1 or r_tw < 1 or (q + 1) % r_tw != 0:
            raise ValueError(f"{wid}: invalid header/twist")
        if extended:
            if q != 2 or r_tw != 1 or n != n_cyc + 1:
                raise ValueError(f"{wid}: extended Hermitian requires q=2, r=1, n=n_cyc+1")
        elif n != n_cyc:
            raise ValueError(f"{wid}: n != n_cyc")
        n_mod = r_tw * n_cyc
        Z = _validate_defining_set(wit["Z"], f"{wid}.Z", modulus=n_mod, mult=q * q, residue_mod=(r_tw, 1 % r_tw))
        if extended and 0 in Z:
            raise ValueError(f"{wid}: extended Hermitian requires 0 not in Z")
        if Z & {(-q * z) % n_mod for z in Z}:
            raise ValueError(f"{wid}: Hermitian dual containment violated")
        exp_k = (n_cyc - 1 - 2 * len(Z)) if extended else (n_cyc - 2 * len(Z))
        if exp_k < 0 or k != exp_k:
            raise ValueError(f"{wid}: k={k} != {exp_k}")
        d_cert = verify_distance_cert(wit["cert"], f"{wid}.cert", zeros=Z, n_len=n_cyc, mult=q * q, step=r_tw)
        if d > d_cert:
            raise ValueError(f"{wid}: d={d} > certified {d_cert}")
        return {"q": q, "n": n, "k": k, "d": d, "pure_to": d, "mode": "pure", "family": "fq2_hermitian", "parents": []}

    # --- Part A2: Symmetric/Asymmetric CSS Cyclic (with HT/Roos/vLW & optional q=2 extended) ---
    if kind == "cyclic_vlw_css":
        expected_keys = {"id", "kind", "stage", "q", "n", "k", "d", "pure", "n_cyc", "extended", "Z_1", "Z_2", "cert1", "cert2"}
        if set(wit.keys()) != expected_keys:
            raise ValueError(f"{wid}: keys mismatch {sorted(wit.keys())}")
        pure = _require_bool(wit["pure"], f"{wid}.pure")
        n_cyc = _require_int(wit["n_cyc"], f"{wid}.n_cyc")
        extended = _require_bool(wit["extended"], f"{wid}.extended")
        if not pure or n_cyc < 2 or math.gcd(n_cyc, p) != 1:
            raise ValueError(f"{wid}: invalid n_cyc")
        if extended:
            if q != 2 or n != n_cyc + 1:
                raise ValueError(f"{wid}: extended CSS requires q=2, n=n_cyc+1")
        elif n != n_cyc:
            raise ValueError(f"{wid}: n != n_cyc")
        Z1 = _validate_defining_set(wit["Z_1"], f"{wid}.Z_1", modulus=n_cyc, mult=q)
        Z2 = _validate_defining_set(wit["Z_2"], f"{wid}.Z_2", modulus=n_cyc, mult=q)
        if extended and (0 in Z1 or 0 in Z2):
            raise ValueError(f"{wid}: extended CSS requires 0 not in Z_1, Z_2")
        if Z1 & {(-z) % n_cyc for z in Z2}:
            raise ValueError(f"{wid}: CSS orthogonality violated")
        exp_k = n_cyc - len(Z1) - len(Z2) - (1 if extended else 0)
        if exp_k < 0 or k != exp_k:
            raise ValueError(f"{wid}: k={k} != {exp_k}")
        d1 = verify_distance_cert(wit["cert1"], f"{wid}.cert1", zeros=Z1, n_len=n_cyc, mult=q, step=1)
        d2 = verify_distance_cert(wit["cert2"], f"{wid}.cert2", zeros=Z2, n_len=n_cyc, mult=q, step=1)
        if extended:
            d1 += d1 & 1
            d2 += d2 & 1
        if d > min(d1, d2):
            raise ValueError(f"{wid}: d={d} > {min(d1, d2)}")
        return {"q": q, "n": n, "k": k, "d": d, "pure_to": d, "mode": "pure", "family": "css", "parents": []}

    # --- Part A3: Hamada (2008) / Steane (1999) Enlargement (HT/Roos/vLW + optional q=2 extended) ---
    if kind == "steane_vlw_cyclic":
        expected_keys = {"id", "kind", "stage", "q", "n", "k", "d", "pure", "n_cyc", "extended", "Z_1", "Z_2", "cert1", "cert2"}
        if set(wit.keys()) != expected_keys:
            raise ValueError(f"{wid}: keys mismatch {sorted(wit.keys())}")
        pure = _require_bool(wit["pure"], f"{wid}.pure")
        n_cyc = _require_int(wit["n_cyc"], f"{wid}.n_cyc")
        extended = _require_bool(wit["extended"], f"{wid}.extended")
        if not pure or n_cyc < 3 or math.gcd(n_cyc, p) != 1:
            raise ValueError(f"{wid}: invalid n_cyc")
        if extended:
            if q != 2 or n != n_cyc + 1:
                raise ValueError(f"{wid}: extended Steane requires q=2, n=n_cyc+1")
        elif n != n_cyc:
            raise ValueError(f"{wid}: n != n_cyc")
        Z2 = _validate_defining_set(wit["Z_2"], f"{wid}.Z_2", modulus=n_cyc, mult=q, allow_empty=False)
        Z1 = _validate_defining_set(wit["Z_1"], f"{wid}.Z_1", modulus=n_cyc, mult=q, allow_empty=True)
        if not (Z1 < Z2) or (len(Z2) - len(Z1)) < 2:
            raise ValueError(f"{wid}: require Z_1 < Z_2 with |Z_2| - |Z_1| >= 2")
        if extended and (0 in Z2):
            raise ValueError(f"{wid}: extended Steane requires 0 not in Z_2")
        if Z2 & {(-z) % n_cyc for z in Z2}:
            raise ValueError(f"{wid}: Euclidean dual containment Z_2 cap (-Z_2) == empty violated")
        exp_k = n_cyc - len(Z1) - len(Z2) - (1 if extended else 0)
        if exp_k < 2 or k != exp_k:
            raise ValueError(f"{wid}: k={k} != expected {exp_k} (must be >= 2)")
        d2 = verify_distance_cert(wit["cert2"], f"{wid}.cert2", zeros=Z2, n_len=n_cyc, mult=q, step=1)
        if not Z1:
            if wit["cert1"] is not None:
                raise ValueError(f"{wid}: cert1 must be null when Z_1 is empty")
            d1 = 1
        else:
            d1 = verify_distance_cert(wit["cert1"], f"{wid}.cert1", zeros=Z1, n_len=n_cyc, mult=q, step=1)
        if extended:
            d1 += d1 & 1
            d2 += d2 & 1
        d_bound = min(d2, _ceil_steane_factor(q, d1))
        if d > d_bound:
            raise ValueError(f"{wid}: d={d} > Steane enlargement bound {d_bound}")
        return {"q": q, "n": n, "k": k, "d": d, "pure_to": d, "mode": "pure", "family": "fq_linear_stabilizer", "parents": []}

    # --- Part A4: Generalized Non-SO Hermitian Plotkin ---
    # Realized for all q (even and odd) via P_alpha = {(u, alpha*u + v) : u in C_1, v in C_2}
    # with alpha in F_{q^2}^* chosen so alpha^{q+1} = -1 (surjectivity of norm), giving
    # P_alpha^{perp_H} <= P_alpha from Z_1 <= Z_2 and Z_2 cap (-q*Z_1) == empty.
    if kind == "plotkin_hermitian_general":
        expected_keys = {"id", "kind", "stage", "q", "n", "k", "d", "pure", "n_base", "r", "Z_1", "Z_2", "cert1", "cert2"}
        if set(wit.keys()) != expected_keys:
            raise ValueError(f"{wid}: keys mismatch {sorted(wit.keys())}")
        pure = _require_bool(wit["pure"], f"{wid}.pure")
        n_base = _require_int(wit["n_base"], f"{wid}.n_base")
        r_tw = _require_int(wit["r"], f"{wid}.r")
        if not pure or n_base < 2 or n != 2 * n_base or math.gcd(n_base, p) != 1 or r_tw < 1 or (q + 1) % r_tw != 0:
            raise ValueError(f"{wid}: invalid plotkin_hermitian_general parameters")
        n_mod = r_tw * n_base
        Z1 = _validate_defining_set(wit["Z_1"], f"{wid}.Z_1", modulus=n_mod, mult=q * q, residue_mod=(r_tw, 1 % r_tw))
        Z2 = _validate_defining_set(wit["Z_2"], f"{wid}.Z_2", modulus=n_mod, mult=q * q, residue_mod=(r_tw, 1 % r_tw))
        if not (Z1 <= Z2):
            raise ValueError(f"{wid}: require Z_1 <= Z_2")
        if Z2 & {(-q * z) % n_mod for z in Z1}:
            raise ValueError(f"{wid}: Hermitian Plotkin orthogonality Z_2 cap (-q*Z_1) == empty violated")
        exp_k = 2 * n_base - 2 * len(Z1) - 2 * len(Z2)
        if exp_k < 0 or k != exp_k:
            raise ValueError(f"{wid}: k={k} != {exp_k}")
        d1 = verify_distance_cert(wit["cert1"], f"{wid}.cert1", zeros=Z1, n_len=n_base, mult=q * q, step=r_tw)
        d2 = verify_distance_cert(wit["cert2"], f"{wid}.cert2", zeros=Z2, n_len=n_base, mult=q * q, step=r_tw)
        if d > min(2 * d1, d2):
            raise ValueError(f"{wid}: d={d} > min(2*d1, d2)={min(2 * d1, d2)}")
        return {"q": q, "n": n, "k": k, "d": d, "pure_to": d, "mode": "pure", "family": "fq2_hermitian", "parents": []}

    # --- Part A5: Generalized Asymmetric/Extended CSS Plotkin ---
    # Realized for all q via C = {(u, u+v) : u in C_1, v in C_2} and D = {(-w+y, w) : w in D_1, y in D_2},
    # where C^perp = {(r-s, s)} <= D follows from Z_d1 cap (-Z_c2) == empty and Z_d2 cap (-Z_c1) == empty.
    if kind == "plotkin_css_general":
        expected_keys = {
            "id", "kind", "stage", "q", "n", "k", "d", "pure",
            "n_base", "extended", "Z_c1", "Z_c2", "Z_d1", "Z_d2",
            "cert_c1", "cert_c2", "cert_d1", "cert_d2",
        }
        if set(wit.keys()) != expected_keys:
            raise ValueError(f"{wid}: keys mismatch {sorted(wit.keys())}")
        pure = _require_bool(wit["pure"], f"{wid}.pure")
        n_base = _require_int(wit["n_base"], f"{wid}.n_base")
        extended = _require_bool(wit["extended"], f"{wid}.extended")
        if not pure or n_base < 2 or math.gcd(n_base, p) != 1:
            raise ValueError(f"{wid}: invalid n_base")
        if extended:
            if q != 2 or n != 2 * (n_base + 1):
                raise ValueError(f"{wid}: extended CSS Plotkin requires q=2, n=2*(n_base+1)")
        elif n != 2 * n_base:
            raise ValueError(f"{wid}: n != 2*n_base")
        Zc1 = _validate_defining_set(wit["Z_c1"], f"{wid}.Z_c1", modulus=n_base, mult=q)
        Zc2 = _validate_defining_set(wit["Z_c2"], f"{wid}.Z_c2", modulus=n_base, mult=q)
        Zd1 = _validate_defining_set(wit["Z_d1"], f"{wid}.Z_d1", modulus=n_base, mult=q)
        Zd2 = _validate_defining_set(wit["Z_d2"], f"{wid}.Z_d2", modulus=n_base, mult=q)
        if extended and (0 in Zc1 or 0 in Zc2 or 0 in Zd1 or 0 in Zd2):
            raise ValueError(f"{wid}: extended CSS Plotkin requires 0 not in defining sets")
        neg_Zc1 = {(-z) % n_base for z in Zc1}
        neg_Zc2 = {(-z) % n_base for z in Zc2}
        if (Zd1 & neg_Zc1) or (Zd1 & neg_Zc2) or (Zd2 & neg_Zc1):
            raise ValueError(f"{wid}: CSS Plotkin orthogonality violated")
        exp_k = (2 * n_base - 2 if extended else 2 * n_base) - len(Zc1) - len(Zc2) - len(Zd1) - len(Zd2)
        if exp_k < 0 or k != exp_k:
            raise ValueError(f"{wid}: k={k} != {exp_k}")
        dc1 = verify_distance_cert(wit["cert_c1"], f"{wid}.cert_c1", zeros=Zc1, n_len=n_base, mult=q, step=1)
        dc2 = verify_distance_cert(wit["cert_c2"], f"{wid}.cert_c2", zeros=Zc2, n_len=n_base, mult=q, step=1)
        dd1 = verify_distance_cert(wit["cert_d1"], f"{wid}.cert_d1", zeros=Zd1, n_len=n_base, mult=q, step=1)
        dd2 = verify_distance_cert(wit["cert_d2"], f"{wid}.cert_d2", zeros=Zd2, n_len=n_base, mult=q, step=1)
        if extended:
            dc1 += dc1 & 1
            dc2 += dc2 & 1
            dd1 += dd1 & 1
            dd2 += dd2 & 1
        d_bd = min(2 * dc1, dc2, 2 * dd1, dd2)
        if d > d_bd:
            raise ValueError(f"{wid}: d={d} > {d_bd}")
        return {"q": q, "n": n, "k": k, "d": d, "pure_to": d, "mode": "pure", "family": "css", "parents": []}

    # --- Part A6: Deep Catalytic Construction X with a verified auxiliary code ---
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
            if n_0 < 2 or math.gcd(n_0, p) != 1 or r_tw < 1 or (q + 1) % r_tw != 0:
                raise ValueError(f"{wid}: invalid n_0/r")
            n_mod = r_tw * n_0
            Z_0 = _validate_defining_set(wit["Z_0"], f"{wid}.Z_0", modulus=n_mod, mult=q * q, residue_mod=(r_tw, 1 % r_tw))
            ov = Z_0 & {(-q * z) % n_mod for z in Z_0}
            e = len(ov)
            if e < 1:
                raise ValueError(f"{wid}: require defect e >= 1")
            d0 = verify_distance_cert(wit["cert0"], f"{wid}.cert0", zeros=Z_0, n_len=n_0, mult=q * q, step=r_tw)
            Z_clean = Z_0 - ov
            if not Z_clean:
                if wit["cert_clean"] is not None:
                    raise ValueError(f"{wid}: cert_clean must be null when Z_clean is empty")
                d_clean = 1
            else:
                d_clean = verify_distance_cert(wit["cert_clean"], f"{wid}.cert_clean", zeros=Z_clean, n_len=n_0, mult=q * q, step=r_tw)
            exp_k = n_0 - 2 * len(Z_0) + e
        elif sub == "css":
            exp_keys = {
                "id", "kind", "stage", "submode", "q", "n", "k", "d", "pure_to", "mode",
                "n_0", "Z_1", "Z_2", "cert1", "cert2", "cert1_clean", "cert2_clean", "aux_cell_id",
            }
            if set(wit.keys()) != exp_keys:
                raise ValueError(f"{wid}: keys mismatch {sorted(wit.keys())}")
            n_0 = _require_int(wit["n_0"], f"{wid}.n_0")
            if n_0 < 2 or math.gcd(n_0, p) != 1:
                raise ValueError(f"{wid}: invalid n_0")
            Z1 = _validate_defining_set(wit["Z_1"], f"{wid}.Z_1", modulus=n_0, mult=q)
            Z2 = _validate_defining_set(wit["Z_2"], f"{wid}.Z_2", modulus=n_0, mult=q)
            neg_Z2 = {(-z) % n_0 for z in Z2}
            neg_Z1 = {(-z) % n_0 for z in Z1}
            ov1 = Z1 & neg_Z2
            e = len(ov1)
            if e < 1:
                raise ValueError(f"{wid}: require defect e >= 1")
            d0 = min(
                verify_distance_cert(wit["cert1"], f"{wid}.cert1", zeros=Z1, n_len=n_0, mult=q, step=1),
                verify_distance_cert(wit["cert2"], f"{wid}.cert2", zeros=Z2, n_len=n_0, mult=q, step=1),
            )
            Z1c, Z2c = Z1 - neg_Z2, Z2 - neg_Z1
            d1c = 1 if not Z1c else verify_distance_cert(wit["cert1_clean"], f"{wid}.cert1_clean", zeros=Z1c, n_len=n_0, mult=q, step=1)
            if not Z1c and wit["cert1_clean"] is not None:
                raise ValueError(f"{wid}: cert1_clean must be null")
            d2c = 1 if not Z2c else verify_distance_cert(wit["cert2_clean"], f"{wid}.cert2_clean", zeros=Z2c, n_len=n_0, mult=q, step=1)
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
            na, da = e, 1
            if n != n_0 + na or exp_k < 0 or k != exp_k or d > min(d0, d_clean + 1):
                raise ValueError(f"{wid}: identity CX mismatch")
            if mode_claim != "pure" or pt_claim != d:
                raise ValueError(f"{wid}: identity CX should be pure with pure_to == d")
            return {
                "q": q, "n": n, "k": k, "d": d, "pure_to": d, "mode": "pure",
                "family": "fq_linear_stabilizer", "parents": [],
            }
        aq, na, ka, da, apt, afam = _verify_parent_cell(aux_id, available_cells, f"{wid}.aux")
        if aq != q or ka < e:
            raise ValueError(f"{wid}: aux {aux_id} incompatible (aq={aq}, ka={ka}, e={e})")
        if n != n_0 + na or exp_k < 1 or k != exp_k:
            raise ValueError(f"{wid}: non-identity CX requires k >= 1 and n == n_0 + n_a")
        if mode_claim != "degenerate" or pt_claim != 1:
            raise ValueError(f"{wid}: non-identity auxiliary CX must have mode='degenerate', pure_to=1")
        if d > min(d0, d_clean + da):
            raise ValueError(f"{wid}: d={d} > min(d0={d0}, d_clean+da={d_clean + da})")
        fq_lin = _is_prime(q) or (afam in FQ_LINEAR_FAMILIES)
        return {
            "q": q, "n": n, "k": k, "d": d, "pure_to": 1, "mode": "degenerate",
            "family": "fq_linear_stabilizer" if fq_lin else "additive_stabilizer",
            "parents": [aux_id],
        }

    # --- Part A7: Two-Auxiliary Construction X4 with verified auxiliary codes ---
    if kind == "cx4_lab_aux":
        sub = wit.get("submode")
        if sub == "hermitian":
            exp_keys = {
                "id", "kind", "stage", "submode", "q", "n", "k", "d", "pure_to", "mode",
                "n_0", "r", "Z_0", "E_1", "cert0", "cert1", "cert2", "cert_clean",
                "aux1_cell_id", "aux2_cell_id",
            }
            if set(wit.keys()) != exp_keys:
                raise ValueError(f"{wid}: keys mismatch {sorted(wit.keys())}")
            n_0 = _require_int(wit["n_0"], f"{wid}.n_0")
            r_tw = _require_int(wit["r"], f"{wid}.r")
            if n_0 < 2 or math.gcd(n_0, p) != 1 or r_tw < 1 or (q + 1) % r_tw != 0:
                raise ValueError(f"{wid}: invalid n_0/r")
            n_mod = r_tw * n_0
            Z_0 = _validate_defining_set(wit["Z_0"], f"{wid}.Z_0", modulus=n_mod, mult=q * q, residue_mod=(r_tw, 1 % r_tw))
            ov = Z_0 & {(-q * z) % n_mod for z in Z_0}
            E_1 = _validate_defining_set(wit["E_1"], f"{wid}.E_1", modulus=n_mod, mult=q * q, residue_mod=(r_tw, 1 % r_tw))
            if not (E_1 < ov) or not E_1:
                raise ValueError(f"{wid}: E_1 must be a non-empty proper subset of overlap S_ov")
            if {(-q * z) % n_mod for z in E_1} != E_1:
                raise ValueError(f"{wid}: E_1 must be closed under -q mod {n_mod} for orthogonal splitting")
            E_2 = ov - E_1
            e1, e2 = len(E_1), len(E_2)
            exp_k = n_0 - 2 * len(Z_0) + e1 + e2
            if exp_k < 1 or k != exp_k:
                raise ValueError(f"{wid}: X4 requires k = {exp_k} >= 1")
            d0 = verify_distance_cert(wit["cert0"], f"{wid}.cert0", zeros=Z_0, n_len=n_0, mult=q * q, step=r_tw)
            Z_1 = Z_0 - E_1
            Z_2 = Z_0 - E_2
            Z_clean = Z_0 - ov
            d1 = 1 if not Z_1 else verify_distance_cert(wit["cert1"], f"{wid}.cert1", zeros=Z_1, n_len=n_0, mult=q * q, step=r_tw)
            if not Z_1 and wit["cert1"] is not None:
                raise ValueError(f"{wid}: cert1 must be null")
            d2 = 1 if not Z_2 else verify_distance_cert(wit["cert2"], f"{wid}.cert2", zeros=Z_2, n_len=n_0, mult=q * q, step=r_tw)
            if not Z_2 and wit["cert2"] is not None:
                raise ValueError(f"{wid}: cert2 must be null")
            d_clean = 1 if not Z_clean else verify_distance_cert(wit["cert_clean"], f"{wid}.cert_clean", zeros=Z_clean, n_len=n_0, mult=q * q, step=r_tw)
            if not Z_clean and wit["cert_clean"] is not None:
                raise ValueError(f"{wid}: cert_clean must be null")
        elif sub == "css":
            exp_keys = {
                "id", "kind", "stage", "submode", "q", "n", "k", "d", "pure_to", "mode",
                "n_0", "Z_1", "Z_2", "E_1",
                "cert0_1", "cert0_2", "cert1_1", "cert1_2", "cert2_1", "cert2_2", "certc_1", "certc_2",
                "aux1_cell_id", "aux2_cell_id",
            }
            if set(wit.keys()) != exp_keys:
                raise ValueError(f"{wid}: keys mismatch {sorted(wit.keys())}")
            n_0 = _require_int(wit["n_0"], f"{wid}.n_0")
            if n_0 < 2 or math.gcd(n_0, p) != 1:
                raise ValueError(f"{wid}: invalid n_0")
            Z1 = _validate_defining_set(wit["Z_1"], f"{wid}.Z_1", modulus=n_0, mult=q)
            Z2 = _validate_defining_set(wit["Z_2"], f"{wid}.Z_2", modulus=n_0, mult=q)
            ov1 = Z1 & {(-z) % n_0 for z in Z2}
            E11 = _validate_defining_set(wit["E_1"], f"{wid}.E_1", modulus=n_0, mult=q)
            if not (E11 < ov1) or not E11:
                raise ValueError(f"{wid}: E_1 must be a non-empty proper subset of CSS overlap")
            E12 = ov1 - E11
            E21 = {(-z) % n_0 for z in E11}
            E22 = {(-z) % n_0 for z in E12}
            ov2 = E21 | E22
            e1, e2 = len(E11), len(E12)
            exp_k = n_0 - len(Z1) - len(Z2) + e1 + e2
            if exp_k < 1 or k != exp_k:
                raise ValueError(f"{wid}: CSS X4 requires k = {exp_k} >= 1")

            def _css_pair_d(za: set[int], zb: set[int], ca: Any, cb: Any, tag: str) -> int:
                da_v = 1 if not za else verify_distance_cert(ca, f"{wid}.{tag}_1", zeros=za, n_len=n_0, mult=q, step=1)
                if not za and ca is not None:
                    raise ValueError(f"{wid}.{tag}_1 must be null")
                db_v = 1 if not zb else verify_distance_cert(cb, f"{wid}.{tag}_2", zeros=zb, n_len=n_0, mult=q, step=1)
                if not zb and cb is not None:
                    raise ValueError(f"{wid}.{tag}_2 must be null")
                return min(da_v, db_v)

            d0 = _css_pair_d(Z1, Z2, wit["cert0_1"], wit["cert0_2"], "cert0")
            d1 = _css_pair_d(Z1 - E11, Z2 - E21, wit["cert1_1"], wit["cert1_2"], "cert1")
            d2 = _css_pair_d(Z1 - E12, Z2 - E22, wit["cert2_1"], wit["cert2_2"], "cert2")
            d_clean = _css_pair_d(Z1 - ov1, Z2 - ov2, wit["certc_1"], wit["certc_2"], "certc")
        else:
            raise ValueError(f"{wid}: unsupported cx4_lab_aux submode {sub!r}")

        parents: list[str] = []
        all_fq_lin = True

        def resolve_aux(aux_id: Any, e_req: int, tag: str) -> tuple[int, int]:
            nonlocal all_fq_lin
            if aux_id == "identity":
                return e_req, 1
            aq, na, ka, da, _, afam = _verify_parent_cell(aux_id, available_cells, f"{wid}.{tag}")
            if aq != q or ka < e_req:
                raise ValueError(f"{wid}.{tag}: aux {aux_id} incompatible (aq={aq}, ka={ka}, e={e_req})")
            if afam not in FQ_LINEAR_FAMILIES and not _is_prime(q):
                all_fq_lin = False
            parents.append(aux_id)
            return na, da

        na1, da1 = resolve_aux(wit["aux1_cell_id"], e1, "aux1")
        na2, da2 = resolve_aux(wit["aux2_cell_id"], e2, "aux2")
        if n != n_0 + na1 + na2:
            raise ValueError(f"{wid}: n={n} != n_0 + na1 + na2 = {n_0 + na1 + na2}")
        d_bound = min(d0, d1 + da1, d2 + da2, d_clean + da1 + da2)
        if d > d_bound:
            raise ValueError(f"{wid}: d={d} > X4 bound {d_bound}")
        pt_claim = _require_int(wit["pure_to"], f"{wid}.pure_to")
        mode_claim = wit["mode"]
        if mode_claim != "degenerate" or pt_claim != 1:
            raise ValueError(f"{wid}: cx4_lab_aux must have mode='degenerate', pure_to=1")
        fq_lin = _is_prime(q) or all_fq_lin
        return {
            "q": q, "n": n, "k": k, "d": d, "pure_to": 1, "mode": "degenerate",
            "family": "fq_linear_stabilizer" if fq_lin else "additive_stabilizer",
            "parents": parents,
        }

    raise ValueError(f"{wid}: unsupported witness kind {kind!r}")
