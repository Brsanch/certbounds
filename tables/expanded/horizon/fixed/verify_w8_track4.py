"""Exact stabilizer construction checks for w8 track4."""

from __future__ import annotations
import functools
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

VALID_SUBKINDS: frozenset[str] = frozenset({
    "f2_type2_dc",
    "f2_type2_bdc",
    "f2_type2_4c",
    "f4_herm_dc",
    "f4_herm_cdc",
    "f4_herm_bdc",
    "f4_herm_4c",
    "f3_type3_ndc",
    "f3_type3_bdc",
    "f3_type3_4c",
    "f9_herm_dc",
    "f9_herm_cdc",
    "f9_herm_bdc",
    "f9_herm_4c",
})

WITNESS_ID_RE = re.compile(r"^[a-z0-9][a-z0-9_-]{1,63}$")

_HAS_BIT_COUNT: bool = hasattr(int, "bit_count")

_POP16: tuple[int, ...] = tuple(bin(i).count("1") for i in range(65536))


def _popcount_fallback(x: int) -> int:
    c = 0
    while x:
        c += _POP16[x & 65535]
        x >>= 16
    return c


_popcount = int.bit_count if _HAS_BIT_COUNT else _popcount_fallback


def _is_strict_int(val: Any) -> bool:
    return isinstance(val, int) and not isinstance(val, bool)


def _require_int(val: Any, name: str) -> int:
    if not _is_strict_int(val):
        raise ValueError(f"{name}: expected strict int, got {type(val).__name__}")
    return int(val)


def _require_bool(val: Any, name: str) -> bool:
    if not isinstance(val, bool):
        raise ValueError(f"{name}: expected strict bool, got {type(val).__name__}")
    return val


def _quantum_singleton(n: int, k: int) -> int:
    return (n - k) // 2 + 1


def _parse_hex_mask(raw: Any, ell: int, name: str) -> int:
    if not isinstance(raw, str) or not raw:
        raise ValueError(f"{name}: expected non-empty hex string")
    try:
        val = int(raw, 16)
    except ValueError as exc:
        raise ValueError(f"{name}: invalid hex string {raw!r}") from exc
    if val < 0 or val >= (1 << ell):
        raise ValueError(f"{name}: hex value {raw!r} outside [0, 2^{ell})")
    return val


def _parse_f9_coeffs(raw: Any, ell: int, name: str) -> list[int]:
    if not isinstance(raw, list) or len(raw) != ell:
        raise ValueError(f"{name}: expected list of {ell} F_9 coefficients")
    out = [_require_int(c, f"{name}[{i}]") for i, c in enumerate(raw)]
    if any(not (0 <= c < 9) for c in out):
        raise ValueError(f"{name}: F_9 coefficient outside 0..8")
    return out


_F9_ADD: tuple[tuple[int, ...], ...] = tuple(
    tuple(((a % 3 + b % 3) % 3) + 3 * ((a // 3 + b // 3) % 3) for b in range(9))
    for a in range(9)
)

_F9_MUL: tuple[tuple[int, ...], ...] = tuple(
    tuple(
        (((a % 3) * (b % 3) - (a // 3) * (b // 3)) % 3)
        + 3 * (((a % 3) * (b // 3) + (a // 3) * (b % 3)) % 3)
        for b in range(9)
    )
    for a in range(9)
)

_F9_CONJ: tuple[int, ...] = tuple((a % 3) + 3 * ((-(a // 3)) % 3) for a in range(9))

_F9_NEG: tuple[int, ...] = tuple(((-(a % 3)) % 3) + 3 * ((-(a // 3)) % 3) for a in range(9))

_F9_NORM: tuple[int, ...] = tuple(_F9_MUL[a][_F9_CONJ[a]] for a in range(9))

_F9_INV: tuple[int, ...] = tuple(
    0 if a == 0 else next(b for b in range(1, 9) if _F9_MUL[a][b] == 1)
    for a in range(9)
)

_F4_MUL: tuple[tuple[int, ...], ...] = (
    (0, 0, 0, 0),
    (0, 1, 2, 3),
    (0, 2, 3, 1),
    (0, 3, 1, 2),
)

_F4_CONJ: tuple[int, ...] = (0, 1, 3, 2)

_F4_INV: tuple[int, ...] = (0, 1, 3, 2)


def _rotl_bits(x: int, s: int, ell: int, mask: int) -> int:
    if s == 0:
        return x
    return ((x << s) | (x >> (ell - s))) & mask


def _f3_crot(p1: int, p2: int, s: int, ell: int, mask: int, lam: int) -> tuple[int, int]:
    if s == 0:
        return p1, p2
    l1 = (p1 << s) & mask
    l2 = (p2 << s) & mask
    h1 = p1 >> (ell - s)
    h2 = p2 >> (ell - s)
    if lam == 1:
        return l1 | h1, l2 | h2
    return l1 | h2, l2 | h1


def _f3_add_bits(a1: int, a2: int, b1: int, b2: int, mask: int) -> tuple[int, int]:
    a0 = (~(a1 | a2)) & mask
    b0 = (~(b1 | b2)) & mask
    r1 = (a1 & b0) | (a0 & b1) | (a2 & b2)
    r2 = (a2 & b0) | (a0 & b2) | (a1 & b1)
    return r1, r2


def _f3_dot_bits(a1: int, a2: int, b1: int, b2: int) -> int:
    return (_popcount((a1 & b1) | (a2 & b2)) - _popcount((a1 & b2) | (a2 & b1))) % 3


def _f4_crot(lo: int, hi: int, s: int, ell: int, mask: int, lam: int) -> tuple[int, int]:
    if s == 0:
        return lo, hi
    l_lo = (lo << s) & mask
    l_hi = (hi << s) & mask
    h_lo = lo >> (ell - s)
    h_hi = hi >> (ell - s)
    if lam == 1:
        return l_lo | h_lo, l_hi | h_hi
    if lam == 2:
        return l_lo | h_hi, l_hi | (h_lo ^ h_hi)
    return l_lo | (h_lo ^ h_hi), l_hi | h_lo


def _f4_hdot_bits(alo: int, ahi: int, blo: int, bhi: int) -> int:
    cblo = blo ^ bhi
    cbhi = bhi
    plo = (alo & cblo) ^ (ahi & cbhi)
    phi = (alo & cbhi) ^ (ahi & cblo) ^ (ahi & cbhi)
    return (_popcount(plo) & 1) | ((_popcount(phi) & 1) << 1)


def _f4_star_masks(v1: int, v2: int, m: int, lam: int) -> tuple[int, int]:
    inv_lam = _F4_INV[lam]
    ad1 = 0
    ad2 = 0
    for i in range(m):
        val = ((v1 >> i) & 1) | (((v2 >> i) & 1) << 1)
        if not val:
            continue
        c = _F4_CONJ[val]
        if i == 0:
            j = 0
            out_v = c
        else:
            j = m - i
            out_v = _F4_MUL[c][inv_lam]
        if out_v & 1:
            ad1 |= 1 << j
        if out_v & 2:
            ad2 |= 1 << j
    return ad1, ad2


def _f3_star_masks(v1: int, v2: int, m: int, lam: int) -> tuple[int, int]:
    at1 = 0
    at2 = 0
    for i in range(m):
        val = 1 if ((v1 >> i) & 1) else (2 if ((v2 >> i) & 1) else 0)
        if not val:
            continue
        if i == 0:
            j = 0
            out_v = val
        else:
            j = m - i
            out_v = (val * lam) % 3
        if out_v == 1:
            at1 |= 1 << j
        elif out_v == 2:
            at2 |= 1 << j
    return at1, at2


def _f9_coeffs_to_vec(coeffs: list[int]) -> tuple[int, int, int, int]:
    r1 = r2 = i1 = i2 = 0
    for idx, c in enumerate(coeffs):
        r = c % 3
        im = c // 3
        bit = 1 << idx
        if r == 1:
            r1 |= bit
        elif r == 2:
            r2 |= bit
        if im == 1:
            i1 |= bit
        elif im == 2:
            i2 |= bit
    return r1, r2, i1, i2


def _f9_crot(vec: tuple[int, int, int, int], s: int, ell: int, mask: int, lam: int) -> tuple[int, int, int, int]:
    if s == 0:
        return vec
    r1, r2, i1, i2 = vec
    lr1, lr2 = (r1 << s) & mask, (r2 << s) & mask
    li1, li2 = (i1 << s) & mask, (i2 << s) & mask
    hr1, hr2 = r1 >> (ell - s), r2 >> (ell - s)
    hi1, hi2 = i1 >> (ell - s), i2 >> (ell - s)
    if lam == 1:
        return lr1 | hr1, lr2 | hr2, li1 | hi1, li2 | hi2
    if lam == 2:
        return lr1 | hr2, lr2 | hr1, li1 | hi2, li2 | hi1
    if lam == 3:
        return lr1 | hi2, lr2 | hi1, li1 | hr1, li2 | hr2
    return lr1 | hi1, lr2 | hi2, li1 | hr2, li2 | hr1


def _f9_scale_vec(vec: tuple[int, int, int, int], sc: int, mask: int) -> tuple[int, int, int, int]:
    r1, r2, i1, i2 = vec
    if sc == 0:
        return 0, 0, 0, 0
    if sc == 1:
        return vec
    if sc == 2:
        return r2, r1, i2, i1
    if sc == 3:
        return i2, i1, r1, r2
    if sc == 6:
        return i1, i2, r2, r1
    if sc == 4:
        a1, a2 = _f3_add_bits(r1, r2, i2, i1, mask)
        b1, b2 = _f3_add_bits(r1, r2, i1, i2, mask)
        return a1, a2, b1, b2
    if sc == 8:
        a1, a2 = _f3_add_bits(r1, r2, i2, i1, mask)
        b1, b2 = _f3_add_bits(r1, r2, i1, i2, mask)
        return a2, a1, b2, b1
    if sc == 7:
        a1, a2 = _f3_add_bits(r1, r2, i1, i2, mask)
        b1, b2 = _f3_add_bits(i1, i2, r2, r1, mask)
        return a1, a2, b1, b2
    a1, a2 = _f3_add_bits(r1, r2, i1, i2, mask)
    b1, b2 = _f3_add_bits(i1, i2, r2, r1, mask)
    return a2, a1, b2, b1


def _f9_add_vec(a: tuple[int, int, int, int], b: tuple[int, int, int, int], mask: int) -> tuple[int, int, int, int]:
    r1, r2 = _f3_add_bits(a[0], a[1], b[0], b[1], mask)
    i1, i2 = _f3_add_bits(a[2], a[3], b[2], b[3], mask)
    return r1, r2, i1, i2


def _f9_hdot_vec(u: tuple[int, int, int, int], v: tuple[int, int, int, int]) -> int:
    re = (_f3_dot_bits(u[0], u[1], v[0], v[1]) + _f3_dot_bits(u[2], u[3], v[2], v[3])) % 3
    im = (_f3_dot_bits(u[2], u[3], v[0], v[1]) - _f3_dot_bits(u[0], u[1], v[2], v[3])) % 3
    return re + 3 * im


def _f9_star_coeffs(coeffs: list[int], m: int, lam: int) -> list[int]:
    inv_lam = _F9_INV[lam]
    out = [0] * m
    if coeffs[0]:
        out[0] = _F9_CONJ[coeffs[0]]
    for i in range(1, m):
        if coeffs[i]:
            out[m - i] = _F9_MUL[_F9_CONJ[coeffs[i]]][inv_lam]
    return out


def _make_f9_row_table(vec: tuple[int, int, int, int], mask: int) -> tuple[tuple[int, int, int, int, int, int], ...]:
    out = []
    for sc in range(1, 9):
        r1, r2, i1, i2 = _f9_scale_vec(vec, sc, mask)
        out.append(((~(r1 | r2)) & mask, r1, r2, (~(i1 | i2)) & mask, i1, i2))
    return tuple(out)


class MultSymmetry:
    """Verified subgroup H <= (Z / ell Z)* leaving circulant polynomial a(x) strictly invariant."""

    def __init__(self, ell: int, gens: list[int]) -> None:
        self.ell = ell
        H_set = {1 % ell}
        for g in gens:
            if not (2 <= g < ell) or math.gcd(g, ell) != 1:
                raise ValueError(f"Invalid multiplier generator g={g} for ell={ell}")
        changed = True
        while changed:
            changed = False
            for t in list(H_set):
                for g in gens:
                    nx = (t * g) % ell
                    if nx not in H_set:
                        H_set.add(nx)
                        changed = True
        self.H: tuple[int, ...] = tuple(sorted(H_set))
        self.min_orb: tuple[int, ...] = tuple(
            0 if d == 0 else min((d * t) % ell for t in self.H) for d in range(ell)
        )
        self.orb_reps: tuple[int, ...] = tuple(
            s1 for s1 in sorted(set(self.min_orb[1:])) if self.min_orb[ell - s1] >= s1
        )
        bad_masks: list[int] = [0] * ell
        eq_masks: list[int] = [0] * ell
        for s1 in range(1, ell):
            bm = 0
            em = 0
            for d in range(1, ell):
                if self.min_orb[d] < s1 or self.min_orb[ell - d] < s1:
                    bm |= 1 << d
                if self.min_orb[d] == s1:
                    em |= 1 << d
            bad_masks[s1] = bm
            eq_masks[s1] = em
        self.bad_diff_mask: tuple[int, ...] = tuple(bad_masks)
        self.eq_diff_mask: tuple[int, ...] = tuple(eq_masks)
        self.t_for_ds: dict[tuple[int, int], tuple[int, ...]] = {}
        for d in range(1, ell):
            s1 = self.min_orb[d]
            self.t_for_ds[(d, s1)] = tuple(t for t in self.H if (d * t) % ell == s1)
        self._trie_cache: dict[int, Any] = {}

    def is_canon_prefix(self, S: list[int], length: int) -> bool:
        """Return True iff sorted prefix S[:length] (with S[0]==0, S[1]==s1) has NO
        explicit (a, t) in S[:length] x H mapping S[:length] to a strictly lex-smaller tuple.
        """
        if len(self.H) <= 1 or length < 2:
            return True
        ell = self.ell
        s1 = S[1]
        if self.min_orb[s1] != s1 or self.min_orb[ell - s1] < s1:
            return False
        bm = self.bad_diff_mask[s1]
        eq_m = self.eq_diff_mask[s1]
        t_for_ds = self.t_for_ds
        s2 = S[2] if length > 2 else ell
        for i in range(length):
            a = S[i]
            for j in range(length):
                if j == i:
                    continue
                diff = S[j] - a
                if diff < 0:
                    diff += ell
                if (bm >> diff) & 1:
                    return False
                if not ((eq_m >> diff) & 1):
                    continue
                for t in t_for_ds[(diff, s1)]:
                    # Fast 3rd-element precheck before full sort
                    if length > 2:
                        mn2 = ell
                        for k in range(length):
                            if k == i or k == j:
                                continue
                            v = ((S[k] - a) * t) % ell
                            if v < mn2:
                                mn2 = v
                        if mn2 < s2:
                            return False
                        if mn2 > s2:
                            continue
                    img = sorted(((S[k] - a) * t) % ell for k in range(length))
                    for k in range(2, length):
                        if img[k] < S[k]:
                            return False
                        if img[k] > S[k]:
                            break
        return True

    def canonical_supports(self, w: int) -> list[tuple[int, ...]]:
        """Enumerate EVERY unique G_aff-lex-minimal w-subset of {0..ell-1} (w >= 2)."""
        if not (w >= 2):
            raise ValueError("invalid certificate invariant")
        ell = self.ell
        out: list[tuple[int, ...]] = []
        S = [0] * w
        bad_masks = self.bad_diff_mask
        is_canon = self.is_canon_prefix

        for s1 in self.orb_reps:
            if s1 > ell - (w - 1):
                break
            S[1] = s1
            if w == 2:
                if is_canon(S, 2):
                    out.append((0, s1))
                continue
            bd = bad_masks[s1]

            def dfs(depth: int, prev: int, forbidden_bits: int) -> None:
                lim = ell - (w - depth)
                if depth == w - 1:
                    for i in range(prev + 1, ell):
                        if (forbidden_bits >> i) & 1:
                            continue
                        S[depth] = i
                        if is_canon(S, w):
                            out.append(tuple(S))
                    return
                for i in range(prev + 1, lim + 1):
                    if (forbidden_bits >> i) & 1:
                        continue
                    S[depth] = i
                    if is_canon(S, depth + 1):
                        dfs(depth + 1, i, forbidden_bits | (bd << i))

            dfs(2, s1, bd | (bd << s1))
        return out

    def canonical_support_trie(self, w: int) -> dict[int, Any]:
        """Return nested dict trie over S[1:] for all canonical w-supports (leaves are tuples of last pos)."""
        if w in self._trie_cache:
            return self._trie_cache[w]
        supps = self.canonical_supports(w)
        if w == 2:
            trie: dict[int, Any] = {0: tuple(s[1] for s in supps)}
        else:
            root: dict[int, Any] = {}
            for s in supps:
                node = root
                for pos in s[1:-1]:
                    nxt = node.get(pos)
                    if nxt is None:
                        nxt = {} if pos != s[-2] else []
                        node[pos] = nxt
                    node = nxt
                node.append(s[-1])
            # Freeze leaf lists to tuples
            def freeze(d: Any) -> Any:
                if isinstance(d, list):
                    return tuple(d)
                return {k: freeze(v) for k, v in d.items()}
            trie = freeze(root)
        self._trie_cache[w] = trie
        return trie


@functools.lru_cache(maxsize=64)
def _get_mult_symmetry(ell: int, gens: tuple[int, ...]) -> MultSymmetry:
    return MultSymmetry(ell, list(gens))


def _validate_mult_gens(raw: Any, ell: int, lam: int, a_vec: list[int], ctx: str) -> MultSymmetry:
    if not isinstance(raw, list):
        raise ValueError(f"{ctx}.mult_gens: expected list")
    gens = [_require_int(g, f"{ctx}.mult_gens[{i}]") for i, g in enumerate(raw)]
    if gens and lam != 1:
        raise ValueError(f"{ctx}: mult_gens forbidden when lam={lam} != 1")
    for g in gens:
        if not (2 <= g < ell) or math.gcd(g, ell) != 1:
            raise ValueError(f"{ctx}: invalid multiplier generator {g} for ell={ell}")
        for k in range(ell):
            if a_vec[(g * k) % ell] != a_vec[k]:
                raise ValueError(f"{ctx}: polynomial a is NOT invariant under multiplier x -> x^{g} at index {k}")
    return _get_mult_symmetry(ell, tuple(sorted(set(gens))))


def _check_f2_dc(rows: list[int], ell: int, max_bad: int, ms: MultSymmetry) -> None:
    if 1 + _popcount(rows[0]) <= max_bad:
        raise ValueError("Found low-weight F2 DC codeword at w=1")
    max_w = max_bad // 2
    has_bc = _HAS_BIT_COUNT
    if len(ms.H) <= 1:
        for w in range(2, max_w + 1):
            max_last = ell - (ell + w - 1) // w
            rem_bad = max_bad - w

            def dfs(prev: int, rem: int, max_g: int, cur_v: int) -> None:
                if rem == 1:
                    hi = (ell + prev) // 2
                    if max_last < hi:
                        hi = max_last
                    t2 = ell - max_g
                    if t2 < hi:
                        hi = t2
                    if has_bc:
                        for r in rows[prev + 1 : hi + 1]:
                            if (cur_v ^ r).bit_count() <= rem_bad:
                                raise ValueError(f"Found F2 DC codeword of weight <= {max_bad}")
                    else:
                        for r in rows[prev + 1 : hi + 1]:
                            if _popcount(cur_v ^ r) <= rem_bad:
                                raise ValueError(f"Found F2 DC codeword of weight <= {max_bad}")
                    return
                lim = max_last - (rem - 1)
                hlim = (ell + prev) // 2
                if hlim < lim:
                    lim = hlim
                for i in range(prev + 1, lim + 1):
                    g = i - prev
                    dfs(i, rem - 1, g if g > max_g else max_g, cur_v ^ rows[i])

            dfs(0, w - 1, 0, rows[0])
    else:
        S = [0] * (max_w + 1)
        is_canon = ms.is_canon_prefix
        for w in range(2, max_w + 1):
            rem_bad = max_bad - w
            for s1 in ms.orb_reps:
                if s1 > ell - (w - 1):
                    break
                S[1] = s1
                if w == 2:
                    if _popcount(rows[0] ^ rows[s1]) <= rem_bad:
                        raise ValueError(f"Found F2 DC codeword of weight <= {max_bad}")
                    continue
                bd = ms.bad_diff_mask[s1]

                def dfs_m(depth: int, prev: int, forb: int, cur_v: int) -> None:
                    if depth == w - 1:
                        for i in range(prev + 1, ell):
                            if (forb >> i) & 1:
                                continue
                            if _popcount(cur_v ^ rows[i]) <= rem_bad:
                                raise ValueError(f"Found F2 DC codeword of weight <= {max_bad}")
                        return
                    lim = ell - (w - depth)
                    for i in range(prev + 1, lim + 1):
                        if (forb >> i) & 1:
                            continue
                        S[depth] = i
                        if is_canon(S, depth + 1):
                            dfs_m(depth + 1, i, forb | (bd << i), cur_v ^ rows[i])

                dfs_m(2, s1, bd | (bd << s1), rows[0] ^ rows[s1])


def _check_f2_bdc(rows: list[int], ell: int, mask: int, max_bad: int, ms: MultSymmetry) -> None:
    if 1 + ell <= max_bad:
        raise ValueError("Found low-weight F2 BDC codeword at u_circ=0")
    max_w = max_bad // 2
    has_bc = _HAS_BIT_COUNT
    for u0 in (0, 1):
        b0 = (rows[0] ^ mask) if u0 else rows[0]
        if (1 + u0) + 1 + _popcount(b0) <= max_bad:
            raise ValueError(f"Found low-weight F2 BDC codeword at w=1, u0={u0}")
        if len(ms.H) <= 1:
            for w in range(2, max_w - u0 + 1):
                max_last = ell - (ell + w - 1) // w
                rem_bad = max_bad - (w + u0 + (w & 1))

                def dfs(prev: int, rem: int, max_g: int, cur_v: int) -> None:
                    if rem == 1:
                        hi = (ell + prev) // 2
                        if max_last < hi:
                            hi = max_last
                        t2 = ell - max_g
                        if t2 < hi:
                            hi = t2
                        if has_bc:
                            for r in rows[prev + 1 : hi + 1]:
                                if (cur_v ^ r).bit_count() <= rem_bad:
                                    raise ValueError(f"Found F2 BDC codeword of weight <= {max_bad}")
                        else:
                            for r in rows[prev + 1 : hi + 1]:
                                if _popcount(cur_v ^ r) <= rem_bad:
                                    raise ValueError(f"Found F2 BDC codeword of weight <= {max_bad}")
                        return
                    lim = max_last - (rem - 1)
                    hlim = (ell + prev) // 2
                    if hlim < lim:
                        lim = hlim
                    for i in range(prev + 1, lim + 1):
                        g = i - prev
                        dfs(i, rem - 1, g if g > max_g else max_g, cur_v ^ rows[i])

                dfs(0, w - 1, 0, b0)
        else:
            S = [0] * (max_w + 1)
            is_canon = ms.is_canon_prefix
            for w in range(2, max_w - u0 + 1):
                rem_bad = max_bad - (w + u0 + (w & 1))
                for s1 in ms.orb_reps:
                    if s1 > ell - (w - 1):
                        break
                    S[1] = s1
                    if w == 2:
                        if _popcount(b0 ^ rows[s1]) <= rem_bad:
                            raise ValueError(f"Found F2 BDC codeword of weight <= {max_bad}")
                        continue
                    bd = ms.bad_diff_mask[s1]

                    def dfs_m(depth: int, prev: int, forb: int, cur_v: int) -> None:
                        if depth == w - 1:
                            for i in range(prev + 1, ell):
                                if (forb >> i) & 1:
                                    continue
                                if _popcount(cur_v ^ rows[i]) <= rem_bad:
                                    raise ValueError(f"Found F2 BDC codeword of weight <= {max_bad}")
                            return
                        lim = ell - (w - depth)
                        for i in range(prev + 1, lim + 1):
                            if (forb >> i) & 1:
                                continue
                            S[depth] = i
                            if is_canon(S, depth + 1):
                                dfs_m(depth + 1, i, forb | (bd << i), cur_v ^ rows[i])

                    dfs_m(2, s1, bd | (bd << s1), b0 ^ rows[s1])


def _check_f2_4c_half(
    Arows: list[int],
    Brows: list[int],
    BTrows: list[int],
    ATrows: list[int],
    m: int,
    max_bad: int,
) -> None:
    max_w = max_bad // 2
    has_bc = _HAS_BIT_COUNT
    for w in range(1, max_w + 1):
        rem_bad = max_bad - w
        for w1 in range((w + 1) // 2, w + 1):
            w2 = w - w1
            max_last1 = m - (m + w1 - 1) // w1

            def dfs2(start2: int, rem2: int, v1: int, v2: int) -> None:
                if rem2 == 0:
                    if _popcount(v1) + _popcount(v2) <= rem_bad:
                        raise ValueError(f"Found F2 4C codeword of weight <= {max_bad}")
                    return
                if rem2 == 1:
                    if has_bc:
                        for j in range(start2, m):
                            if (v1 ^ BTrows[j]).bit_count() + (v2 ^ ATrows[j]).bit_count() <= rem_bad:
                                raise ValueError(f"Found F2 4C codeword of weight <= {max_bad}")
                    else:
                        for j in range(start2, m):
                            if _popcount(v1 ^ BTrows[j]) + _popcount(v2 ^ ATrows[j]) <= rem_bad:
                                raise ValueError(f"Found F2 4C codeword of weight <= {max_bad}")
                    return
                lim2 = m - rem2
                for j in range(start2, lim2 + 1):
                    dfs2(j + 1, rem2 - 1, v1 ^ BTrows[j], v2 ^ ATrows[j])

            if w1 == 1:
                dfs2(0, w2, Arows[0], Brows[0])
            else:
                def dfs1(prev: int, rem1: int, max_g: int, v1: int, v2: int) -> None:
                    if rem1 == 1:
                        hi = min(max_last1, (m + prev) // 2, m - max_g)
                        for i in range(prev + 1, hi + 1):
                            dfs2(0, w2, v1 ^ Arows[i], v2 ^ Brows[i])
                        return
                    lim1 = min(max_last1 - (rem1 - 1), (m + prev) // 2)
                    for i in range(prev + 1, lim1 + 1):
                        g = i - prev
                        dfs1(i, rem1 - 1, g if g > max_g else max_g, v1 ^ Arows[i], v2 ^ Brows[i])

                dfs1(0, w1 - 1, 0, Arows[0], Brows[0])


def _check_f4_dc(
    flat_rows: list[tuple[int, int, int, int, int, int]],
    ell: int,
    max_bad: int,
    ms: MultSymmetry,
) -> None:
    r0l, r0h = flat_rows[0][0], flat_rows[0][1]
    if 1 + _popcount(r0l | r0h) <= max_bad:
        raise ValueError("Found low-weight F4 DC/CDC codeword at w=1")
    max_w = max_bad // 2
    has_bc = _HAS_BIT_COUNT
    if len(ms.H) <= 1:
        for w in range(2, max_w + 1):
            max_last = ell - (ell + w - 1) // w
            rem_bad = max_bad - w

            def dfs(prev: int, rem: int, max_g: int, clo: int, chi: int) -> None:
                if rem == 1:
                    hi = (ell + prev) // 2
                    if max_last < hi:
                        hi = max_last
                    t2 = ell - max_g
                    if t2 < hi:
                        hi = t2
                    if has_bc:
                        for l0, h0, l1, h1, l2, h2 in flat_rows[prev + 1 : hi + 1]:
                            if ((clo ^ l0) | (chi ^ h0)).bit_count() <= rem_bad:
                                raise ValueError("Found low-weight F4 DC/CDC codeword")
                            if ((clo ^ l1) | (chi ^ h1)).bit_count() <= rem_bad:
                                raise ValueError("Found low-weight F4 DC/CDC codeword")
                            if ((clo ^ l2) | (chi ^ h2)).bit_count() <= rem_bad:
                                raise ValueError("Found low-weight F4 DC/CDC codeword")
                    else:
                        for l0, h0, l1, h1, l2, h2 in flat_rows[prev + 1 : hi + 1]:
                            if _popcount((clo ^ l0) | (chi ^ h0)) <= rem_bad:
                                raise ValueError("Found low-weight F4 DC/CDC codeword")
                            if _popcount((clo ^ l1) | (chi ^ h1)) <= rem_bad:
                                raise ValueError("Found low-weight F4 DC/CDC codeword")
                            if _popcount((clo ^ l2) | (chi ^ h2)) <= rem_bad:
                                raise ValueError("Found low-weight F4 DC/CDC codeword")
                    return
                lim = max_last - (rem - 1)
                hlim = (ell + prev) // 2
                if hlim < lim:
                    lim = hlim
                for i in range(prev + 1, lim + 1):
                    g = i - prev
                    ng = g if g > max_g else max_g
                    l0, h0, l1, h1, l2, h2 = flat_rows[i]
                    dfs(i, rem - 1, ng, clo ^ l0, chi ^ h0)
                    dfs(i, rem - 1, ng, clo ^ l1, chi ^ h1)
                    dfs(i, rem - 1, ng, clo ^ l2, chi ^ h2)

            dfs(0, w - 1, 0, r0l, r0h)
    else:
        for w in range(2, max_w + 1):
            rem_bad = max_bad - w
            trie = ms.canonical_support_trie(w)

            def bind_f4(node: Any) -> Any:
                if isinstance(node, tuple):
                    return tuple(flat_rows[pos] for pos in node)
                return tuple((flat_rows[pos], bind_f4(child)) for pos, child in node.items())

            btrie = bind_f4(trie[0] if w == 2 else trie)

            def walk_f4(node: Any, clo: int, chi: int) -> None:
                if not node or isinstance(node[0][0], int):
                    if has_bc:
                        for l0, h0, l1, h1, l2, h2 in node:
                            if ((clo ^ l0) | (chi ^ h0)).bit_count() <= rem_bad:
                                raise ValueError("Found low-weight F4 DC codeword")
                            if ((clo ^ l1) | (chi ^ h1)).bit_count() <= rem_bad:
                                raise ValueError("Found low-weight F4 DC codeword")
                            if ((clo ^ l2) | (chi ^ h2)).bit_count() <= rem_bad:
                                raise ValueError("Found low-weight F4 DC codeword")
                    else:
                        for l0, h0, l1, h1, l2, h2 in node:
                            if _popcount((clo ^ l0) | (chi ^ h0)) <= rem_bad:
                                raise ValueError("Found low-weight F4 DC codeword")
                            if _popcount((clo ^ l1) | (chi ^ h1)) <= rem_bad:
                                raise ValueError("Found low-weight F4 DC codeword")
                            if _popcount((clo ^ l2) | (chi ^ h2)) <= rem_bad:
                                raise ValueError("Found low-weight F4 DC codeword")
                    return
                for (l0, h0, l1, h1, l2, h2), child in node:
                    walk_f4(child, clo ^ l0, chi ^ h0)
                    walk_f4(child, clo ^ l1, chi ^ h1)
                    walk_f4(child, clo ^ l2, chi ^ h2)

            walk_f4(btrie, r0l, r0h)


def _check_f4_bdc(
    flat_rows: list[tuple[int, int, int, int, int, int]],
    ell: int,
    mask: int,
    alpha: int,
    max_bad: int,
    ms: MultSymmetry,
) -> None:
    if 1 + alpha + ell <= max_bad:
        raise ValueError("Found low-weight F4 BDC codeword at u_circ=0")
    max_w = max_bad // 2
    has_bc = _HAS_BIT_COUNT
    ones_lo = (0, mask, 0, mask)
    ones_hi = (0, 0, mask, mask)
    r0l, r0h = flat_rows[0][0], flat_rows[0][1]
    bases: list[tuple[int, int, int, int]] = []
    for u0 in (0, 1, 2, 3):
        b_u0 = 1 if u0 else 0
        b_v0 = (u0 if alpha else 0) ^ 1
        blo = ones_lo[u0] ^ r0l
        bhi = ones_hi[u0] ^ r0h
        if 1 + b_u0 + (1 if b_v0 else 0) + _popcount(blo | bhi) <= max_bad:
            raise ValueError("Found low-weight F4 BDC codeword at w=1")
        bases.append((b_u0, b_v0, blo, bhi))
    if len(ms.H) <= 1:
        for b_u0, b_v0, blo, bhi in bases:
            for w in range(2, max_w - b_u0 + 1):
                max_last = ell - (ell + w - 1) // w
                u_wt = w + b_u0

                def dfs(prev: int, rem: int, max_g: int, v0: int, clo: int, chi: int) -> None:
                    if rem == 1:
                        hi = min(max_last, (ell + prev) // 2, ell - max_g)
                        rb0 = max_bad - u_wt - (1 if (v0 ^ 1) else 0)
                        rb1 = max_bad - u_wt - (1 if (v0 ^ 2) else 0)
                        rb2 = max_bad - u_wt - (1 if (v0 ^ 3) else 0)
                        if has_bc:
                            for l0, h0, l1, h1, l2, h2 in flat_rows[prev + 1 : hi + 1]:
                                if ((clo ^ l0) | (chi ^ h0)).bit_count() <= rb0:
                                    raise ValueError("Found low-weight F4 BDC codeword")
                                if ((clo ^ l1) | (chi ^ h1)).bit_count() <= rb1:
                                    raise ValueError("Found low-weight F4 BDC codeword")
                                if ((clo ^ l2) | (chi ^ h2)).bit_count() <= rb2:
                                    raise ValueError("Found low-weight F4 BDC codeword")
                        else:
                            for l0, h0, l1, h1, l2, h2 in flat_rows[prev + 1 : hi + 1]:
                                if _popcount((clo ^ l0) | (chi ^ h0)) <= rb0:
                                    raise ValueError("Found low-weight F4 BDC codeword")
                                if _popcount((clo ^ l1) | (chi ^ h1)) <= rb1:
                                    raise ValueError("Found low-weight F4 BDC codeword")
                                if _popcount((clo ^ l2) | (chi ^ h2)) <= rb2:
                                    raise ValueError("Found low-weight F4 BDC codeword")
                        return
                    lim = min(max_last - (rem - 1), (ell + prev) // 2)
                    for i in range(prev + 1, lim + 1):
                        g = i - prev
                        ng = g if g > max_g else max_g
                        l0, h0, l1, h1, l2, h2 = flat_rows[i]
                        dfs(i, rem - 1, ng, v0 ^ 1, clo ^ l0, chi ^ h0)
                        dfs(i, rem - 1, ng, v0 ^ 2, clo ^ l1, chi ^ h1)
                        dfs(i, rem - 1, ng, v0 ^ 3, clo ^ l2, chi ^ h2)

                dfs(0, w - 1, 0, b_v0, blo, bhi)
    else:
        for w in range(2, max_w + 1):
            trie = ms.canonical_support_trie(w)

            def bind_f4b(node: Any) -> Any:
                if isinstance(node, tuple):
                    return tuple(flat_rows[pos] for pos in node)
                return tuple((flat_rows[pos], bind_f4b(child)) for pos, child in node.items())

            btrie = bind_f4b(trie[0] if w == 2 else trie)
            for b_u0, b_v0, blo, bhi in bases:
                if w + b_u0 > max_w:
                    continue
                u_wt = w + b_u0

                def walk_f4b(node: Any, v0: int, clo: int, chi: int) -> None:
                    if not node or isinstance(node[0][0], int):
                        rb0 = max_bad - u_wt - (1 if (v0 ^ 1) else 0)
                        rb1 = max_bad - u_wt - (1 if (v0 ^ 2) else 0)
                        rb2 = max_bad - u_wt - (1 if (v0 ^ 3) else 0)
                        if has_bc:
                            for l0, h0, l1, h1, l2, h2 in node:
                                if ((clo ^ l0) | (chi ^ h0)).bit_count() <= rb0:
                                    raise ValueError("Found low-weight F4 BDC codeword")
                                if ((clo ^ l1) | (chi ^ h1)).bit_count() <= rb1:
                                    raise ValueError("Found low-weight F4 BDC codeword")
                                if ((clo ^ l2) | (chi ^ h2)).bit_count() <= rb2:
                                    raise ValueError("Found low-weight F4 BDC codeword")
                        else:
                            for l0, h0, l1, h1, l2, h2 in node:
                                if _popcount((clo ^ l0) | (chi ^ h0)) <= rb0:
                                    raise ValueError("Found low-weight F4 BDC codeword")
                                if _popcount((clo ^ l1) | (chi ^ h1)) <= rb1:
                                    raise ValueError("Found low-weight F4 BDC codeword")
                                if _popcount((clo ^ l2) | (chi ^ h2)) <= rb2:
                                    raise ValueError("Found low-weight F4 BDC codeword")
                        return
                    for (l0, h0, l1, h1, l2, h2), child in node:
                        walk_f4b(child, v0 ^ 1, clo ^ l0, chi ^ h0)
                        walk_f4b(child, v0 ^ 2, clo ^ l1, chi ^ h1)
                        walk_f4b(child, v0 ^ 3, clo ^ l2, chi ^ h2)

                walk_f4b(btrie, b_v0, blo, bhi)


def _check_f4_4c_half(
    Aflat: list[tuple[int, int, int, int, int, int]],
    Bflat: list[tuple[int, int, int, int, int, int]],
    BDflat: list[tuple[int, int, int, int, int, int]],
    ADflat: list[tuple[int, int, int, int, int, int]],
    m: int,
    max_bad: int,
) -> None:
    max_w = max_bad // 2
    has_bc = _HAS_BIT_COUNT
    for w in range(1, max_w + 1):
        rem_bad = max_bad - w
        for w1 in range((w + 1) // 2, w + 1):
            w2 = w - w1
            max_last1 = m - (m + w1 - 1) // w1

            def dfs2(start2: int, rem2: int, v1l: int, v1h: int, v2l: int, v2h: int) -> None:
                if rem2 == 0:
                    if _popcount(v1l | v1h) + _popcount(v2l | v2h) <= rem_bad:
                        raise ValueError("Found low-weight F4 4C codeword")
                    return
                if rem2 == 1:
                    if has_bc:
                        for j in range(start2, m):
                            bl0, bh0, bl1, bh1, bl2, bh2 = BDflat[j]
                            al0, ah0, al1, ah1, al2, ah2 = ADflat[j]
                            if ((v1l ^ bl0) | (v1h ^ bh0)).bit_count() + ((v2l ^ al0) | (v2h ^ ah0)).bit_count() <= rem_bad:
                                raise ValueError("Found low-weight F4 4C codeword")
                            if ((v1l ^ bl1) | (v1h ^ bh1)).bit_count() + ((v2l ^ al1) | (v2h ^ ah1)).bit_count() <= rem_bad:
                                raise ValueError("Found low-weight F4 4C codeword")
                            if ((v1l ^ bl2) | (v1h ^ bh2)).bit_count() + ((v2l ^ al2) | (v2h ^ ah2)).bit_count() <= rem_bad:
                                raise ValueError("Found low-weight F4 4C codeword")
                    else:
                        for j in range(start2, m):
                            bl0, bh0, bl1, bh1, bl2, bh2 = BDflat[j]
                            al0, ah0, al1, ah1, al2, ah2 = ADflat[j]
                            if _popcount((v1l ^ bl0) | (v1h ^ bh0)) + _popcount((v2l ^ al0) | (v2h ^ ah0)) <= rem_bad:
                                raise ValueError("Found low-weight F4 4C codeword")
                            if _popcount((v1l ^ bl1) | (v1h ^ bh1)) + _popcount((v2l ^ al1) | (v2h ^ ah1)) <= rem_bad:
                                raise ValueError("Found low-weight F4 4C codeword")
                            if _popcount((v1l ^ bl2) | (v1h ^ bh2)) + _popcount((v2l ^ al2) | (v2h ^ ah2)) <= rem_bad:
                                raise ValueError("Found low-weight F4 4C codeword")
                    return
                lim2 = m - rem2
                for j in range(start2, lim2 + 1):
                    bl0, bh0, bl1, bh1, bl2, bh2 = BDflat[j]
                    al0, ah0, al1, ah1, al2, ah2 = ADflat[j]
                    dfs2(j + 1, rem2 - 1, v1l ^ bl0, v1h ^ bh0, v2l ^ al0, v2h ^ ah0)
                    dfs2(j + 1, rem2 - 1, v1l ^ bl1, v1h ^ bh1, v2l ^ al1, v2h ^ ah1)
                    dfs2(j + 1, rem2 - 1, v1l ^ bl2, v1h ^ bh2, v2l ^ al2, v2h ^ ah2)

            if w1 == 1:
                dfs2(0, w2, Aflat[0][0], Aflat[0][1], Bflat[0][0], Bflat[0][1])
            else:
                def dfs1(prev: int, rem1: int, max_g: int, v1l: int, v1h: int, v2l: int, v2h: int) -> None:
                    if rem1 == 1:
                        hi = min(max_last1, (m + prev) // 2, m - max_g)
                        for i in range(prev + 1, hi + 1):
                            al0, ah0, al1, ah1, al2, ah2 = Aflat[i]
                            bl0, bh0, bl1, bh1, bl2, bh2 = Bflat[i]
                            dfs2(0, w2, v1l ^ al0, v1h ^ ah0, v2l ^ bl0, v2h ^ bh0)
                            dfs2(0, w2, v1l ^ al1, v1h ^ ah1, v2l ^ bl1, v2h ^ bh1)
                            dfs2(0, w2, v1l ^ al2, v1h ^ ah2, v2l ^ bl2, v2h ^ bh2)
                        return
                    lim1 = min(max_last1 - (rem1 - 1), (m + prev) // 2)
                    for i in range(prev + 1, lim1 + 1):
                        g = i - prev
                        ng = g if g > max_g else max_g
                        al0, ah0, al1, ah1, al2, ah2 = Aflat[i]
                        bl0, bh0, bl1, bh1, bl2, bh2 = Bflat[i]
                        dfs1(i, rem1 - 1, ng, v1l ^ al0, v1h ^ ah0, v2l ^ bl0, v2h ^ bh0)
                        dfs1(i, rem1 - 1, ng, v1l ^ al1, v1h ^ ah1, v2l ^ bl1, v2h ^ bh1)
                        dfs1(i, rem1 - 1, ng, v1l ^ al2, v1h ^ ah2, v2l ^ bl2, v2h ^ bh2)

                dfs1(0, w1 - 1, 0, Aflat[0][0], Aflat[0][1], Bflat[0][0], Bflat[0][1])


def _check_f3_dc(
    rp1: list[int],
    rp2: list[int],
    ell: int,
    mask: int,
    max_bad: int,
    ms: MultSymmetry,
) -> None:
    if 1 + _popcount(rp1[0] | rp2[0]) <= max_bad:
        raise ValueError("Found low-weight F3 DC/NDC codeword at w=1")
    f3_rows = [((~(rp1[i] | rp2[i])) & mask, rp1[i], rp2[i]) for i in range(ell)]
    max_w = max_bad // 2
    has_bc = _HAS_BIT_COUNT
    if len(ms.H) <= 1:
        for w in range(2, max_w + 1):
            max_last = ell - (ell + w - 1) // w
            min_z = ell - (max_bad - w)

            def dfs(prev: int, rem: int, max_g: int, c1: int, c2: int) -> None:
                c0 = (~(c1 | c2)) & mask
                if rem == 1:
                    hi = min(max_last, (ell + prev) // 2, ell - max_g)
                    if has_bc:
                        for b0, b1, b2 in f3_rows[prev + 1 : hi + 1]:
                            if ((c0 & b0) | (c1 & b2) | (c2 & b1)).bit_count() >= min_z:
                                raise ValueError("Found low-weight F3 DC/NDC codeword")
                            if ((c0 & b0) | (c1 & b1) | (c2 & b2)).bit_count() >= min_z:
                                raise ValueError("Found low-weight F3 DC/NDC codeword")
                    else:
                        for b0, b1, b2 in f3_rows[prev + 1 : hi + 1]:
                            if _popcount((c0 & b0) | (c1 & b2) | (c2 & b1)) >= min_z:
                                raise ValueError("Found low-weight F3 DC/NDC codeword")
                            if _popcount((c0 & b0) | (c1 & b1) | (c2 & b2)) >= min_z:
                                raise ValueError("Found low-weight F3 DC/NDC codeword")
                    return
                lim = min(max_last - (rem - 1), (ell + prev) // 2)
                for i in range(prev + 1, lim + 1):
                    g = i - prev
                    ng = g if g > max_g else max_g
                    b0, b1, b2 = f3_rows[i]
                    dfs(i, rem - 1, ng, (c1 & b0) | (c0 & b1) | (c2 & b2), (c2 & b0) | (c0 & b2) | (c1 & b1))
                    dfs(i, rem - 1, ng, (c1 & b0) | (c0 & b2) | (c2 & b1), (c2 & b0) | (c0 & b1) | (c1 & b2))

            dfs(0, w - 1, 0, rp1[0], rp2[0])
    else:
        for w in range(2, max_w + 1):
            min_z = ell - (max_bad - w)
            trie = ms.canonical_support_trie(w)

            def walk_f3(node: Any, c1: int, c2: int) -> None:
                c0 = (~(c1 | c2)) & mask
                if isinstance(node, tuple):
                    if has_bc:
                        for pos in node:
                            b0, b1, b2 = f3_rows[pos]
                            if ((c0 & b0) | (c1 & b2) | (c2 & b1)).bit_count() >= min_z:
                                raise ValueError("Found low-weight F3 DC codeword")
                            if ((c0 & b0) | (c1 & b1) | (c2 & b2)).bit_count() >= min_z:
                                raise ValueError("Found low-weight F3 DC codeword")
                    else:
                        for pos in node:
                            b0, b1, b2 = f3_rows[pos]
                            if _popcount((c0 & b0) | (c1 & b2) | (c2 & b1)) >= min_z:
                                raise ValueError("Found low-weight F3 DC codeword")
                            if _popcount((c0 & b0) | (c1 & b1) | (c2 & b2)) >= min_z:
                                raise ValueError("Found low-weight F3 DC codeword")
                    return
                for pos, child in node.items():
                    b0, b1, b2 = f3_rows[pos]
                    walk_f3(child, (c1 & b0) | (c0 & b1) | (c2 & b2), (c2 & b0) | (c0 & b2) | (c1 & b1))
                    walk_f3(child, (c1 & b0) | (c0 & b2) | (c2 & b1), (c2 & b0) | (c0 & b1) | (c1 & b2))

            if w == 2:
                walk_f3(trie[0], rp1[0], rp2[0])
            else:
                walk_f3(trie, rp1[0], rp2[0])


def _check_f3_bdc(
    rp1: list[int],
    rp2: list[int],
    ell: int,
    mask: int,
    alpha: int,
    max_bad: int,
    ms: MultSymmetry,
) -> None:
    if 1 + (1 if alpha else 0) + ell <= max_bad:
        raise ValueError("Found low-weight F3 BDC codeword at u_circ=0")
    f3_rows = [((~(rp1[i] | rp2[i])) & mask, rp1[i], rp2[i]) for i in range(ell)]
    ones_p1 = (0, mask, 0)
    ones_p2 = (0, 0, mask)
    max_w = max_bad // 2
    has_bc = _HAS_BIT_COUNT
    bases: list[tuple[int, int, int, int]] = []
    for u0 in (0, 1, 2):
        b_u0 = 1 if u0 else 0
        b_v0 = (u0 * alpha + 1) % 3
        b1, b2 = _f3_add_bits(ones_p1[u0], ones_p2[u0], rp1[0], rp2[0], mask)
        if 1 + b_u0 + (1 if b_v0 else 0) + _popcount(b1 | b2) <= max_bad:
            raise ValueError("Found low-weight F3 BDC codeword at w=1")
        bases.append((b_u0, b_v0, b1, b2))
    if len(ms.H) <= 1:
        for b_u0, b_v0, b1, b2 in bases:
            for w in range(2, max_w - b_u0 + 1):
                max_last = ell - (ell + w - 1) // w
                u_wt = w + b_u0

                def dfs(prev: int, rem: int, max_g: int, v0: int, c1: int, c2: int) -> None:
                    c0 = (~(c1 | c2)) & mask
                    vp = (v0 + 1) % 3
                    vm = (v0 + 2) % 3
                    if rem == 1:
                        hi = min(max_last, (ell + prev) // 2, ell - max_g)
                        mz_p = ell - (max_bad - u_wt - (1 if vp else 0))
                        mz_m = ell - (max_bad - u_wt - (1 if vm else 0))
                        if has_bc:
                            for r0, r1, r2 in f3_rows[prev + 1 : hi + 1]:
                                if ((c0 & r0) | (c1 & r2) | (c2 & r1)).bit_count() >= mz_p:
                                    raise ValueError("Found low-weight F3 BDC codeword")
                                if ((c0 & r0) | (c1 & r1) | (c2 & r2)).bit_count() >= mz_m:
                                    raise ValueError("Found low-weight F3 BDC codeword")
                        else:
                            for r0, r1, r2 in f3_rows[prev + 1 : hi + 1]:
                                if _popcount((c0 & r0) | (c1 & r2) | (c2 & r1)) >= mz_p:
                                    raise ValueError("Found low-weight F3 BDC codeword")
                                if _popcount((c0 & r0) | (c1 & r1) | (c2 & r2)) >= mz_m:
                                    raise ValueError("Found low-weight F3 BDC codeword")
                        return
                    lim = min(max_last - (rem - 1), (ell + prev) // 2)
                    for i in range(prev + 1, lim + 1):
                        g = i - prev
                        ng = g if g > max_g else max_g
                        r0, r1, r2 = f3_rows[i]
                        dfs(i, rem - 1, ng, vp, (c1 & r0) | (c0 & r1) | (c2 & r2), (c2 & r0) | (c0 & r2) | (c1 & r1))
                        dfs(i, rem - 1, ng, vm, (c1 & r0) | (c0 & r2) | (c2 & r1), (c2 & r0) | (c0 & r1) | (c1 & r2))

                dfs(0, w - 1, 0, b_v0, b1, b2)
    else:
        for w in range(2, max_w + 1):
            trie = ms.canonical_support_trie(w)
            for b_u0, b_v0, b1, b2 in bases:
                if w + b_u0 > max_w:
                    continue
                u_wt = w + b_u0

                def walk_f3b(node: Any, v0: int, c1: int, c2: int) -> None:
                    c0 = (~(c1 | c2)) & mask
                    vp = (v0 + 1) % 3
                    vm = (v0 + 2) % 3
                    if isinstance(node, tuple):
                        mz_p = ell - (max_bad - u_wt - (1 if vp else 0))
                        mz_m = ell - (max_bad - u_wt - (1 if vm else 0))
                        if has_bc:
                            for pos in node:
                                r0, r1, r2 = f3_rows[pos]
                                if ((c0 & r0) | (c1 & r2) | (c2 & r1)).bit_count() >= mz_p:
                                    raise ValueError("Found low-weight F3 BDC codeword")
                                if ((c0 & r0) | (c1 & r1) | (c2 & r2)).bit_count() >= mz_m:
                                    raise ValueError("Found low-weight F3 BDC codeword")
                        else:
                            for pos in node:
                                r0, r1, r2 = f3_rows[pos]
                                if _popcount((c0 & r0) | (c1 & r2) | (c2 & r1)) >= mz_p:
                                    raise ValueError("Found low-weight F3 BDC codeword")
                                if _popcount((c0 & r0) | (c1 & r1) | (c2 & r2)) >= mz_m:
                                    raise ValueError("Found low-weight F3 BDC codeword")
                        return
                    for pos, child in node.items():
                        r0, r1, r2 = f3_rows[pos]
                        walk_f3b(child, vp, (c1 & r0) | (c0 & r1) | (c2 & r2), (c2 & r0) | (c0 & r2) | (c1 & r1))
                        walk_f3b(child, vm, (c1 & r0) | (c0 & r2) | (c2 & r1), (c2 & r0) | (c0 & r1) | (c1 & r2))

                if w == 2:
                    walk_f3b(trie[0], b_v0, b1, b2)
                else:
                    walk_f3b(trie, b_v0, b1, b2)


def _check_f3_4c_half(
    A1: list[int], A2: list[int],
    B1: list[int], B2: list[int],
    NB1: list[int], NB2: list[int],
    AT1: list[int], AT2: list[int],
    m: int,
    mask: int,
    max_bad: int,
) -> None:
    has_bc = _HAS_BIT_COUNT
    A0 = [(~(A1[i] | A2[i])) & mask for i in range(m)]
    B0 = [(~(B1[i] | B2[i])) & mask for i in range(m)]
    NB0 = [(~(NB1[i] | NB2[i])) & mask for i in range(m)]
    AT0 = [(~(AT1[i] | AT2[i])) & mask for i in range(m)]
    max_w = max_bad // 2
    for w in range(1, max_w + 1):
        rem_bad = max_bad - w
        min_z2 = 2 * m - rem_bad
        for w1 in range((w + 1) // 2, w + 1):
            w2 = w - w1
            max_last1 = m - (m + w1 - 1) // w1

            def dfs2(start2: int, rem2: int, x1: int, x2: int, y1: int, y2: int) -> None:
                if rem2 == 0:
                    if _popcount(x1 | x2) + _popcount(y1 | y2) <= rem_bad:
                        raise ValueError("Found low-weight F3 4C codeword")
                    return
                x0 = (~(x1 | x2)) & mask
                y0 = (~(y1 | y2)) & mask
                if rem2 == 1:
                    if has_bc:
                        for j in range(start2, m):
                            b0, b1, b2 = NB0[j], NB1[j], NB2[j]
                            c0, c1, c2 = AT0[j], AT1[j], AT2[j]
                            if ((x0 & b0) | (x1 & b2) | (x2 & b1)).bit_count() + ((y0 & c0) | (y1 & c2) | (y2 & c1)).bit_count() >= min_z2:
                                raise ValueError("Found low-weight F3 4C codeword")
                            if ((x0 & b0) | (x1 & b1) | (x2 & b2)).bit_count() + ((y0 & c0) | (y1 & c1) | (y2 & c2)).bit_count() >= min_z2:
                                raise ValueError("Found low-weight F3 4C codeword")
                    else:
                        for j in range(start2, m):
                            b0, b1, b2 = NB0[j], NB1[j], NB2[j]
                            c0, c1, c2 = AT0[j], AT1[j], AT2[j]
                            if _popcount((x0 & b0) | (x1 & b2) | (x2 & b1)) + _popcount((y0 & c0) | (y1 & c2) | (y2 & c1)) >= min_z2:
                                raise ValueError("Found low-weight F3 4C codeword")
                            if _popcount((x0 & b0) | (x1 & b1) | (x2 & b2)) + _popcount((y0 & c0) | (y1 & c1) | (y2 & c2)) >= min_z2:
                                raise ValueError("Found low-weight F3 4C codeword")
                    return
                lim2 = m - rem2
                for j in range(start2, lim2 + 1):
                    b0, b1, b2 = NB0[j], NB1[j], NB2[j]
                    c0, c1, c2 = AT0[j], AT1[j], AT2[j]
                    dfs2(
                        j + 1, rem2 - 1,
                        (x1 & b0) | (x0 & b1) | (x2 & b2), (x2 & b0) | (x0 & b2) | (x1 & b1),
                        (y1 & c0) | (y0 & c1) | (y2 & c2), (y2 & c0) | (y0 & c2) | (y1 & c1),
                    )
                    dfs2(
                        j + 1, rem2 - 1,
                        (x1 & b0) | (x0 & b2) | (x2 & b1), (x2 & b0) | (x0 & b1) | (x1 & b2),
                        (y1 & c0) | (y0 & c2) | (y2 & c1), (y2 & c0) | (y0 & c1) | (y1 & c2),
                    )

            if w1 == 1:
                dfs2(0, w2, A1[0], A2[0], B1[0], B2[0])
            else:
                def dfs1(prev: int, rem1: int, max_g: int, x1: int, x2: int, y1: int, y2: int) -> None:
                    x0 = (~(x1 | x2)) & mask
                    y0 = (~(y1 | y2)) & mask
                    if rem1 == 1:
                        hi = min(max_last1, (m + prev) // 2, m - max_g)
                        for i in range(prev + 1, hi + 1):
                            a0, a1, a2 = A0[i], A1[i], A2[i]
                            b0, b1, b2 = B0[i], B1[i], B2[i]
                            dfs2(
                                0, w2,
                                (x1 & a0) | (x0 & a1) | (x2 & a2), (x2 & a0) | (x0 & a2) | (x1 & a1),
                                (y1 & b0) | (y0 & b1) | (y2 & b2), (y2 & b0) | (y0 & b2) | (y1 & b1),
                            )
                            dfs2(
                                0, w2,
                                (x1 & a0) | (x0 & a2) | (x2 & a1), (x2 & a0) | (x0 & a1) | (x1 & a2),
                                (y1 & b0) | (y0 & b2) | (y2 & b1), (y2 & b0) | (y0 & b1) | (y1 & b2),
                            )
                        return
                    lim1 = min(max_last1 - (rem1 - 1), (m + prev) // 2)
                    for i in range(prev + 1, lim1 + 1):
                        g = i - prev
                        ng = g if g > max_g else max_g
                        a0, a1, a2 = A0[i], A1[i], A2[i]
                        b0, b1, b2 = B0[i], B1[i], B2[i]
                        dfs1(
                            i, rem1 - 1, ng,
                            (x1 & a0) | (x0 & a1) | (x2 & a2), (x2 & a0) | (x0 & a2) | (x1 & a1),
                            (y1 & b0) | (y0 & b1) | (y2 & b2), (y2 & b0) | (y0 & b2) | (y1 & b1),
                        )
                        dfs1(
                            i, rem1 - 1, ng,
                            (x1 & a0) | (x0 & a2) | (x2 & a1), (x2 & a0) | (x0 & a1) | (x1 & a2),
                            (y1 & b0) | (y0 & b2) | (y2 & b1), (y2 & b0) | (y0 & b1) | (y1 & b2),
                        )

                dfs1(0, w1 - 1, 0, A1[0], A2[0], B1[0], B2[0])


def _check_f9_dc(
    rows: list[tuple[tuple[int, int, int, int, int, int], ...]],
    ell: int,
    mask: int,
    max_bad: int,
    ms: MultSymmetry,
) -> None:
    _, r01, r02, _, i01, i02 = rows[0][0]
    if 1 + _popcount(r01 | r02 | i01 | i02) <= max_bad:
        raise ValueError("Found low-weight F9 DC/CDC codeword at w=1")
    max_w = max_bad // 2
    has_bc = _HAS_BIT_COUNT
    # 4 antipodal scalar pairs in rows[pos]: (0,1)=(1,2), (2,5)=(i,2i), (3,7)=(1+i,2+2i), (6,4)=(1+2i,2+i)
    # In each pair (a, b): b = -a swaps r1<->r2 and i1<->i2 while sharing the EXACT same r0 and i0!
    pair_rows = [
        tuple((rw[a][0], rw[a][1], rw[a][2], rw[a][3], rw[a][4], rw[a][5]) for a in (0, 2, 3, 6))
        for rw in rows
    ]
    if len(ms.H) <= 1:
        for w in range(2, max_w + 1):
            max_last = ell - (ell + w - 1) // w
            min_z = ell - (max_bad - w)

            def dfs(prev: int, rem: int, max_g: int, cr1: int, cr2: int, ci1: int, ci2: int) -> None:
                cr0 = (~(cr1 | cr2)) & mask
                if rem == 1:
                    hi = min(max_last, (ell + prev) // 2, ell - max_g)
                    if has_bc:
                        for prw in pair_rows[prev + 1 : hi + 1]:
                            for br0, br1, br2, bi0, bi1, bi2 in prw:
                                t0 = cr0 & br0
                                zr_p = t0 | (cr1 & br2) | (cr2 & br1)
                                if zr_p.bit_count() >= min_z:
                                    ci0 = (~(ci1 | ci2)) & mask
                                    if (zr_p & ((ci0 & bi0) | (ci1 & bi2) | (ci2 & bi1))).bit_count() >= min_z:
                                        raise ValueError("Found low-weight F9 DC/CDC codeword")
                                zr_m = t0 | (cr1 & br1) | (cr2 & br2)
                                if zr_m.bit_count() >= min_z:
                                    ci0 = (~(ci1 | ci2)) & mask
                                    if (zr_m & ((ci0 & bi0) | (ci1 & bi1) | (ci2 & bi2))).bit_count() >= min_z:
                                        raise ValueError("Found low-weight F9 DC/CDC codeword")
                    else:
                        for prw in pair_rows[prev + 1 : hi + 1]:
                            for br0, br1, br2, bi0, bi1, bi2 in prw:
                                t0 = cr0 & br0
                                zr_p = t0 | (cr1 & br2) | (cr2 & br1)
                                if _popcount(zr_p) >= min_z:
                                    ci0 = (~(ci1 | ci2)) & mask
                                    if _popcount(zr_p & ((ci0 & bi0) | (ci1 & bi2) | (ci2 & bi1))) >= min_z:
                                        raise ValueError("Found low-weight F9 DC/CDC codeword")
                                zr_m = t0 | (cr1 & br1) | (cr2 & br2)
                                if _popcount(zr_m) >= min_z:
                                    ci0 = (~(ci1 | ci2)) & mask
                                    if _popcount(zr_m & ((ci0 & bi0) | (ci1 & bi1) | (ci2 & bi2))) >= min_z:
                                        raise ValueError("Found low-weight F9 DC/CDC codeword")
                    return
                ci0 = (~(ci1 | ci2)) & mask
                lim = min(max_last - (rem - 1), (ell + prev) // 2)
                for i in range(prev + 1, lim + 1):
                    g = i - prev
                    ng = g if g > max_g else max_g
                    for br0, br1, br2, bi0, bi1, bi2 in rows[i]:
                        dfs(
                            i, rem - 1, ng,
                            (cr1 & br0) | (cr0 & br1) | (cr2 & br2),
                            (cr2 & br0) | (cr0 & br2) | (cr1 & br1),
                            (ci1 & bi0) | (ci0 & bi1) | (ci2 & bi2),
                            (ci2 & bi0) | (ci0 & bi2) | (ci1 & bi1),
                        )

            dfs(0, w - 1, 0, r01, r02, i01, i02)
    else:
        for w in range(2, max_w + 1):
            min_z = ell - (max_bad - w)
            trie = ms.canonical_support_trie(w)

            def bind_f9(node: Any) -> Any:
                if isinstance(node, tuple):
                    # Flatten all 4 pairs across all leaf positions into one flat tuple!
                    flat_pairs = []
                    for pos in node:
                        flat_pairs.extend(pair_rows[pos])
                    return (True, tuple(flat_pairs))
                return (False, tuple((rows[pos], bind_f9(child)) for pos, child in node.items()))

            btrie = bind_f9(trie[0] if w == 2 else trie)

            def walk_f9(tagged: Any, cr1: int, cr2: int, ci1: int, ci2: int) -> None:
                cr0 = (~(cr1 | cr2)) & mask
                is_leaf, body = tagged
                if is_leaf:
                    if has_bc:
                        for br0, br1, br2, bi0, bi1, bi2 in body:
                            t0 = cr0 & br0
                            zr_p = t0 | (cr1 & br2) | (cr2 & br1)
                            if zr_p.bit_count() >= min_z:
                                ci0 = (~(ci1 | ci2)) & mask
                                if (zr_p & ((ci0 & bi0) | (ci1 & bi2) | (ci2 & bi1))).bit_count() >= min_z:
                                    raise ValueError("Found low-weight F9 DC codeword")
                            zr_m = t0 | (cr1 & br1) | (cr2 & br2)
                            if zr_m.bit_count() >= min_z:
                                ci0 = (~(ci1 | ci2)) & mask
                                if (zr_m & ((ci0 & bi0) | (ci1 & bi1) | (ci2 & bi2))).bit_count() >= min_z:
                                    raise ValueError("Found low-weight F9 DC codeword")
                    else:
                        for br0, br1, br2, bi0, bi1, bi2 in body:
                            t0 = cr0 & br0
                            zr_p = t0 | (cr1 & br2) | (cr2 & br1)
                            if _popcount(zr_p) >= min_z:
                                ci0 = (~(ci1 | ci2)) & mask
                                if _popcount(zr_p & ((ci0 & bi0) | (ci1 & bi2) | (ci2 & bi1))) >= min_z:
                                    raise ValueError("Found low-weight F9 DC codeword")
                            zr_m = t0 | (cr1 & br1) | (cr2 & br2)
                            if _popcount(zr_m) >= min_z:
                                ci0 = (~(ci1 | ci2)) & mask
                                if _popcount(zr_m & ((ci0 & bi0) | (ci1 & bi1) | (ci2 & bi2))) >= min_z:
                                    raise ValueError("Found low-weight F9 DC codeword")
                    return
                ci0 = (~(ci1 | ci2)) & mask
                for rw, child in body:
                    for br0, br1, br2, bi0, bi1, bi2 in rw:
                        walk_f9(
                            child,
                            (cr1 & br0) | (cr0 & br1) | (cr2 & br2),
                            (cr2 & br0) | (cr0 & br2) | (cr1 & br1),
                            (ci1 & bi0) | (ci0 & bi1) | (ci2 & bi2),
                            (ci2 & bi0) | (ci0 & bi2) | (ci1 & bi1),
                        )

            walk_f9(btrie, r01, r02, i01, i02)


def _check_f9_bdc(
    rows: list[tuple[tuple[int, int, int, int, int, int], ...]],
    ell: int,
    mask: int,
    alpha: int,
    max_bad: int,
    ms: MultSymmetry,
) -> None:
    if 1 + (1 if alpha else 0) + ell <= max_bad:
        raise ValueError("Found low-weight F9 BDC codeword at u_circ=0")
    max_w = max_bad // 2
    has_bc = _HAS_BIT_COUNT
    r0v = (rows[0][0][1], rows[0][0][2], rows[0][0][4], rows[0][0][5])
    bases: list[tuple[int, int, int, int, int, int]] = []
    for u0 in range(9):
        b_u0 = 1 if u0 else 0
        b_v0 = _F9_ADD[_F9_MUL[u0][alpha]][1]
        r_u, i_u = u0 % 3, u0 // 3
        ones_u = (mask if r_u == 1 else 0, mask if r_u == 2 else 0, mask if i_u == 1 else 0, mask if i_u == 2 else 0)
        b1, b2, bi1, bi2 = _f9_add_vec(ones_u, r0v, mask)
        if 1 + b_u0 + (1 if b_v0 else 0) + _popcount(b1 | b2 | bi1 | bi2) <= max_bad:
            raise ValueError("Found low-weight F9 BDC codeword at w=1")
        bases.append((b_u0, b_v0, b1, b2, bi1, bi2))
    f9_add = _F9_ADD
    pair_rows = [
        tuple((rw[a][0], rw[a][1], rw[a][2], rw[a][3], rw[a][4], rw[a][5]) for a in (0, 2, 3, 6))
        for rw in rows
    ]
    pair_sc = ((1, 2), (3, 6), (4, 8), (7, 5))
    if len(ms.H) <= 1:
        for b_u0, b_v0, br1_0, br2_0, bi1_0, bi2_0 in bases:
            for w in range(2, max_w - b_u0 + 1):
                max_last = ell - (ell + w - 1) // w
                u_wt = w + b_u0

                def dfs(prev: int, rem: int, max_g: int, v0: int, cr1: int, cr2: int, ci1: int, ci2: int) -> None:
                    cr0 = (~(cr1 | cr2)) & mask
                    add_v0 = f9_add[v0]
                    if rem == 1:
                        hi = min(max_last, (ell + prev) // 2, ell - max_g)
                        mz_pairs = tuple(
                            (
                                ell - (max_bad - u_wt - (1 if add_v0[sp] else 0)),
                                ell - (max_bad - u_wt - (1 if add_v0[sm] else 0)),
                            )
                            for sp, sm in pair_sc
                        )
                        if has_bc:
                            for prw in pair_rows[prev + 1 : hi + 1]:
                                for (br0, br1, br2, bi0, bi1, bi2), (mzp, mzm) in zip(prw, mz_pairs):
                                    t0 = cr0 & br0
                                    zr_p = t0 | (cr1 & br2) | (cr2 & br1)
                                    if zr_p.bit_count() >= mzp:
                                        ci0 = (~(ci1 | ci2)) & mask
                                        if (zr_p & ((ci0 & bi0) | (ci1 & bi2) | (ci2 & bi1))).bit_count() >= mzp:
                                            raise ValueError("Found low-weight F9 BDC codeword")
                                    zr_m = t0 | (cr1 & br1) | (cr2 & br2)
                                    if zr_m.bit_count() >= mzm:
                                        ci0 = (~(ci1 | ci2)) & mask
                                        if (zr_m & ((ci0 & bi0) | (ci1 & bi1) | (ci2 & bi2))).bit_count() >= mzm:
                                            raise ValueError("Found low-weight F9 BDC codeword")
                        else:
                            for prw in pair_rows[prev + 1 : hi + 1]:
                                for (br0, br1, br2, bi0, bi1, bi2), (mzp, mzm) in zip(prw, mz_pairs):
                                    t0 = cr0 & br0
                                    zr_p = t0 | (cr1 & br2) | (cr2 & br1)
                                    if _popcount(zr_p) >= mzp:
                                        ci0 = (~(ci1 | ci2)) & mask
                                        if _popcount(zr_p & ((ci0 & bi0) | (ci1 & bi2) | (ci2 & bi1))) >= mzp:
                                            raise ValueError("Found low-weight F9 BDC codeword")
                                    zr_m = t0 | (cr1 & br1) | (cr2 & br2)
                                    if _popcount(zr_m) >= mzm:
                                        ci0 = (~(ci1 | ci2)) & mask
                                        if _popcount(zr_m & ((ci0 & bi0) | (ci1 & bi1) | (ci2 & bi2))) >= mzm:
                                            raise ValueError("Found low-weight F9 BDC codeword")
                        return
                    ci0 = (~(ci1 | ci2)) & mask
                    lim = min(max_last - (rem - 1), (ell + prev) // 2)
                    for i in range(prev + 1, lim + 1):
                        g = i - prev
                        ng = g if g > max_g else max_g
                        rw = rows[i]
                        for s in range(8):
                            br0, br1, br2, bi0, bi1, bi2 = rw[s]
                            dfs(
                                i, rem - 1, ng, add_v0[s + 1],
                                (cr1 & br0) | (cr0 & br1) | (cr2 & br2),
                                (cr2 & br0) | (cr0 & br2) | (cr1 & br1),
                                (ci1 & bi0) | (ci0 & bi1) | (ci2 & bi2),
                                (ci2 & bi0) | (ci0 & bi2) | (ci1 & bi1),
                            )

                dfs(0, w - 1, 0, b_v0, br1_0, br2_0, bi1_0, bi2_0)
    else:
        for w in range(2, max_w + 1):
            trie = ms.canonical_support_trie(w)
            for b_u0, b_v0, br1_0, br2_0, bi1_0, bi2_0 in bases:
                if w + b_u0 > max_w:
                    continue
                u_wt = w + b_u0

                def walk_f9b(node: Any, v0: int, cr1: int, cr2: int, ci1: int, ci2: int) -> None:
                    cr0 = (~(cr1 | cr2)) & mask
                    ci0 = (~(ci1 | ci2)) & mask
                    add_v0 = f9_add[v0]
                    if isinstance(node, tuple):
                        mzs = tuple(ell - (max_bad - u_wt - (1 if add_v0[s + 1] else 0)) for s in range(8))
                        if has_bc:
                            for pos in node:
                                rw = rows[pos]
                                for s in range(8):
                                    br0, br1, br2, bi0, bi1, bi2 = rw[s]
                                    mz = mzs[s]
                                    zr = (cr0 & br0) | (cr1 & br2) | (cr2 & br1)
                                    if zr.bit_count() >= mz:
                                        if (zr & ((ci0 & bi0) | (ci1 & bi2) | (ci2 & bi1))).bit_count() >= mz:
                                            raise ValueError("Found low-weight F9 BDC codeword")
                        else:
                            for pos in node:
                                rw = rows[pos]
                                for s in range(8):
                                    br0, br1, br2, bi0, bi1, bi2 = rw[s]
                                    mz = mzs[s]
                                    zr = (cr0 & br0) | (cr1 & br2) | (cr2 & br1)
                                    if _popcount(zr) >= mz:
                                        if _popcount(zr & ((ci0 & bi0) | (ci1 & bi2) | (ci2 & bi1))) >= mz:
                                            raise ValueError("Found low-weight F9 BDC codeword")
                        return
                    for pos, child in node.items():
                        rw = rows[pos]
                        for s in range(8):
                            br0, br1, br2, bi0, bi1, bi2 = rw[s]
                            walk_f9b(
                                child, add_v0[s + 1],
                                (cr1 & br0) | (cr0 & br1) | (cr2 & br2),
                                (cr2 & br0) | (cr0 & br2) | (cr1 & br1),
                                (ci1 & bi0) | (ci0 & bi1) | (ci2 & bi2),
                                (ci2 & bi0) | (ci0 & bi2) | (ci1 & bi1),
                            )

                if w == 2:
                    walk_f9b(trie[0], b_v0, br1_0, br2_0, bi1_0, bi2_0)
                else:
                    walk_f9b(trie, b_v0, br1_0, br2_0, bi1_0, bi2_0)


def _check_f9_4c_half(
    Arows: list[tuple[tuple[int, int, int, int, int, int], ...]],
    Brows: list[tuple[tuple[int, int, int, int, int, int], ...]],
    NBDrows: list[tuple[tuple[int, int, int, int, int, int], ...]],
    ADrows: list[tuple[tuple[int, int, int, int, int, int], ...]],
    m: int,
    mask: int,
    max_bad: int,
) -> None:
    has_bc = _HAS_BIT_COUNT
    max_w = max_bad // 2
    for w in range(1, max_w + 1):
        rem_bad = max_bad - w
        min_z2 = 2 * m - rem_bad
        for w1 in range((w + 1) // 2, w + 1):
            w2 = w - w1
            max_last1 = m - (m + w1 - 1) // w1

            def dfs2(
                start2: int, rem2: int,
                x1: int, x2: int, xi1: int, xi2: int,
                y1: int, y2: int, yi1: int, yi2: int,
            ) -> None:
                if rem2 == 0:
                    if _popcount(x1 | x2 | xi1 | xi2) + _popcount(y1 | y2 | yi1 | yi2) <= rem_bad:
                        raise ValueError("Found low-weight F9 4C codeword")
                    return
                x0 = (~(x1 | x2)) & mask
                xi0 = (~(xi1 | xi2)) & mask
                y0 = (~(y1 | y2)) & mask
                yi0 = (~(yi1 | yi2)) & mask
                if rem2 == 1:
                    if has_bc:
                        for j in range(start2, m):
                            brw = NBDrows[j]
                            arw = ADrows[j]
                            for s in range(8):
                                br0, br1, br2, bi0, bi1, bi2 = brw[s]
                                z1 = (((x0 & br0) | (x1 & br2) | (x2 & br1)) & ((xi0 & bi0) | (xi1 & bi2) | (xi2 & bi1))).bit_count()
                                if z1 + m < min_z2:
                                    continue
                                ar0, ar1, ar2, ai0, ai1, ai2 = arw[s]
                                z2 = (((y0 & ar0) | (y1 & ar2) | (y2 & ar1)) & ((yi0 & ai0) | (yi1 & ai2) | (yi2 & ai1))).bit_count()
                                if z1 + z2 >= min_z2:
                                    raise ValueError("Found low-weight F9 4C codeword")
                    else:
                        for j in range(start2, m):
                            brw = NBDrows[j]
                            arw = ADrows[j]
                            for s in range(8):
                                br0, br1, br2, bi0, bi1, bi2 = brw[s]
                                z1 = _popcount(((x0 & br0) | (x1 & br2) | (x2 & br1)) & ((xi0 & bi0) | (xi1 & bi2) | (xi2 & bi1)))
                                if z1 + m < min_z2:
                                    continue
                                ar0, ar1, ar2, ai0, ai1, ai2 = arw[s]
                                z2 = _popcount(((y0 & ar0) | (y1 & ar2) | (y2 & ar1)) & ((yi0 & ai0) | (yi1 & ai2) | (yi2 & ai1)))
                                if z1 + z2 >= min_z2:
                                    raise ValueError("Found low-weight F9 4C codeword")
                    return
                lim2 = m - rem2
                for j in range(start2, lim2 + 1):
                    brw = NBDrows[j]
                    arw = ADrows[j]
                    for s in range(8):
                        br0, br1, br2, bi0, bi1, bi2 = brw[s]
                        ar0, ar1, ar2, ai0, ai1, ai2 = arw[s]
                        dfs2(
                            j + 1, rem2 - 1,
                            (x1 & br0) | (x0 & br1) | (x2 & br2), (x2 & br0) | (x0 & br2) | (x1 & br1),
                            (xi1 & bi0) | (xi0 & bi1) | (xi2 & bi2), (xi2 & bi0) | (xi0 & bi2) | (xi1 & bi1),
                            (y1 & ar0) | (y0 & ar1) | (y2 & ar2), (y2 & ar0) | (y0 & ar2) | (y1 & ar1),
                            (yi1 & ai0) | (yi0 & ai1) | (yi2 & ai2), (yi2 & ai0) | (yi0 & ai2) | (yi1 & ai1),
                        )

            a0_0 = Arows[0][0]
            b0_0 = Brows[0][0]
            if w1 == 1:
                dfs2(0, w2, a0_0[1], a0_0[2], a0_0[4], a0_0[5], b0_0[1], b0_0[2], b0_0[4], b0_0[5])
            else:
                def dfs1(
                    prev: int, rem1: int, max_g: int,
                    x1: int, x2: int, xi1: int, xi2: int,
                    y1: int, y2: int, yi1: int, yi2: int,
                ) -> None:
                    x0 = (~(x1 | x2)) & mask
                    xi0 = (~(xi1 | xi2)) & mask
                    y0 = (~(y1 | y2)) & mask
                    yi0 = (~(yi1 | yi2)) & mask
                    if rem1 == 1:
                        hi = min(max_last1, (m + prev) // 2, m - max_g)
                        for i in range(prev + 1, hi + 1):
                            arw = Arows[i]
                            brw = Brows[i]
                            for s in range(8):
                                ar0, ar1, ar2, ai0, ai1, ai2 = arw[s]
                                br0, br1, br2, bi0, bi1, bi2 = brw[s]
                                dfs2(
                                    0, w2,
                                    (x1 & ar0) | (x0 & ar1) | (x2 & ar2), (x2 & ar0) | (x0 & ar2) | (x1 & ar1),
                                    (xi1 & ai0) | (xi0 & ai1) | (xi2 & ai2), (xi2 & ai0) | (xi0 & ai2) | (xi1 & ai1),
                                    (y1 & br0) | (y0 & br1) | (y2 & br2), (y2 & br0) | (y0 & br2) | (y1 & br1),
                                    (yi1 & bi0) | (yi0 & bi1) | (yi2 & bi2), (yi2 & bi0) | (yi0 & bi2) | (yi1 & bi1),
                                )
                        return
                    lim1 = min(max_last1 - (rem1 - 1), (m + prev) // 2)
                    for i in range(prev + 1, lim1 + 1):
                        g = i - prev
                        ng = g if g > max_g else max_g
                        arw = Arows[i]
                        brw = Brows[i]
                        for s in range(8):
                            ar0, ar1, ar2, ai0, ai1, ai2 = arw[s]
                            br0, br1, br2, bi0, bi1, bi2 = brw[s]
                            dfs1(
                                i, rem1 - 1, ng,
                                (x1 & ar0) | (x0 & ar1) | (x2 & ar2), (x2 & ar0) | (x0 & ar2) | (x1 & ar1),
                                (xi1 & ai0) | (xi0 & ai1) | (xi2 & ai2), (xi2 & ai0) | (xi0 & ai2) | (xi1 & ai1),
                                (y1 & br0) | (y0 & br1) | (y2 & br2), (y2 & br0) | (y0 & br2) | (y1 & br1),
                                (yi1 & bi0) | (yi0 & bi1) | (yi2 & bi2), (yi2 & bi0) | (yi0 & bi2) | (yi1 & bi1),
                            )

                dfs1(0, w1 - 1, 0, a0_0[1], a0_0[2], a0_0[4], a0_0[5], b0_0[1], b0_0[2], b0_0[4], b0_0[5])


def verify_witness_record(wit: dict[str, Any]) -> dict[str, Any]:
    if not isinstance(wit, dict):
        raise ValueError("Witness must be a JSON object")
    wid = wit.get("id")
    if not isinstance(wid, str) or not WITNESS_ID_RE.match(wid):
        raise ValueError(f"Invalid witness id: {wid!r}")
    if wit.get("kind") != "exact_selfdual":
        raise ValueError(f"{wid}: unsupported witness kind {wit.get('kind')!r}")
    stage = _require_int(wit.get("stage"), f"{wid}.stage")
    if stage != 1:
        raise ValueError(f"{wid}: expected stage=1, got {stage}")
    subkind = wit.get("subkind")
    if subkind not in VALID_SUBKINDS:
        raise ValueError(f"{wid}: unsupported subkind {subkind!r}")

    q = _require_int(wit.get("q"), f"{wid}.q")
    n = _require_int(wit.get("n"), f"{wid}.n")
    k = _require_int(wit.get("k"), f"{wid}.k")
    d = _require_int(wit.get("d"), f"{wid}.d")
    pure = _require_bool(wit.get("pure"), f"{wid}.pure")
    if not pure or k != 0 or d < 1:
        raise ValueError(f"{wid}: invalid base parameters (k={k}, d={d}, pure={pure})")
    if q not in TARGET_HORIZON_BY_Q or not (1 <= n <= TARGET_HORIZON_BY_Q[q]):
        raise ValueError(f"{wid}: (q={q}, n={n}) outside target horizon")
    if d > _quantum_singleton(n, 0):
        raise ValueError(f"{wid}: d={d} exceeds Quantum Singleton bound {_quantum_singleton(n, 0)}")

    if subkind in ("f2_type2_dc", "f2_type2_bdc"):
        exp_keys = {"id", "kind", "stage", "subkind", "q", "n", "k", "d", "pure", "ell", "alpha", "lam", "v1_hex", "v2_hex", "mult_gens"}
        if set(wit.keys()) != exp_keys:
            raise ValueError(f"{wid}: keys mismatch {sorted(wit.keys())}")
        ell = _require_int(wit["ell"], f"{wid}.ell")
        alpha = _require_int(wit["alpha"], f"{wid}.alpha")
        lam = _require_int(wit["lam"], f"{wid}.lam")
        if q != 2 or alpha != 0 or lam != 1 or n % 8 != 0 or d < 4 or d % 4 != 0 or not (2 <= ell <= 62):
            raise ValueError(f"{wid}: invalid F2 Type II parameters")
        is_bdc = subkind == "f2_type2_bdc"
        exp_n = (2 * ell + 2) if is_bdc else (2 * ell)
        if n != exp_n:
            raise ValueError(f"{wid}: n={n} != {exp_n}")
        mask = (1 << ell) - 1
        v1 = _parse_hex_mask(wit["v1_hex"], ell, f"{wid}.v1_hex")
        v2 = _parse_hex_mask(wit["v2_hex"], ell, f"{wid}.v2_hex")
        if v2 != 0:
            raise ValueError(f"{wid}: F2 Type II requires v2_hex='0'")
        a_vec = [(v1 >> i) & 1 for i in range(ell)]
        ms = _validate_mult_gens(wit["mult_gens"], ell, 1, a_vec, wid)
        rows = [_rotl_bits(v1, i, ell, mask) for i in range(ell)]
        if is_bdc:
            if ell % 4 != 3 or _popcount(v1) % 4 != 2:
                raise ValueError(f"{wid}: F2 Type II BDC row weight not 0 mod 4")
            for s in range(1, ell):
                if (_popcount(v1 & rows[s]) & 1) == 0:
                    raise ValueError(f"{wid}: F2 Type II BDC not self-orthogonal at shift {s}")
            _check_f2_bdc(rows, ell, mask, d - 4, ms)
        else:
            if ell % 4 != 0 or _popcount(v1) % 4 != 3:
                raise ValueError(f"{wid}: F2 Type II DC row weight not 0 mod 4")
            for s in range(1, ell):
                if _popcount(v1 & rows[s]) & 1:
                    raise ValueError(f"{wid}: F2 Type II DC not self-orthogonal at shift {s}")
            _check_f2_dc(rows, ell, d - 4, ms)
        fam = "css"

    elif subkind == "f2_type2_4c":
        exp_keys = {"id", "kind", "stage", "subkind", "q", "n", "k", "d", "pure", "m", "lam", "a_hex", "b_hex"}
        if set(wit.keys()) != exp_keys:
            raise ValueError(f"{wid}: keys mismatch {sorted(wit.keys())}")
        m = _require_int(wit["m"], f"{wid}.m")
        lam = _require_int(wit["lam"], f"{wid}.lam")
        if q != 2 or lam != 1 or n != 4 * m or n % 8 != 0 or d < 4 or d % 4 != 0 or not (2 <= m <= 62):
            raise ValueError(f"{wid}: invalid F2 Type II 4C parameters")
        mask = (1 << m) - 1
        av = _parse_hex_mask(wit["a_hex"], m, f"{wid}.a_hex")
        bv = _parse_hex_mask(wit["b_hex"], m, f"{wid}.b_hex")
        if (_popcount(av) + _popcount(bv)) % 4 != 3:
            raise ValueError(f"{wid}: F2 Type II 4C row weight not 0 mod 4")
        atv = 0
        btv = 0
        for i in range(m):
            j = (m - i) % m
            if (av >> i) & 1:
                atv |= 1 << j
            if (bv >> i) & 1:
                btv |= 1 << j
        Ar = [_rotl_bits(av, i, m, mask) for i in range(m)]
        Br = [_rotl_bits(bv, i, m, mask) for i in range(m)]
        ATr = [_rotl_bits(atv, i, m, mask) for i in range(m)]
        BTr = [_rotl_bits(btv, i, m, mask) for i in range(m)]
        for s in range(1, m):
            if (_popcount(av & Ar[s]) + _popcount(bv & Br[s])) & 1:
                raise ValueError(f"{wid}: F2 Type II 4C not self-orthogonal at shift {s}")
        _check_f2_4c_half(Ar, Br, BTr, ATr, m, d - 4)
        _check_f2_4c_half(ATr, Br, BTr, Ar, m, d - 4)
        fam = "css"

    elif subkind in ("f4_herm_dc", "f4_herm_cdc", "f4_herm_bdc"):
        exp_keys = {"id", "kind", "stage", "subkind", "q", "n", "k", "d", "pure", "ell", "alpha", "lam", "v1_hex", "v2_hex", "mult_gens"}
        if set(wit.keys()) != exp_keys:
            raise ValueError(f"{wid}: keys mismatch {sorted(wit.keys())}")
        ell = _require_int(wit["ell"], f"{wid}.ell")
        alpha = _require_int(wit["alpha"], f"{wid}.alpha")
        lam = _require_int(wit["lam"], f"{wid}.lam")
        if q != 2 or d < 2 or d % 2 != 0 or not (2 <= ell <= 62):
            raise ValueError(f"{wid}: invalid F4 Hermitian parameters")
        is_bdc = subkind == "f4_herm_bdc"
        exp_n = (2 * ell + 2) if is_bdc else (2 * ell)
        if n != exp_n:
            raise ValueError(f"{wid}: n={n} != {exp_n}")
        if subkind == "f4_herm_cdc":
            if lam not in (2, 3) or alpha != 0:
                raise ValueError(f"{wid}: f4_herm_cdc requires lam in {{2,3}} and alpha=0")
        else:
            if lam != 1:
                raise ValueError(f"{wid}: {subkind} requires lam=1")
        mask = (1 << ell) - 1
        v1 = _parse_hex_mask(wit["v1_hex"], ell, f"{wid}.v1_hex")
        v2 = _parse_hex_mask(wit["v2_hex"], ell, f"{wid}.v2_hex")
        a_vec = [((v1 >> i) & 1) | (((v2 >> i) & 1) << 1) for i in range(ell)]
        ms = _validate_mult_gens(wit["mult_gens"], ell, lam, a_vec, wid)
        flat_rows: list[tuple[int, int, int, int, int, int]] = []
        for i in range(ell):
            lo, hi = _f4_crot(v1, v2, i, ell, mask, lam)
            flat_rows.append((lo, hi, hi, lo ^ hi, lo ^ hi, lo))
        if is_bdc:
            if alpha not in (0, 1) or ((alpha + ell) & 1) != 1:
                raise ValueError(f"{wid}: F4 BDC invalid alpha={alpha} for ell={ell}")
            if _f4_hdot_bits(v1, v2, v1, v2) != 0:
                raise ValueError(f"{wid}: F4 BDC diagonal Hermitian dot != 0")
            sum_a = (_popcount(v1) & 1) | ((_popcount(v2) & 1) << 1)
            if sum_a != alpha:
                raise ValueError(f"{wid}: F4 BDC row sum {sum_a} != alpha={alpha}")
            for s in range(1, ell):
                if _f4_hdot_bits(v1, v2, flat_rows[s][0], flat_rows[s][1]) != 1:
                    raise ValueError(f"{wid}: F4 BDC not Hermitian orthogonal at shift {s}")
            _check_f4_bdc(flat_rows, ell, mask, alpha, d - 2, ms)
        else:
            if alpha != 0 or _f4_hdot_bits(v1, v2, v1, v2) != 1:
                raise ValueError(f"{wid}: F4 DC/CDC diagonal Hermitian dot != 1")
            for s in range(1, ell):
                if _f4_hdot_bits(v1, v2, flat_rows[s][0], flat_rows[s][1]) != 0:
                    raise ValueError(f"{wid}: F4 DC/CDC not Hermitian orthogonal at shift {s}")
            _check_f4_dc(flat_rows, ell, d - 2, ms)
        fam = "fq2_hermitian"

    elif subkind == "f4_herm_4c":
        exp_keys = {"id", "kind", "stage", "subkind", "q", "n", "k", "d", "pure", "m", "lam", "a1_hex", "a2_hex", "b1_hex", "b2_hex"}
        if set(wit.keys()) != exp_keys:
            raise ValueError(f"{wid}: keys mismatch {sorted(wit.keys())}")
        m = _require_int(wit["m"], f"{wid}.m")
        lam = _require_int(wit["lam"], f"{wid}.lam")
        if q != 2 or lam not in (1, 2, 3) or n != 4 * m or d < 2 or d % 2 != 0 or not (2 <= m <= 62):
            raise ValueError(f"{wid}: invalid F4 4C parameters")
        mask = (1 << m) - 1
        a1 = _parse_hex_mask(wit["a1_hex"], m, f"{wid}.a1_hex")
        a2 = _parse_hex_mask(wit["a2_hex"], m, f"{wid}.a2_hex")
        b1 = _parse_hex_mask(wit["b1_hex"], m, f"{wid}.b1_hex")
        b2 = _parse_hex_mask(wit["b2_hex"], m, f"{wid}.b2_hex")
        ad1, ad2 = _f4_star_masks(a1, a2, m, lam)
        bd1, bd2 = _f4_star_masks(b1, b2, m, lam)

        def build_f4_flat(x1: int, x2: int) -> list[tuple[int, int, int, int, int, int]]:
            out = []
            for i in range(m):
                lo, hi = _f4_crot(x1, x2, i, m, mask, lam)
                out.append((lo, hi, hi, lo ^ hi, lo ^ hi, lo))
            return out

        Aflat = build_f4_flat(a1, a2)
        Bflat = build_f4_flat(b1, b2)
        ADflat = build_f4_flat(ad1, ad2)
        BDflat = build_f4_flat(bd1, bd2)
        if (_f4_hdot_bits(a1, a2, a1, a2) ^ _f4_hdot_bits(b1, b2, b1, b2)) != 1:
            raise ValueError(f"{wid}: F4 4C diagonal Hermitian dot != 1")
        for s in range(1, m):
            if (_f4_hdot_bits(a1, a2, Aflat[s][0], Aflat[s][1]) ^ _f4_hdot_bits(b1, b2, Bflat[s][0], Bflat[s][1])) != 0:
                raise ValueError(f"{wid}: F4 4C not Hermitian orthogonal at shift {s}")
        _check_f4_4c_half(Aflat, Bflat, BDflat, ADflat, m, d - 2)
        _check_f4_4c_half(ADflat, Bflat, BDflat, Aflat, m, d - 2)
        fam = "fq2_hermitian"

    elif subkind in ("f3_type3_ndc", "f3_type3_bdc"):
        exp_keys = {"id", "kind", "stage", "subkind", "q", "n", "k", "d", "pure", "ell", "alpha", "lam", "v1_hex", "v2_hex", "mult_gens"}
        if set(wit.keys()) != exp_keys:
            raise ValueError(f"{wid}: keys mismatch {sorted(wit.keys())}")
        ell = _require_int(wit["ell"], f"{wid}.ell")
        alpha = _require_int(wit["alpha"], f"{wid}.alpha")
        lam = _require_int(wit["lam"], f"{wid}.lam")
        if q != 3 or n % 4 != 0 or d < 3 or d % 3 != 0 or not (2 <= ell <= 62):
            raise ValueError(f"{wid}: invalid F3 Type III parameters")
        is_bdc = subkind == "f3_type3_bdc"
        exp_n = (2 * ell + 2) if is_bdc else (2 * ell)
        if n != exp_n:
            raise ValueError(f"{wid}: n={n} != {exp_n}")
        if subkind == "f3_type3_ndc":
            if lam != 2 or alpha != 0:
                raise ValueError(f"{wid}: f3_type3_ndc requires lam=2 and alpha=0")
        else:
            if lam != 1:
                raise ValueError(f"{wid}: {subkind} requires lam=1")
        mask = (1 << ell) - 1
        v1 = _parse_hex_mask(wit["v1_hex"], ell, f"{wid}.v1_hex")
        v2 = _parse_hex_mask(wit["v2_hex"], ell, f"{wid}.v2_hex")
        if (v1 & v2) != 0:
            raise ValueError(f"{wid}: F3 bitmasks v1 and v2 overlap")
        a_vec = [1 if ((v1 >> i) & 1) else (2 if ((v2 >> i) & 1) else 0) for i in range(ell)]
        ms = _validate_mult_gens(wit["mult_gens"], ell, lam, a_vec, wid)
        rp1, rp2 = [], []
        for i in range(ell):
            r1, r2 = _f3_crot(v1, v2, i, ell, mask, lam)
            rp1.append(r1)
            rp2.append(r2)
        if is_bdc:
            if not (0 <= alpha <= 2) or (alpha * alpha + ell) % 3 != 2:
                raise ValueError(f"{wid}: F3 BDC border orthogonality failed")
            sum_a = (_popcount(v1) - _popcount(v2)) % 3
            if (alpha + sum_a) % 3 != 0 or _f3_dot_bits(v1, v2, v1, v2) != 1:
                raise ValueError(f"{wid}: F3 BDC row dot / sum failed")
            for s in range(1, ell):
                if _f3_dot_bits(v1, v2, rp1[s], rp2[s]) != 2:
                    raise ValueError(f"{wid}: F3 BDC not orthogonal at shift {s}")
            _check_f3_bdc(rp1, rp2, ell, mask, alpha, d - 3, ms)
        else:
            if alpha != 0 or _f3_dot_bits(v1, v2, v1, v2) != 2:
                raise ValueError(f"{wid}: F3 NDC diagonal dot != 2")
            for s in range(1, ell):
                if _f3_dot_bits(v1, v2, rp1[s], rp2[s]) != 0:
                    raise ValueError(f"{wid}: F3 NDC not orthogonal at shift {s}")
            _check_f3_dc(rp1, rp2, ell, mask, d - 3, ms)
        fam = "css"

    elif subkind == "f3_type3_4c":
        exp_keys = {"id", "kind", "stage", "subkind", "q", "n", "k", "d", "pure", "m", "lam", "a1_hex", "a2_hex", "b1_hex", "b2_hex"}
        if set(wit.keys()) != exp_keys:
            raise ValueError(f"{wid}: keys mismatch {sorted(wit.keys())}")
        m = _require_int(wit["m"], f"{wid}.m")
        lam = _require_int(wit["lam"], f"{wid}.lam")
        if q != 3 or lam not in (1, 2) or n != 4 * m or d < 3 or d % 3 != 0 or not (2 <= m <= 62):
            raise ValueError(f"{wid}: invalid F3 4C parameters")
        mask = (1 << m) - 1
        a1 = _parse_hex_mask(wit["a1_hex"], m, f"{wid}.a1_hex")
        a2 = _parse_hex_mask(wit["a2_hex"], m, f"{wid}.a2_hex")
        b1 = _parse_hex_mask(wit["b1_hex"], m, f"{wid}.b1_hex")
        b2 = _parse_hex_mask(wit["b2_hex"], m, f"{wid}.b2_hex")
        if (a1 & a2) != 0 or (b1 & b2) != 0:
            raise ValueError(f"{wid}: F3 4C bitmasks overlap")
        at1, at2 = _f3_star_masks(a1, a2, m, lam)
        bt1, bt2 = _f3_star_masks(b1, b2, m, lam)
        Ar1, Ar2, Br1, Br2, ATr1, ATr2, BTr1, BTr2 = [], [], [], [], [], [], [], []
        for i in range(m):
            x1, x2 = _f3_crot(a1, a2, i, m, mask, lam)
            Ar1.append(x1); Ar2.append(x2)
            x1, x2 = _f3_crot(b1, b2, i, m, mask, lam)
            Br1.append(x1); Br2.append(x2)
            x1, x2 = _f3_crot(at1, at2, i, m, mask, lam)
            ATr1.append(x1); ATr2.append(x2)
            x1, x2 = _f3_crot(bt1, bt2, i, m, mask, lam)
            BTr1.append(x1); BTr2.append(x2)
        if (_f3_dot_bits(a1, a2, a1, a2) + _f3_dot_bits(b1, b2, b1, b2)) % 3 != 2:
            raise ValueError(f"{wid}: F3 4C diagonal dot != 2")
        for s in range(1, m):
            if (_f3_dot_bits(a1, a2, Ar1[s], Ar2[s]) + _f3_dot_bits(b1, b2, Br1[s], Br2[s])) % 3 != 0:
                raise ValueError(f"{wid}: F3 4C not orthogonal at shift {s}")
        _check_f3_4c_half(Ar1, Ar2, Br1, Br2, BTr2, BTr1, ATr1, ATr2, m, mask, d - 3)
        _check_f3_4c_half(ATr1, ATr2, Br2, Br1, BTr1, BTr2, Ar1, Ar2, m, mask, d - 3)
        fam = "css"

    elif subkind in ("f9_herm_dc", "f9_herm_cdc", "f9_herm_bdc"):
        exp_keys = {"id", "kind", "stage", "subkind", "q", "n", "k", "d", "pure", "ell", "alpha", "lam", "a_coeffs", "mult_gens"}
        if set(wit.keys()) != exp_keys:
            raise ValueError(f"{wid}: keys mismatch {sorted(wit.keys())}")
        ell = _require_int(wit["ell"], f"{wid}.ell")
        alpha = _require_int(wit["alpha"], f"{wid}.alpha")
        lam = _require_int(wit["lam"], f"{wid}.lam")
        if q != 3 or not (2 <= ell <= 62):
            raise ValueError(f"{wid}: invalid F9 Hermitian parameters")
        is_bdc = subkind == "f9_herm_bdc"
        exp_n = (2 * ell + 2) if is_bdc else (2 * ell)
        if n != exp_n:
            raise ValueError(f"{wid}: n={n} != {exp_n}")
        if subkind == "f9_herm_cdc":
            if lam not in (2, 3, 6) or alpha != 0:
                raise ValueError(f"{wid}: f9_herm_cdc requires lam in {{2,3,6}} and alpha=0")
        else:
            if lam != 1:
                raise ValueError(f"{wid}: {subkind} requires lam=1")
        a_coeffs = _parse_f9_coeffs(wit["a_coeffs"], ell, f"{wid}.a_coeffs")
        ms = _validate_mult_gens(wit["mult_gens"], ell, lam, a_coeffs, wid)
        mask = (1 << ell) - 1
        av = _f9_coeffs_to_vec(a_coeffs)
        rvecs = [_f9_crot(av, i, ell, mask, lam) for i in range(ell)]
        if is_bdc:
            if not (0 <= alpha < 9) or (_F9_NORM[alpha] + ell) % 3 != 2:
                raise ValueError(f"{wid}: F9 BDC border norm check failed for alpha={alpha}, ell={ell}")
            sum_a = 0
            for c in a_coeffs:
                sum_a = _F9_ADD[sum_a][c]
            if sum_a != _F9_NEG[_F9_CONJ[alpha]]:
                raise ValueError(f"{wid}: F9 BDC row sum {sum_a} != -conj(alpha)")
            if _f9_hdot_vec(av, av) != 1:
                raise ValueError(f"{wid}: F9 BDC diagonal Hermitian dot != 1")
            for s in range(1, ell):
                if _f9_hdot_vec(av, rvecs[s]) != 2:
                    raise ValueError(f"{wid}: F9 BDC not Hermitian orthogonal at shift {s}")
            rows = [_make_f9_row_table(rv, mask) for rv in rvecs]
            _check_f9_bdc(rows, ell, mask, alpha, d - 1, ms)
        else:
            if alpha != 0 or _f9_hdot_vec(av, av) != 2:
                raise ValueError(f"{wid}: F9 DC/CDC diagonal Hermitian dot != 2")
            for s in range(1, ell):
                if _f9_hdot_vec(av, rvecs[s]) != 0:
                    raise ValueError(f"{wid}: F9 DC/CDC not Hermitian orthogonal at shift {s}")
            rows = [_make_f9_row_table(rv, mask) for rv in rvecs]
            _check_f9_dc(rows, ell, mask, d - 1, ms)
        fam = "fq2_hermitian"

    else:  # f9_herm_4c
        exp_keys = {"id", "kind", "stage", "subkind", "q", "n", "k", "d", "pure", "m", "lam", "a_coeffs", "b_coeffs"}
        if set(wit.keys()) != exp_keys:
            raise ValueError(f"{wid}: keys mismatch {sorted(wit.keys())}")
        m = _require_int(wit["m"], f"{wid}.m")
        lam = _require_int(wit["lam"], f"{wid}.lam")
        if q != 3 or lam not in (1, 2, 3, 6) or n != 4 * m or not (2 <= m <= 62):
            raise ValueError(f"{wid}: invalid F9 4C parameters")
        a_coeffs = _parse_f9_coeffs(wit["a_coeffs"], m, f"{wid}.a_coeffs")
        b_coeffs = _parse_f9_coeffs(wit["b_coeffs"], m, f"{wid}.b_coeffs")
        ad_coeffs = _f9_star_coeffs(a_coeffs, m, lam)
        bd_coeffs = _f9_star_coeffs(b_coeffs, m, lam)
        mask = (1 << m) - 1
        av = _f9_coeffs_to_vec(a_coeffs)
        bv = _f9_coeffs_to_vec(b_coeffs)
        adv = _f9_coeffs_to_vec(ad_coeffs)
        bdv = _f9_coeffs_to_vec(bd_coeffs)
        nbv = _f9_scale_vec(bv, 2, mask)
        nbdv = _f9_scale_vec(bdv, 2, mask)
        Arv = [_f9_crot(av, i, m, mask, lam) for i in range(m)]
        Brv = [_f9_crot(bv, i, m, mask, lam) for i in range(m)]
        if _F9_ADD[_f9_hdot_vec(av, av)][_f9_hdot_vec(bv, bv)] != 2:
            raise ValueError(f"{wid}: F9 4C diagonal Hermitian dot != 2")
        for s in range(1, m):
            if _F9_ADD[_f9_hdot_vec(av, Arv[s])][_f9_hdot_vec(bv, Brv[s])] != 0:
                raise ValueError(f"{wid}: F9 4C not Hermitian orthogonal at shift {s}")
        Ar = [_make_f9_row_table(rv, mask) for rv in Arv]
        Br = [_make_f9_row_table(rv, mask) for rv in Brv]
        ADr = [_make_f9_row_table(_f9_crot(adv, i, m, mask, lam), mask) for i in range(m)]
        BDr = [_make_f9_row_table(_f9_crot(bdv, i, m, mask, lam), mask) for i in range(m)]
        NBDr = [_make_f9_row_table(_f9_crot(nbdv, i, m, mask, lam), mask) for i in range(m)]
        NBr = [_make_f9_row_table(_f9_crot(nbv, i, m, mask, lam), mask) for i in range(m)]
        _check_f9_4c_half(Ar, Br, NBDr, ADr, m, mask, d - 1)
        _check_f9_4c_half(ADr, NBr, BDr, Ar, m, mask, d - 1)
        fam = "fq2_hermitian"

    return {
        "q": q,
        "n": n,
        "k": 0,
        "d": d,
        "pure_to": d,
        "mode": "pure",
        "family": fam,
        "parents": [],
        "stage": 1,
        "kind": "exact_selfdual",
        "subkind": subkind,
    }
