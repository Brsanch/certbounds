#!/usr/bin/env python3
"""Standalone pure-stdlib verifier for the expanded quantum code bounds bundle.

Uses only the included proof modules, Python stdlib and local C++17 compilers.
  1. Verifies manifest.json SHA-256 digests and rejects unhashed/extra files or symlinks.
  2. Verifies every lower-bound witness in data/lower_witnesses.jsonl:
       - Strict JSON schema and canonical anonymous IDs
       - Exact F_p symplectic isotropy (H_X H_Z^T - H_Z H_X^T == 0 mod p) in Python
       - Exact F_p row rank (rank([H_X | H_Z]) == m*(n - k)) in Python
       - Exact minimum distance >= d and exact purity flag via compiled distance_checker
  3. Verifies every upper-bound certificate in data/upper_certificates.jsonl
     using exact fractions.Fraction arithmetic (1997-1999 Shor-Laflamme + Rains shadow).
  4. Verifies data/propagation_dag.jsonl (acyclic, well-founded, all rule preconditions
     checked strictly) and independently replays the 8 textbook additive lower rules +
     3 upper contrapositives from base bounds and verified seeds, confirming the seed archive.
  5. Replays the full horizon, including all native, algebraic and published shadow proofs.
"""

from __future__ import annotations

import argparse
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
import functools
import gzip
import hashlib
import importlib.util
import json
import math
import os
from pathlib import Path
import re
import stat
import subprocess
import sys
import time
import tempfile
from typing import Any

sys.dont_write_bytecode = True

LOWER_KEYS = frozenset({"id", "q", "p", "m", "n", "k", "d", "pure", "H_X", "H_Z"})
UPPER_KEYS = frozenset({"id", "q", "n", "k", "d", "pure", "dual"})
DUAL_KEYS = frozenset({
    "y_a0",
    "y_sum",
    "y_pure_zero",
    "y_macwilliams_eq",
    "y_macwilliams_ub",
    "y_shadow_eq",
    "y_shadow_ub",
})
DUAL_SUBDICT_KEYS = (
    "y_pure_zero",
    "y_macwilliams_eq",
    "y_macwilliams_ub",
    "y_shadow_eq",
    "y_shadow_ub",
)
DAG_KEYS = frozenset({"id", "dir", "q", "n", "k", "cell", "rule", "value", "pure_to", "parents"})
SUMMARY_KEYS = frozenset({
    "qs",
    "max_n",
    "max_n_by_q",
    "total_cells",
    "exact_cells",
    "open_cells",
    "conflicts",
    "lower_witnesses",
    "upper_certificates",
    "propagation_edges",
})
OPTIONAL_SUMMARY_KEYS = frozenset({"algebraic_witnesses"})
LOWER_RULES = frozenset({
    "lengthening",
    "subcode",
    "puncturing",
    "shortening",
    "direct_sum",
    "symbol_split",
    "concatenation",
    "gen_concat",
})
UPPER_RULES = frozenset({"lengthening_upper", "subcode_upper", "puncturing_upper"})

LOWER_ID_RE = re.compile(r"^w-[0-9]{4,}$")
UPPER_ID_RE = re.compile(r"^u-[0-9]{4,}$")
EDGE_ID_RE = re.compile(r"^e-[0-9]{5,}$")
CELL_ID_RE = re.compile(r"^q([0-9]+)-n([0-9]+)-k([0-9]+)$")
EXACT_RATIONAL_RE = re.compile(r"^(?:0|-?[1-9][0-9]*(?:/[1-9][0-9]*)?)$")
EXACT_INT_KEY_RE = re.compile(r"^(?:0|[1-9][0-9]*)$")


def _require_int(val: Any, name: str) -> int:
    if not isinstance(val, int) or isinstance(val, bool):
        raise ValueError(f"{name}: expected int (not bool/float), got {type(val).__name__}")
    return val


def _require_bool(val: Any, name: str) -> bool:
    if not isinstance(val, bool):
        raise ValueError(f"{name}: expected bool, got {type(val).__name__}")
    return val


def _is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def _quantum_singleton(n: int, k: int) -> int:
    return (n - k) // 2 + 1


def _reject_float_constant(tok: str) -> None:
    raise ValueError(f"Non-finite JSON constant forbidden: {tok}")


def _reject_float(s: str) -> Any:
    raise ValueError(f"Floating-point literal forbidden in exact verification payload: {s}")


def _reject_duplicate_keys(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    obj: dict[str, Any] = {}
    for k, v in pairs:
        if k in obj:
            raise ValueError(f"Duplicate JSON key: {k!r}")
        obj[k] = v
    return obj


def _load_strict_json(text: str) -> Any:
    return json.loads(
        text,
        object_pairs_hook=_reject_duplicate_keys,
        parse_float=_reject_float,
        parse_constant=_reject_float_constant,
    )


def _sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        while True:
            chunk = f.read(1 << 20)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def verify_manifest(bundle_dir: Path) -> int:
    manifest_path = bundle_dir / "manifest.json"
    if not manifest_path.exists() and not manifest_path.is_symlink():
        raise ValueError("manifest.json missing")
    mst = os.lstat(manifest_path)
    if not stat.S_ISREG(mst.st_mode):
        raise ValueError("manifest.json must be a regular file (not symlink/FIFO/device)")
    manifest = _load_strict_json(manifest_path.read_text(encoding="utf-8"))
    if not isinstance(manifest, dict) or set(manifest.keys()) != {"files"}:
        raise ValueError("manifest.json must have exact top-level key {'files'}")
    files_map = manifest["files"]
    if not isinstance(files_map, dict) or not files_map:
        raise ValueError("manifest.json 'files' must be a non-empty object")

    actual_files: set[str] = set()
    for root, dirs, files in os.walk(bundle_dir, followlinks=False):
        root_p = Path(root)
        if root_p != bundle_dir and not dirs and not files:
            raise ValueError(f"Empty directory forbidden in bundle: {root_p.relative_to(bundle_dir).as_posix()}")
        for d in dirs:
            dp = root_p / d
            dst = os.lstat(dp)
            if stat.S_ISLNK(dst.st_mode):
                raise ValueError(f"Symlink directory forbidden in bundle: {dp.relative_to(bundle_dir).as_posix()}")
            if not stat.S_ISDIR(dst.st_mode):
                raise ValueError(f"Non-directory entry forbidden in bundle: {dp.relative_to(bundle_dir).as_posix()}")
        for fn in files:
            fp = root_p / fn
            rel = fp.relative_to(bundle_dir).as_posix()
            fst = os.lstat(fp)
            if stat.S_ISLNK(fst.st_mode):
                raise ValueError(f"Symlink file forbidden in bundle: {rel}")
            if not stat.S_ISREG(fst.st_mode):
                raise ValueError(f"Non-regular file forbidden in bundle: {rel}")
            if fst.st_size >= 45_000_000:
                raise ValueError(f"Bundle file too large: {rel}")
            if rel == "manifest.json":
                continue
            actual_files.add(rel)

    listed_files = set(files_map.keys())
    extra = sorted(actual_files - listed_files)
    if extra:
        raise ValueError(f"Unhashed/extra file(s) present in bundle: {extra}")
    missing = sorted(listed_files - actual_files)
    if missing:
        raise ValueError(f"Manifest file(s) missing from bundle: {missing}")

    for rel in sorted(listed_files):
        if rel.startswith("/") or ".." in Path(rel).parts:
            raise ValueError(f"Invalid manifest path: {rel}")
        expected_hex = files_map[rel]
        if not isinstance(expected_hex, str) or len(expected_hex) != 64:
            raise ValueError(f"Invalid SHA-256 digest for {rel}")
        got_hex = _sha256_file(bundle_dir / rel)
        if got_hex != expected_hex:
            raise ValueError(f"SHA-256 mismatch for {rel}: expected {expected_hex}, got {got_hex}")
    return len(listed_files)


def _rank_fp(rows: list[list[int]], ncols: int, p: int) -> int:
    # Fast exact Gaussian elimination over F_p using Python big-int bitmask for p == 2.
    if p == 2:
        basis: dict[int, int] = {}
        rk = 0
        for row in rows:
            v = 0
            for c, val in enumerate(row):
                if val:
                    v |= 1 << c
            while v:
                lb = v & -v
                bv = basis.get(lb)
                if bv is None:
                    basis[lb] = v
                    rk += 1
                    break
                v ^= bv
        return rk
    mat = [list(r) for r in rows]
    nrows = len(mat)
    rk = 0
    for c in range(ncols):
        if rk >= nrows:
            break
        piv = -1
        for i in range(rk, nrows):
            if mat[i][c] % p != 0:
                piv = i
                break
        if piv < 0:
            continue
        if piv != rk:
            mat[rk], mat[piv] = mat[piv], mat[rk]
        ip = pow(mat[rk][c], p - 2, p)
        prow = mat[rk]
        if ip != 1:
            for j in range(c, ncols):
                prow[j] = (prow[j] * ip) % p
        for i in range(rk + 1, nrows):
            fac = mat[i][c]
            if fac:
                irow = mat[i]
                for j in range(c, ncols):
                    if prow[j]:
                        irow[j] = (irow[j] - fac * prow[j]) % p
        rk += 1
    return rk


def validate_lower_record(rec: Any, *, check_algebra: bool = True) -> dict[str, Any]:
    if not isinstance(rec, dict):
        raise ValueError("Lower witness must be a JSON object")
    if set(rec.keys()) != LOWER_KEYS:
        raise ValueError(f"Lower witness keys mismatch: got {sorted(rec.keys())}, expected {sorted(LOWER_KEYS)}")
    wid = rec["id"]
    if not isinstance(wid, str) or not LOWER_ID_RE.fullmatch(wid):
        raise ValueError(f"Invalid lower witness id: {wid!r}")
    q = _require_int(rec["q"], f"{wid}.q")
    p = _require_int(rec["p"], f"{wid}.p")
    m = _require_int(rec["m"], f"{wid}.m")
    n = _require_int(rec["n"], f"{wid}.n")
    k = _require_int(rec["k"], f"{wid}.k")
    d = _require_int(rec["d"], f"{wid}.d")
    pure = _require_bool(rec["pure"], f"{wid}.pure")

    if not _is_prime(p) or p > 251:
        raise ValueError(f"{wid}: p must be prime in [2, 251], got {p}")
    if m < 1 or q != p ** m:
        raise ValueError(f"{wid}: expected q == p**m with m >= 1, got q={q}, p={p}, m={m}")
    if n < 1 or n > 256 or 2 * m * n > 1024:
        raise ValueError(f"{wid}: out of range n={n}, m={m}")
    if not (0 <= k <= n):
        raise ValueError(f"{wid}: k={k} out of range [0, {n}]")
    if not (2 <= d <= _quantum_singleton(n, k)):
        raise ValueError(f"{wid}: d={d} out of range [2, {_quantum_singleton(n, k)}]")
    if k == 0 and not pure:
        raise ValueError(f"{wid}: self-dual code (k=0) must have pure=true")

    r = m * (n - k)
    nm = m * n
    hx = rec["H_X"]
    hz = rec["H_Z"]
    if not isinstance(hx, list) or not isinstance(hz, list) or len(hx) != r or len(hz) != r:
        raise ValueError(f"{wid}: H_X and H_Z must be lists of {r} rows")

    for name, mat in (("H_X", hx), ("H_Z", hz)):
        for i, row in enumerate(mat):
            if not isinstance(row, list) or len(row) != nm:
                raise ValueError(f"{wid}: {name}[{i}] must have length {nm}")
            for j, val in enumerate(row):
                v = _require_int(val, f"{wid}.{name}[{i}][{j}]")
                if v < 0 or v >= p:
                    raise ValueError(f"{wid}: {name}[{i}][{j}]={v} out of [0, {p - 1}]")

    combined: list[list[int]] = []
    if check_algebra:
        # Independent Python symplectic isotropy check: H_X * H_Z^T - H_Z * H_X^T == 0 (mod p).
        for a in range(r):
            hxa = hx[a]
            hza = hz[a]
            for b in range(a, r):
                hxb = hx[b]
                hzb = hz[b]
                acc = 0
                for c in range(nm):
                    acc += hxa[c] * hzb[c] - hza[c] * hxb[c]
                if acc % p != 0:
                    raise ValueError(f"{wid}: symplectic isotropy failed at rows ({a}, {b}) mod {p}")

        # Independent Python F_p row rank check.
        combined = [hx[i] + hz[i] for i in range(r)]
        rk = _rank_fp(combined, 2 * nm, p)
        if rk != r:
            raise ValueError(f"{wid}: F_p rank {rk} != expected {r}")

    return {
        "id": wid,
        "q": q,
        "p": p,
        "m": m,
        "n": n,
        "k": k,
        "d": d,
        "pure": pure,
        "H_block": combined,
    }


def _check_chunk_with_cpp(args: tuple[str, list[dict[str, Any]], float]) -> list[dict[str, Any]]:
    checker_bin, chunk, timeout_sec = args
    lines: list[str] = []
    for item in chunk:
        lines.append(
            f"BLOCK_SYMP {item['id']} {item['p']} {item['m']} {item['n']} "
            f"{item['k']} {item['d']} {timeout_sec:.3f}"
        )
        for row in item["H_block"]:
            lines.append(" ".join(str(x) for x in row))
    payload = "\n".join(lines) + "\n"
    proc = subprocess.run(
        [checker_bin],
        input=payload,
        capture_output=True,
        text=True,
        check=False,
    )
    out_lines = [ln.strip() for ln in proc.stdout.splitlines() if ln.strip()]
    if proc.returncode != 0 or len(out_lines) != len(chunk):
        raise ValueError(
            f"distance_checker failed (rc={proc.returncode}, lines={len(out_lines)}/{len(chunk)}): "
            f"{proc.stderr.strip()[:200]} | {proc.stdout.strip()[:200]}"
        )
    results: list[dict[str, Any]] = []
    for item, ln in zip(chunk, out_lines):
        toks = ln.split()
        if len(toks) < 2 or toks[0] != item["id"]:
            raise ValueError(f"Malformed checker response for {item['id']}: {ln!r}")
        kv: dict[str, str] = {}
        for tok in toks[2:]:
            if "=" in tok:
                kk, vv = tok.split("=", 1)
                kv[kk] = vv
        status = toks[1]
        if status != "PASS":
            raise ValueError(f"{item['id']}: distance_checker returned {ln!r}")
        if "is_pure" not in kv or kv["is_pure"] not in ("0", "1"):
            raise ValueError(f"{item['id']}: missing/invalid is_pure in {ln!r}")
        got_pure = kv["is_pure"] == "1"
        if got_pure != item["pure"]:
            raise ValueError(
                f"{item['id']}: purity mismatch (claimed pure={item['pure']}, "
                f"measured pure={got_pure})"
            )
        results.append({
            "id": item["id"],
            "mode": kv.get("mode", "unknown"),
            "is_pure": got_pure,
            "sec": float(kv["sec"]) if "sec" in kv else 0.0,
        })
    return results


def _parse_exact_rational(val: Any, name: str) -> Fraction:
    if isinstance(val, bool) or isinstance(val, float):
        raise ValueError(f"{name}: bool/float forbidden")
    if isinstance(val, int):
        return Fraction(val)
    if isinstance(val, str):
        if not EXACT_RATIONAL_RE.fullmatch(val):
            raise ValueError(f"{name}: expected integer or canonical 'num/den', got {val!r}")
        num_s, sep, den_s = val.partition("/")
        if not sep:
            return Fraction(int(num_s))
        num = int(num_s)
        den = int(den_s)
        if den <= 0 or math.gcd(abs(num), den) != 1 or den == 1:
            raise ValueError(f"{name}: rational string must be reduced with den >= 2, got {val!r}")
        return Fraction(num, den)
    raise ValueError(f"{name}: invalid rational type {type(val).__name__}")


def _parse_index_map(raw: Any, family: str, n: int) -> dict[int, Fraction]:
    if not isinstance(raw, dict):
        raise ValueError(f"dual.{family}: must be an object")
    out: dict[int, Fraction] = {}
    for k, v in raw.items():
        if not isinstance(k, str) or not EXACT_INT_KEY_RE.fullmatch(k):
            raise ValueError(f"dual.{family}: invalid integer key {k!r}")
        idx = int(k)
        if idx < 0 or idx > n:
            raise ValueError(f"dual.{family}[{idx}]: out of range [0, {n}]")
        if idx in out:
            raise ValueError(f"dual.{family}: duplicate index {idx}")
        frac = _parse_exact_rational(v, f"dual.{family}[{idx}]")
        if frac == 0:
            raise ValueError(f"dual.{family}[{idx}]: zero entries should be omitted")
        out[idx] = frac
    return out


@functools.lru_cache(maxsize=256)
def _krawtchouk_q2(q: int, n: int) -> tuple[tuple[int, ...], ...]:
    qm1 = q * q - 1
    q2 = q * q
    rows: list[list[int]] = [[1] * (n + 1)]
    if n >= 1:
        rows.append([(n - r) * qm1 - r for r in range(n + 1)])
    for j in range(1, n):
        prev = rows[j]
        prev2 = rows[j - 1]
        c_const = j + qm1 * (n - j)
        c_prev2 = qm1 * (n - j + 1)
        denom = j + 1
        rows.append([((c_const - r * q2) * prev[r] - c_prev2 * prev2[r]) // denom for r in range(n + 1)])
    return tuple(tuple(row) for row in rows)


@functools.lru_cache(maxsize=256)
def _shadow_tilde_q(q: int, n: int) -> tuple[tuple[int, ...], ...]:
    qm1 = q - 1
    qp1 = q + 1
    pows = [1] * (n + 1)
    for i in range(1, n + 1):
        pows[i] = pows[i - 1] * qm1
    rows: list[list[int]] = [[pows[n - r] for r in range(n + 1)]]
    if n >= 1:
        rows.append([
            (n - r) * qp1 * pows[n - r - 1] - r * pows[n - r] if r < n else -n
            for r in range(n + 1)
        ])
    for j in range(1, n):
        prev = rows[j]
        prev2 = rows[j - 1]
        c_const = n * qp1 - 2 * j
        c_prev2 = qp1 * (n - j + 1)
        denom = qm1 * (j + 1)
        rows.append([((c_const - 2 * q * r) * prev[r] - c_prev2 * prev2[r]) // denom for r in range(n + 1)])
    return tuple(tuple(row) for row in rows)


def verify_farkas_record(rec: Any) -> dict[str, Any]:
    if not isinstance(rec, dict):
        raise ValueError("Upper certificate must be a JSON object")
    if set(rec.keys()) != UPPER_KEYS:
        raise ValueError(f"Upper certificate keys mismatch: got {sorted(rec.keys())}, expected {sorted(UPPER_KEYS)}")
    uid = rec["id"]
    if not isinstance(uid, str) or not UPPER_ID_RE.fullmatch(uid):
        raise ValueError(f"Invalid upper certificate id: {uid!r}")
    q = _require_int(rec["q"], f"{uid}.q")
    n = _require_int(rec["n"], f"{uid}.n")
    k = _require_int(rec["k"], f"{uid}.k")
    d = _require_int(rec["d"], f"{uid}.d")
    pure = _require_bool(rec["pure"], f"{uid}.pure")
    if q < 2 or n < 1 or not (0 <= k <= n) or not (2 <= d <= n + 1):
        raise ValueError(f"{uid}: invalid parameters q={q}, n={n}, k={k}, d={d}")
    # Strictly enforce textbook general-quantum soundness:
    # pure=false for all k >= 1, pure=true for all k == 0.
    if k >= 1 and pure:
        raise ValueError(f"{uid}: pure=true is forbidden for k={k} >= 1")
    if k == 0 and not pure:
        raise ValueError(f"{uid}: pure=false is forbidden for k=0")

    dual = rec["dual"]
    if not isinstance(dual, dict):
        raise ValueError(f"{uid}: dual must be a JSON object")
    unknown = sorted(set(dual.keys()) - DUAL_KEYS)
    if unknown:
        raise ValueError(f"{uid}: unknown dual keys: {unknown}")

    y_a0 = _parse_exact_rational(dual["y_a0"], f"{uid}.dual.y_a0") if "y_a0" in dual else Fraction(0)
    y_sum = _parse_exact_rational(dual["y_sum"], f"{uid}.dual.y_sum") if "y_sum" in dual else Fraction(0)
    submaps = {
        key: _parse_index_map(dual[key], f"{uid}.{key}", n) if key in dual else {}
        for key in DUAL_SUBDICT_KEYS
    }
    z = d - 1
    y_pure_zero = submaps["y_pure_zero"]
    y_macw_eq = submaps["y_macwilliams_eq"]
    y_macw_ub = submaps["y_macwilliams_ub"]
    y_shad_eq = submaps["y_shadow_eq"]
    y_shad_ub = submaps["y_shadow_ub"]

    for j, val in y_pure_zero.items():
        if val != 0 and ((k >= 1 and not pure) or not (1 <= j <= z)):
            raise ValueError(f"{uid}: illegal y_pure_zero[{j}] for (k={k}, pure={pure}, z={z})")
    if k >= 1:
        for j, val in y_macw_eq.items():
            if val != 0 and j > z:
                raise ValueError(f"{uid}: illegal y_macwilliams_eq[{j}] > z={z} for k={k} >= 1")
    for j, val in y_shad_eq.items():
        if val != 0 and not (k == 0 and (n - j) % 2 == 1):
            raise ValueError(f"{uid}: illegal y_shadow_eq[{j}] requires k=0 and odd (n - j)")

    for fam, mp in (("y_macwilliams_ub", y_macw_ub), ("y_shadow_ub", y_shad_ub)):
        for j, val in mp.items():
            if val < 0:
                raise ValueError(f"{uid}: negative inequality dual {fam}[{j}]={val}")

    K = _krawtchouk_q2(q, n)
    S = _shadow_tilde_q(q, n)
    q_pow = q ** (n - k)

    cols = [y_sum for _ in range(n + 1)]
    cols[0] += y_a0
    for j, val in y_pure_zero.items():
        cols[j] += val
    for j, val in y_macw_eq.items():
        kj = K[j]
        for r in range(n + 1):
            coeff = kj[r] - (q_pow if r == j else 0)
            if coeff:
                cols[r] += val * coeff
    for j, val in y_macw_ub.items():
        kj = K[j]
        for r in range(n + 1):
            coeff = (q_pow if r == j else 0) - kj[r]
            if coeff:
                cols[r] += val * coeff
    for j, val in y_shad_eq.items():
        sj = S[j]
        for r in range(n + 1):
            coeff = sj[r] if (r & 1) else -sj[r]
            if coeff:
                cols[r] += val * coeff
    for j, val in y_shad_ub.items():
        sj = S[j]
        for r in range(n + 1):
            coeff = sj[r] if (r & 1) else -sj[r]
            if coeff:
                cols[r] += val * coeff

    for r, c_r in enumerate(cols):
        if c_r < 0:
            raise ValueError(f"{uid}: column feasibility violated at r={r}: {c_r} < 0")

    rhs = y_a0 + y_sum * q_pow
    if rhs >= 0:
        raise ValueError(f"{uid}: Farkas RHS must be strictly negative, got {rhs}")

    return {"id": uid, "q": q, "n": n, "k": k, "d_hi": d - 1}


def _parse_pure_to(val: Any, name: str) -> float | int:
    if val == "inf":
        return math.inf
    v = _require_int(val, name)
    if v < 1:
        raise ValueError(f"{name}: pure_to must be >= 1 or 'inf', got {v}")
    return v


def _normalize_max_n_by_q(qs: list[int], max_n: int | dict[int, int]) -> dict[int, int]:
    if isinstance(max_n, dict):
        out: dict[int, int] = {}
        for q in qs:
            if q not in max_n:
                raise ValueError(f"max_n_by_q missing alphabet q={q}")
            v = _require_int(max_n[q], f"max_n_by_q[{q}]")
            if v < 1:
                raise ValueError(f"max_n_by_q[{q}] must be >= 1, got {v}")
            out[q] = v
        extra = set(max_n.keys()) - set(qs)
        if extra:
            raise ValueError(f"max_n_by_q has unexpected alphabets: {sorted(extra)}")
        return out
    v = _require_int(max_n, "max_n")
    if v < 1:
        raise ValueError(f"max_n must be >= 1, got {v}")
    return {q: v for q in qs}


def _apply_lower_rule(
    rule: str,
    q: int,
    max_n: int,
    parents: list[tuple[int, int, int, int, float | int]],
    target: tuple[int, int],
) -> tuple[int, float | int]:
    is_p = _is_prime(q)
    nt, kt = target
    if rule == "gen_concat":
        if len(parents) not in (2, 3):
            raise ValueError(
                "gen_concat requires 2 parents [inner, outer_1] or 3 parents [inner, outer_1, outer_2]"
            )
        q_in, n_0, k_1, d_1, _pt_1 = parents[0]
        if q_in != q:
            raise ValueError(f"gen_concat inner alphabet q={q_in} != target q={q}")
        if n_0 < 2 or not (1 <= k_1 < n_0) or d_1 < 2:
            raise ValueError(f"gen_concat inner invalid: {(q_in, n_0, k_1, d_1)}")
        r_1 = n_0 - k_1
        r_2 = k_1
        q_o1, n_out, k_o1, d_o1, pt_o1 = parents[1]
        if q_o1 != q ** r_1:
            raise ValueError(f"gen_concat outer_1 alphabet q={q_o1} != {q}^{r_1}")
        if n_out < 2 or not (0 <= k_o1 <= n_out) or d_o1 < 2 or pt_o1 < 2 or not isinstance(pt_o1, int):
            raise ValueError(f"gen_concat outer_1 invalid: {(q_o1, n_out, k_o1, d_o1, pt_o1)}")
        if len(parents) == 2:
            k_o2, d_o2, pt_o2 = n_out, 1, math.inf
        else:
            q_o2, n_o2, k_o2, d_o2, pt_o2 = parents[2]
            if q_o2 != q ** r_2:
                raise ValueError(f"gen_concat outer_2 alphabet q={q_o2} != {q}^{r_2}")
            if n_o2 != n_out or not (0 <= k_o2 <= n_out) or d_o2 < 2:
                raise ValueError(f"gen_concat outer_2 invalid: {(q_o2, n_o2, k_o2, d_o2)}")
        if n_0 * n_out != nt or r_1 * k_o1 + r_2 * k_o2 != kt or nt > max_n:
            raise ValueError(
                f"gen_concat parameter mismatch: inner={(n_0, k_1)} outer=({n_out}, {k_o1}, {k_o2}) != {(nt, kt)}"
            )
        terms: list[float | int] = [pt_o1]
        if k_o1 >= 1:
            terms.append(d_o1)
        if len(parents) == 2 or k_o2 >= 1:
            terms.append(d_1 * d_o2)
        elif k_o1 == 0:
            terms.append(d_1 * pt_o2)
        d_new_raw = min(terms)
        assert isinstance(d_new_raw, int)
        d_new = d_new_raw
        if d_new < 2 or d_new > _quantum_singleton(nt, kt):
            raise ValueError(f"gen_concat invalid distance {d_new} for ({nt}, {kt})")
        pt_new = pt_o1 if len(parents) == 2 else (pt_o1 if pt_o1 < d_1 * pt_o2 else d_1 * pt_o2)
        return d_new, pt_new

    if rule == "concatenation":
        if len(parents) != 2:
            raise ValueError("concatenation requires exactly 2 parents [inner, outer]")
        (q_in, n_in, k_in, d_in, pt_in), (q_out, n_out, k_out, d_out, pt_out) = parents
        if q_in != q:
            raise ValueError(f"concatenation inner alphabet q={q_in} != target q={q}")
        if n_in < 2 or k_in < 1 or d_in < 2:
            raise ValueError(f"concatenation inner invalid: {(q_in, n_in, k_in, d_in)}")
        if q_out != q ** k_in:
            raise ValueError(f"concatenation outer alphabet q={q_out} != {q}^{k_in}")
        if n_out < 2 or k_out < 1 or d_out < 2:
            raise ValueError(f"concatenation outer invalid: {(q_out, n_out, k_out, d_out)}")
        if n_in * n_out != nt or k_in * k_out != kt or nt > max_n:
            raise ValueError(
                f"concatenation parameter mismatch: {(n_in, k_in)} * {(n_out, k_out)} != {(nt, kt)}"
            )
        d_new = d_in * d_out
        if d_new < 2 or d_new > _quantum_singleton(nt, kt):
            raise ValueError(f"concatenation invalid distance {d_new} for ({nt}, {kt})")
        pt_new = pt_in if pt_in < d_in * pt_out else d_in * pt_out
        return d_new, pt_new

    if rule == "symbol_split":
        if len(parents) != 1:
            raise ValueError("symbol_split requires exactly 1 parent")
        pq, pn, pk, pd, ppt = parents[0]
        if pn < 1 or nt > max_n or nt % pn != 0:
            raise ValueError(f"symbol_split length mismatch: {pn} -> {nt}")
        r = nt // pn
        if r < 2 or pq != q ** r or r * pk != kt:
            raise ValueError(
                f"symbol_split precondition failed: (q={pq}, n={pn}, k={pk}) -> (q={q}, n={nt}, k={kt})"
            )
        if pd < 2 or pd > _quantum_singleton(nt, kt):
            raise ValueError(f"symbol_split invalid distance {pd} for ({nt}, {kt})")
        return pd, ppt

    if rule == "direct_sum":
        if len(parents) != 2:
            raise ValueError("direct_sum requires exactly 2 parents")
        (q1, n1, k1, d1, pt1), (q2, n2, k2, d2, pt2) = parents
        if q1 != q or q2 != q:
            raise ValueError(f"direct_sum cross-q parent: ({q1}, {q2}) != {q}")
        if n1 + n2 != nt or k1 + k2 != kt or nt > max_n:
            raise ValueError(f"direct_sum parameter mismatch: {(n1, k1)} + {(n2, k2)} != {(nt, kt)}")
        d_new = min(d1, d2)
        if d_new < 2 or d_new > _quantum_singleton(nt, kt):
            raise ValueError(f"direct_sum invalid distance {d_new} for ({nt}, {kt})")
        return d_new, min(pt1, pt2)

    if len(parents) != 1:
        raise ValueError(f"{rule} requires exactly 1 parent")
    pq, n, k, d, pt = parents[0]
    if pq != q:
        raise ValueError(f"{rule} cross-q parent: {pq} != {q}")
    if rule == "lengthening":
        if not (k >= 1 and n + 1 <= max_n and (n + 1, k) == target):
            raise ValueError(f"lengthening precondition failed: {(n, k)} -> {target}")
        return d, 1
    if rule == "subcode":
        if k >= 2 and (n, k - 1) == target:
            return d, min(pt, d)
        if k == 1 and pt >= d and (n, 0) == target:
            return d, d
        raise ValueError(f"subcode precondition failed: (n={n}, k={k}, d={d}, pt={pt}) -> {target}")
    if rule == "puncturing":
        if not (n >= 2 and d >= 2 and k <= n - 1 and (n - 1, k) == target):
            raise ValueError(f"puncturing parameter precondition failed: {(n, k, d)} -> {target}")
        if k == 0:
            if pt < d:
                raise ValueError(f"puncturing at k=0 requires pure premise (pt={pt} < d={d})")
        else:
            if not (is_p or pt >= 2):
                raise ValueError(f"puncturing composite q={q} at k={k} requires pt >= 2 (got {pt})")
        return d - 1, max(1, pt - 1)
    if rule == "shortening":
        if not (n >= 2 and d >= 2 and k + 1 <= n - 1 and pt >= d and (n - 1, k + 1) == target):
            raise ValueError(
                f"shortening precondition failed: (n={n}, k={k}, d={d}, pt={pt}) -> {target}"
            )
        return d - 1, d - 1
    raise ValueError(f"Disallowed lower propagation rule: {rule!r}")


def _apply_upper_rule(
    rule: str,
    q: int,
    max_n: int,
    parents: list[tuple[int, int, int]],
    target: tuple[int, int],
) -> int:
    if len(parents) != 1:
        raise ValueError(f"{rule} requires exactly 1 parent")
    n, k, u = parents[0]
    if rule == "lengthening_upper":
        if not (k >= 1 and n - 1 >= max(1, k) and (n - 1, k) == target):
            raise ValueError(f"lengthening_upper precondition failed: {(n, k)} -> {target}")
        return u
    if rule == "subcode_upper":
        if not (k >= 1 and k + 1 <= n and (n, k + 1) == target):
            raise ValueError(f"subcode_upper precondition failed: {(n, k)} -> {target}")
        return u
    if rule == "puncturing_upper":
        if not (k >= 1 and n + 1 <= max_n and _is_prime(q) and (n + 1, k) == target):
            raise ValueError(f"puncturing_upper precondition failed (q={q}, prime={_is_prime(q)}): {(n, k)} -> {target}")
        return u + 1
    raise ValueError(f"Disallowed upper propagation rule: {rule!r}")


def _covers_lower(a: tuple[int, float | int], b: tuple[int, float | int]) -> bool:
    ad, apt = a
    bd, bpt = b
    if ad < bd or apt < bpt:
        return False
    if bpt >= bd and apt < ad:
        return False
    return True


def _insert_frontier(frontier: list[tuple[int, float | int]], item: tuple[int, float | int]) -> bool:
    if any(_covers_lower(x, item) for x in frontier):
        return False
    new_f = [x for x in frontier if not _covers_lower(item, x)]
    new_f.append(item)
    frontier[:] = new_f
    return True


def replay_textbook_grid(
    qs: list[int],
    max_n: int | dict[int, int],
    lower_seeds: list[dict[str, Any]],
    upper_seeds: list[dict[str, Any]],
) -> tuple[dict[tuple[int, int, int], int], dict[tuple[int, int, int], int]]:
    max_n_by_q = _normalize_max_n_by_q(qs, max_n)
    max_q_val = max(qs) if qs else 2
    lo_by_q: dict[int, dict[tuple[int, int], int]] = {}
    hi_by_q: dict[int, dict[tuple[int, int], int]] = {}
    frontiers_by_q: dict[int, dict[tuple[int, int], list[tuple[int, float | int]]]] = {}
    l_seeds_q: dict[int, list[dict[str, Any]]] = {q: [] for q in qs}
    u_seeds_q: dict[int, list[dict[str, Any]]] = {q: [] for q in qs}
    for s in lower_seeds:
        if s["q"] not in l_seeds_q:
            raise ValueError(f"Lower seed q={s['q']} not in grid qs={qs}")
        l_seeds_q[s["q"]].append(s)
    for s in upper_seeds:
        if s["q"] not in u_seeds_q:
            raise ValueError(f"Upper seed q={s['q']} not in grid qs={qs}")
        u_seeds_q[s["q"]].append(s)

    # Process alphabets in descending q order so Q = q^r (r >= 2) is converged
    # before q applies symbol_split and cross-alphabet concatenation.
    for q in sorted(qs, reverse=True):
        q_max_n = max_n_by_q[q]
        is_p = _is_prime(q)
        ds_table = [[_quantum_singleton(n, k) for k in range(n + 1)] for n in range(q_max_n + 1)]
        frontiers: dict[tuple[int, int], list[tuple[int, float | int]]] = {}
        cov_pure: dict[tuple[int, int], int] = {}
        best_d: dict[tuple[int, int], int] = {}
        for n in range(1, q_max_n + 1):
            for k in range(0, n + 1):
                frontiers[(n, k)] = [(1, math.inf if k == n else 1)]
                cov_pure[(n, k)] = 1 if k == n else 0
                best_d[(n, k)] = 1

        def add_cand(tgt: tuple[int, int], nd: int, npt: float | int) -> bool:
            if nd < 2 or nd > ds_table[tgt[0]][tgt[1]]:
                return False
            if nd <= cov_pure[tgt] and npt <= nd:
                return False
            if _insert_frontier(frontiers[tgt], (nd, npt)):
                if nd > best_d[tgt]:
                    best_d[tgt] = nd
                if npt >= nd and nd > cov_pure[tgt]:
                    cov_pure[tgt] = nd
                return True
            return False

        pending: set[tuple[int, int]] = set()
        pending_sums: set[tuple[int, int]] = set()
        for s in l_seeds_q[q]:
            n, k, d = s["n"], s["k"], s["d"]
            if n < 1 or n > q_max_n or k < 0 or k > n:
                raise ValueError(f"Lower seed out of grid: {s}")
            pt = d if (k == 0 or s["pure"]) else 1
            if add_cand((n, k), d, pt):
                pending.add((n, k))
                pending_sums.add((n, k))

        # Seed symbol_split from converged extension alphabets Q = q^r (r >= 2).
        outer_by_k: dict[int, int] = {}
        r_exp = 2
        while q ** r_exp <= max_q_val:
            big_q = q ** r_exp
            if big_q in frontiers_by_q:
                outer_by_k[r_exp] = big_q
                o_front = frontiers_by_q[big_q]
                o_max_n = min(max_n_by_q[big_q], q_max_n // r_exp)
                for n_out in range(1, o_max_n + 1):
                    nt = r_exp * n_out
                    for k_out in range(0, n_out + 1):
                        kt = r_exp * k_out
                        for d_out, pt_out in o_front[(n_out, k_out)]:
                            if d_out >= 2 and add_cand((nt, kt), d_out, pt_out):
                                pending.add((nt, kt))
                                pending_sums.add((nt, kt))
            r_exp += 1

        def is_ds_redundant(n: int, k: int, d: int, pt: float | int) -> bool:
            if k >= 1 and pt == 1 and n > k and best_d[(n - 1, k)] >= d:
                return True
            if k >= 1 and k + 1 <= n:
                for dh, pth in frontiers[(n, k + 1)]:
                    if dh >= d and pth >= pt and (pt < d or (dh == d and pth >= dh)):
                        return True
            return False

        while pending or pending_sums:
            if pending:
                snap = [(key, list(frontiers[key])) for key in pending]
                pending.clear()
                for (n, k), fl in snap:
                    for d, pt in fl:
                        if d < 2:
                            continue
                        cands: list[tuple[tuple[int, int], int, float | int]] = []
                        if k >= 1 and n + 1 <= q_max_n:
                            cands.append(((n + 1, k), d, 1))
                        if k >= 1:
                            if k >= 2:
                                cands.append(((n, k - 1), d, min(pt, d)))
                            elif pt >= d:
                                cands.append(((n, 0), d, d))
                        if n >= 2 and d >= 2 and k <= n - 1:
                            if k == 0:
                                if pt >= d:
                                    cands.append(((n - 1, 0), d - 1, max(1, pt - 1)))
                            elif is_p or pt >= 2:
                                cands.append(((n - 1, k), d - 1, max(1, pt - 1)))
                        if n >= 2 and d >= 2 and k + 1 <= n - 1 and pt >= d:
                            cands.append(((n - 1, k + 1), d - 1, d - 1))
                        for tgt, nd, npt in cands:
                            if add_cand(tgt, nd, npt):
                                pending.add(tgt)
                                pending_sums.add(tgt)
            if pending_sums:
                active_keys = sorted(pending_sums)
                pending_sums.clear()
                by_n: list[list[tuple[int, int, float | int]]] = [[] for _ in range(q_max_n + 1)]
                for n in range(1, q_max_n):
                    lst = by_n[n]
                    for k in range(0, n + 1):
                        if best_d[(n, k)] >= 2:
                            for d, pt in frontiers[(n, k)]:
                                if d >= 2 and not is_ds_redundant(n, k, d, pt):
                                    lst.append((k, d, pt))
                for key1 in active_keys:
                    n1, k1 = key1
                    ws1 = [
                        (d, pt) for d, pt in frontiers[key1]
                        if d >= 2 and not is_ds_redundant(n1, k1, d, pt)
                    ]
                    if not ws1:
                        continue
                    max_n2 = q_max_n - n1
                    for n2 in range(1, max_n2 + 1):
                        ws2 = by_n[n2]
                        if not ws2:
                            continue
                        nt = n1 + n2
                        for d1, pt1 in ws1:
                            for k2, d2, pt2 in ws2:
                                nd = d1 if d1 < d2 else d2
                                tgt = (nt, k1 + k2)
                                if nd <= cov_pure[tgt] or nd > ds_table[nt][k1 + k2]:
                                    continue
                                npt = pt1 if pt1 < pt2 else pt2
                                if add_cand(tgt, nd, npt):
                                    pending.add(tgt)
                                    pending_sums.add(tgt)

                # Cross-alphabet concatenation: inner (n_in, k_in) over q + outer (N, K) over q^k_in.
                for key1 in active_keys:
                    n_in, k_in = key1
                    if n_in < 2 or k_in not in outer_by_k:
                        continue
                    big_q = outer_by_k[k_in]
                    o_max_n = min(max_n_by_q[big_q], q_max_n // n_in)
                    if o_max_n < 2:
                        continue
                    o_front = frontiers_by_q[big_q]
                    ws1 = [(d, pt) for d, pt in frontiers[key1] if d >= 2]
                    if not ws1:
                        continue
                    for n_out in range(2, o_max_n + 1):
                        nt = n_in * n_out
                        for k_out in range(1, n_out + 1):
                            kt = k_in * k_out
                            for d_out, pt_out in o_front[(n_out, k_out)]:
                                if d_out < 2:
                                    continue
                                for d_in, pt_in in ws1:
                                    nd = d_in * d_out
                                    if nd <= cov_pure[(nt, kt)] or nd > ds_table[nt][kt]:
                                        continue
                                    npt = pt_in if pt_in < d_in * pt_out else d_in * pt_out
                                    if add_cand((nt, kt), nd, npt):
                                        pending.add((nt, kt))
                                        pending_sums.add((nt, kt))

                # Same-alphabet k_in = 1 concatenation: [[n_in, 1, d_in]]_q + [[N, K, D]]_q.
                inners_k1 = [
                    (n_in, d_in, pt_in)
                    for n_in in range(2, q_max_n // 2 + 1)
                    for d_in, pt_in in frontiers[(n_in, 1)]
                    if d_in >= 2
                ]
                for key1 in active_keys:
                    n1, k1 = key1
                    if n1 < 2 or k1 < 1:
                        continue
                    ws_out = [(d, pt) for d, pt in frontiers[key1] if d >= 2]
                    if ws_out:
                        for n_in, d_in, pt_in in inners_k1:
                            nt = n_in * n1
                            if nt > q_max_n:
                                break
                            for d_out, pt_out in ws_out:
                                nd = d_in * d_out
                                if nd <= cov_pure[(nt, k1)] or nd > ds_table[nt][k1]:
                                    continue
                                npt = pt_in if pt_in < d_in * pt_out else d_in * pt_out
                                if add_cand((nt, k1), nd, npt):
                                    pending.add((nt, k1))
                                    pending_sums.add((nt, k1))
                    if k1 == 1 and n1 <= q_max_n // 2:
                        ws1 = [(d, pt) for d, pt in frontiers[key1] if d >= 2]
                        if ws1:
                            for n_out in range(2, q_max_n // n1 + 1):
                                nt = n1 * n_out
                                for k_out in range(1, n_out + 1):
                                    for d_out, pt_out in frontiers[(n_out, k_out)]:
                                        if d_out < 2:
                                            continue
                                        for d_in, pt_in in ws1:
                                            nd = d_in * d_out
                                            if nd <= cov_pure[(nt, k_out)] or nd > ds_table[nt][k_out]:
                                                continue
                                            npt = pt_in if pt_in < d_in * pt_out else d_in * pt_out
                                            if add_cand((nt, k_out), nd, npt):
                                                pending.add((nt, k_out))
                                                pending_sums.add((nt, k_out))

                # 2-level generalized concatenation: inner Q_1 = [[n_0, k_1, d_1]]_q (r_1 = n_0 - k_1,
                # r_2 = k_1) with outer_1 over q^{r_1} and optional outer_2 over q^{r_2} (2-parent
                # trivial Register B requires only q^{r_1} in qs; 3-parent also requires q^{r_2} in qs).
                outer_by_r = {1: q, **outer_by_k}
                gc_inners: list[tuple[int, int, int, int, int | None]] = []
                for n_0 in range(2, q_max_n // 2 + 1):
                    for r_1, q_1 in outer_by_r.items():
                        k_1 = n_0 - r_1
                        if k_1 < 1:
                            continue
                        d_1 = best_d[(n_0, k_1)]
                        if d_1 >= 2:
                            gc_inners.append((n_0, k_1, r_1, q_1, outer_by_r.get(k_1)))

                if gc_inners:
                    active_set = set(active_keys)
                    for n_0, k_1, r_1, q_1, q_2 in gc_inners:
                        d_1 = best_d[(n_0, k_1)]
                        inner_changed = (n_0, k_1) in active_set
                        f1 = frontiers if q_1 == q else frontiers_by_q[q_1]
                        o1_max_n = min(max_n_by_q[q_1], q_max_n // n_0)
                        if inner_changed:
                            n_outs: list[int] | range = range(2, o1_max_n + 1)
                        else:
                            cand_ns: set[int] = set()
                            if q_1 == q or q_2 == q:
                                for an, _ak in active_keys:
                                    if 2 <= an <= o1_max_n:
                                        cand_ns.add(an)
                            n_outs = sorted(cand_ns)
                        f2 = None if q_2 is None else (frontiers if q_2 == q else frontiers_by_q[q_2])
                        o2_max_n = 0 if q_2 is None else min(max_n_by_q[q_2], q_max_n // n_0)
                        for n_out in n_outs:
                            nt = n_0 * n_out
                            o1_list: list[tuple[int, int, int]] = []
                            for k_o1 in range(0, n_out + 1):
                                if q_1 == q and best_d[(n_out, k_o1)] < 2:
                                    continue
                                for d_o1, pt_o1 in f1[(n_out, k_o1)]:
                                    if d_o1 >= 2 and isinstance(pt_o1, int) and pt_o1 >= 2:
                                        o1_list.append((k_o1, d_o1, pt_o1))
                            if not o1_list:
                                continue
                            # 2-parent mode: trivial Register B (O_2 = [[n_out, n_out, 1]])
                            for k_o1, d_o1, pt_o1 in o1_list:
                                kt = r_1 * k_o1 + k_1 * n_out
                                nd = min(pt_o1, d_1) if k_o1 == 0 else min(d_o1, pt_o1, d_1)
                                if nd <= cov_pure[(nt, kt)] or nd > ds_table[nt][kt]:
                                    continue
                                if add_cand((nt, kt), nd, pt_o1):
                                    pending.add((nt, kt))
                                    pending_sums.add((nt, kt))
                            # 3-parent mode: non-trivial Register B (O_2 with d_o2 >= 2)
                            if f2 is None or n_out > o2_max_n:
                                continue
                            o2_list: list[tuple[int, int, float | int]] = []
                            for k_o2 in range(0, n_out + 1):
                                if q_2 == q and best_d[(n_out, k_o2)] < 2:
                                    continue
                                for d_o2, pt_o2 in f2[(n_out, k_o2)]:
                                    if d_o2 >= 2:
                                        o2_list.append((k_o2, d_o2, pt_o2))
                            if not o2_list:
                                continue
                            for k_o1, d_o1, pt_o1 in o1_list:
                                base_k = r_1 * k_o1
                                base_d1 = pt_o1 if k_o1 == 0 else (d_o1 if d_o1 < pt_o1 else pt_o1)
                                for k_o2, d_o2, pt_o2 in o2_list:
                                    kt = base_k + k_1 * k_o2
                                    if k_o2 >= 1:
                                        d2_t = d_1 * d_o2
                                        nd = base_d1 if base_d1 < d2_t else d2_t
                                    elif k_o1 == 0:
                                        d2_t = d_1 * pt_o2
                                        nd = base_d1 if base_d1 < d2_t else d2_t
                                    else:
                                        nd = base_d1
                                    if nd <= cov_pure[(nt, kt)] or nd > ds_table[nt][kt]:
                                        continue
                                    npt = pt_o1 if pt_o1 < d_1 * pt_o2 else d_1 * pt_o2
                                    if add_cand((nt, kt), nd, npt):
                                        pending.add((nt, kt))
                                        pending_sums.add((nt, kt))

        frontiers_by_q[q] = frontiers
        lo_by_q[q] = best_d

        uppers = {(n, k): ds_table[n][k] for n in range(1, q_max_n + 1) for k in range(0, n + 1)}
        for s in u_seeds_q[q]:
            n, k, u = s["n"], s["k"], s["d_hi"]
            if n < 1 or n > q_max_n or k < 0 or k > n:
                raise ValueError(f"Upper certificate out of grid bounds: q={q}, n={n}, k={k}")
            if u < uppers[(n, k)]:
                uppers[(n, k)] = u
        u_pend = set(uppers.keys())
        while u_pend:
            snap_u = [(key, uppers[key]) for key in u_pend]
            u_pend.clear()
            for (n, k), u in snap_u:
                ucands: list[tuple[tuple[int, int], int]] = []
                if k >= 1 and n - 1 >= max(1, k):
                    ucands.append(((n - 1, k), u))
                if k >= 1 and k + 1 <= n:
                    ucands.append(((n, k + 1), u))
                if k >= 1 and n + 1 <= q_max_n and is_p:
                    ucands.append(((n + 1, k), u + 1))
                for tgt, nu in ucands:
                    if nu < uppers[tgt]:
                        uppers[tgt] = nu
                        u_pend.add(tgt)
        hi_by_q[q] = uppers

    lo_all: dict[tuple[int, int, int], int] = {}
    hi_all: dict[tuple[int, int, int], int] = {}
    for q in qs:
        for (n, k), v in lo_by_q[q].items():
            lo_all[(q, n, k)] = v
        for (n, k), v in hi_by_q[q].items():
            hi_all[(q, n, k)] = v
    return lo_all, hi_all


def verify_dag(
    dag_path: Path,
    qs: list[int],
    max_n: int | dict[int, int],
    lower_seeds_by_id: dict[str, dict[str, Any]],
    upper_seeds_by_id: dict[str, dict[str, Any]],
    expected_bounds: dict[tuple[int, int, int], tuple[int, int]],
) -> int:
    max_n_by_q = _normalize_max_n_by_q(qs, max_n)
    qs_set = set(qs)
    # Available facts indexed by ref id ("w-xxxx", "u-xxxx", or "e-xxxxx").
    lower_facts: dict[str, tuple[int, int, int, int, float | int]] = {}
    upper_facts: dict[str, tuple[int, int, int, int]] = {}

    # Also track strongest derived bound per cell.
    cell_lo: dict[tuple[int, int, int], int] = {}
    cell_hi: dict[tuple[int, int, int], int] = {}
    for q in qs:
        for n in range(1, max_n_by_q[q] + 1):
            for k in range(0, n + 1):
                cell_lo[(q, n, k)] = 1
                cell_hi[(q, n, k)] = _quantum_singleton(n, k)

    for wid, s in lower_seeds_by_id.items():
        sq, sn, sk = s["q"], s["n"], s["k"]
        if sq not in qs_set or sn < 1 or sn > max_n_by_q[sq] or sk < 0 or sk > sn:
            raise ValueError(f"Lower witness {wid} out of grid bounds: ({sq}, {sn}, {sk})")
        pt = s["d"] if (sk == 0 or s["pure"]) else 1
        lower_facts[wid] = (sq, sn, sk, s["d"], pt)
        key = (sq, sn, sk)
        if s["d"] > cell_lo[key]:
            cell_lo[key] = s["d"]

    for uid, s in upper_seeds_by_id.items():
        sq, sn, sk = s["q"], s["n"], s["k"]
        if sq not in qs_set or sn < 1 or sn > max_n_by_q[sq] or sk < 0 or sk > sn:
            raise ValueError(f"Upper certificate {uid} out of grid bounds: ({sq}, {sn}, {sk})")
        upper_facts[uid] = (sq, sn, sk, s["d_hi"])
        key = (sq, sn, sk)
        if s["d_hi"] < cell_hi[key]:
            cell_hi[key] = s["d_hi"]

    seen_eids: set[str] = set()
    edge_count = 0
    for line_no, raw in enumerate(dag_path.read_text(encoding="utf-8").splitlines(), start=1):
        if not raw.strip():
            continue
        edge = _load_strict_json(raw)
        if not isinstance(edge, dict) or set(edge.keys()) != DAG_KEYS:
            raise ValueError(f"DAG line {line_no}: invalid keys")
        eid = edge["id"]
        if not isinstance(eid, str) or not EDGE_ID_RE.fullmatch(eid):
            raise ValueError(f"DAG line {line_no}: invalid edge id {eid!r}")
        if eid in seen_eids:
            raise ValueError(f"DAG line {line_no}: duplicate edge id {eid}")
        seen_eids.add(eid)

        direction = edge["dir"]
        q = _require_int(edge["q"], f"{eid}.q")
        n = _require_int(edge["n"], f"{eid}.n")
        k = _require_int(edge["k"], f"{eid}.k")
        cell = edge["cell"]
        rule = edge["rule"]
        value = _require_int(edge["value"], f"{eid}.value")
        parents = edge["parents"]

        if q not in qs_set or n < 1 or n > max_n_by_q[q] or not (0 <= k <= n):
            raise ValueError(f"{eid}: invalid cell ({q}, {n}, {k})")
        if cell != f"q{q}-n{n}-k{k}":
            raise ValueError(f"{eid}: cell {cell!r} != q{q}-n{n}-k{k}")
        if not isinstance(parents, list) or not parents or not all(isinstance(x, str) for x in parents):
            raise ValueError(f"{eid}: parents must be a non-empty list of reference strings")

        if direction == "lower":
            if rule not in LOWER_RULES:
                raise ValueError(f"{eid}: disallowed lower rule {rule!r}")
            claimed_pt = _parse_pure_to(edge["pure_to"], f"{eid}.pure_to")
            p_tuples: list[tuple[int, int, int, int, float | int]] = []
            for pref in parents:
                if pref not in lower_facts:
                    raise ValueError(f"{eid}: unknown/future lower parent {pref!r} (cycle or missing)")
                p_tuples.append(lower_facts[pref])
            got_d, got_pt = _apply_lower_rule(rule, q, max_n_by_q[q], p_tuples, (n, k))
            if got_d != value or got_pt != claimed_pt:
                raise ValueError(
                    f"{eid}: rule {rule} yields (d={got_d}, pt={got_pt}), "
                    f"claimed (d={value}, pt={claimed_pt})"
                )
            lower_facts[eid] = (q, n, k, got_d, got_pt)
            if got_d > cell_lo[(q, n, k)]:
                cell_lo[(q, n, k)] = got_d
        elif direction == "upper":
            if rule not in UPPER_RULES:
                raise ValueError(f"{eid}: disallowed upper rule {rule!r}")
            if edge["pure_to"] is not None:
                raise ValueError(f"{eid}: upper edge pure_to must be null")
            u_tuples: list[tuple[int, int, int]] = []
            for pref in parents:
                if pref not in upper_facts:
                    raise ValueError(f"{eid}: unknown/future upper parent {pref!r} (cycle or missing)")
                pq, pn, pk, pu = upper_facts[pref]
                if pq != q:
                    raise ValueError(f"{eid}: cross-q parent {pref} (q={pq} != {q})")
                u_tuples.append((pn, pk, pu))
            got_u = _apply_upper_rule(rule, q, max_n_by_q[q], u_tuples, (n, k))
            if got_u != value:
                raise ValueError(f"{eid}: rule {rule} yields u={got_u}, claimed u={value}")
            upper_facts[eid] = (q, n, k, got_u)
            if got_u < cell_hi[(q, n, k)]:
                cell_hi[(q, n, k)] = got_u
        else:
            raise ValueError(f"{eid}: invalid dir {direction!r}")
        edge_count += 1

    for key, (exp_lo, exp_hi) in expected_bounds.items():
        if cell_lo[key] != exp_lo:
            raise ValueError(f"DAG lower mismatch at {key}: DAG={cell_lo[key]}, table={exp_lo}")
        if cell_hi[key] != exp_hi:
            raise ValueError(f"DAG upper mismatch at {key}: DAG={cell_hi[key]}, table={exp_hi}")
    return edge_count


SHARD_SPEC_RE = re.compile(r"^([1-9][0-9]*)/([1-9][0-9]*)$")
_MAX_WORK_ESTIMATE = 10**18


def parse_shard_spec(spec: str) -> tuple[int, int]:
    m = SHARD_SPEC_RE.fullmatch(spec)
    if not m:
        raise ValueError(f"Invalid --shard value {spec!r}; expected i/N with 1 <= i <= N")
    idx = int(m.group(1))
    total = int(m.group(2))
    if idx < 1 or idx > total:
        raise ValueError(f"Invalid --shard value {spec!r}; shard index must satisfy 1 <= i <= N")
    return idx, total


def _public_work_sort_key(rec: dict[str, Any]) -> tuple[int, int, int, int, str]:
    n = _require_int(rec["n"], "n")
    d = _require_int(rec["d"], "d")
    m = _require_int(rec["m"], "m")
    q = _require_int(rec["q"], "q")
    wid = str(rec["id"])
    sub = min(max(d - 1, 0), max(n, 0))
    est = math.comb(n, sub) * m
    if est > _MAX_WORK_ESTIMATE:
        est = _MAX_WORK_ESTIMATE
    return (-est, -n, -d, -q, wid)


def assign_shard_indices(records: list[dict[str, Any]], num_shards: int) -> list[list[int]]:
    if not isinstance(num_shards, int) or isinstance(num_shards, bool) or num_shards < 1:
        raise ValueError(f"num_shards must be a positive integer, got {num_shards!r}")
    ordered = sorted(range(len(records)), key=lambda idx: _public_work_sort_key(records[idx]))
    buckets: list[list[int]] = [[] for _ in range(num_shards)]
    for pos, rec_idx in enumerate(ordered):
        block, rem = divmod(pos, num_shards)
        target = rem if (block % 2 == 0) else (num_shards - 1 - rem)
        buckets[target].append(rec_idx)
    return [sorted(b) for b in buckets]


def select_shard_records(records: list[dict[str, Any]], shard_index: int, num_shards: int) -> list[int]:
    if shard_index < 1 or shard_index > num_shards:
        raise ValueError(f"Invalid shard {shard_index}/{num_shards}")
    return assign_shard_indices(records, num_shards)[shard_index - 1]


def _load_algebraic_verifier() -> Any:
    """Load sibling algebraic_verifier.py without writing bytecode into the bundle."""
    mod_name = "_certbounds_extended_algebraic_verifier"
    existing = sys.modules.get(mod_name)
    if existing is not None:
        return existing
    av_path = Path(__file__).resolve().parent / "algebraic_verifier.py"
    if not av_path.is_file():
        raise ValueError(f"Sibling algebraic_verifier.py missing at {av_path}")
    prev_dwb = sys.dont_write_bytecode
    sys.dont_write_bytecode = True
    try:
        spec = importlib.util.spec_from_file_location(mod_name, av_path)
        if spec is None or spec.loader is None:
            raise ValueError(f"Unable to load algebraic_verifier from {av_path}")
        mod = importlib.util.module_from_spec(spec)
        sys.modules[mod_name] = mod
        spec.loader.exec_module(mod)
        return mod
    finally:
        sys.dont_write_bytecode = prev_dwb


def _resolve_upper_path(bundle_dir: Path) -> Path:
    plain = bundle_dir / "data" / "upper_certificates.jsonl"
    gz = bundle_dir / "data" / "upper_certificates.jsonl.gz"
    has_plain = plain.exists() or plain.is_symlink()
    has_gz = gz.exists() or gz.is_symlink()
    if has_plain and has_gz:
        raise ValueError(
            "Ambiguous upper certificates: both data/upper_certificates.jsonl "
            "and data/upper_certificates.jsonl.gz exist"
        )
    if has_gz:
        return gz
    if has_plain:
        return plain
    raise ValueError("Missing data/upper_certificates.jsonl (or .jsonl.gz)")


def _read_text_or_gzip(path: Path) -> str:
    if path.suffix == ".gz":
        with gzip.open(path, "rt", encoding="utf-8") as f:
            return f.read()
    return path.read_text(encoding="utf-8")


def _verify_farkas_chunk(items: list[tuple[int, str]]) -> list[tuple[int, dict[str, Any]]]:
    out: list[tuple[int, dict[str, Any]]] = []
    for line_no, raw in items:
        try:
            parsed_u = verify_farkas_record(_load_strict_json(raw))
        except Exception as exc:
            raise ValueError(f"Upper certificate line {line_no}: {exc}") from exc
        out.append((line_no, parsed_u))
    return out


def _run_cpp_lower_checks(
    lower_records: list[dict[str, Any]],
    checker_bin: str,
    jobs: int,
    timeout_sec: float,
) -> list[dict[str, Any]]:
    if not lower_records:
        return []
    n_workers = max(1, min(jobs, len(lower_records)))
    chunks: list[list[dict[str, Any]]] = [[] for _ in range(n_workers)]
    # Round-robin across workers so heavy and light witnesses spread evenly.
    for idx, rec in enumerate(lower_records):
        chunks[idx % n_workers].append(rec)
    work_args = [(checker_bin, ch, timeout_sec) for ch in chunks if ch]
    if len(work_args) == 1:
        return _check_chunk_with_cpp(work_args[0])
    cpp_results: list[dict[str, Any]] = []
    with ProcessPoolExecutor(max_workers=len(work_args)) as ex:
        for res in ex.map(_check_chunk_with_cpp, work_args):
            cpp_results.extend(res)
    return cpp_results


def _verify_seed(
    bundle_dir: Path,
    checker_bin: str | None,
    jobs: int,
    timeout_sec: float,
    *,
    skip_lower: bool = False,
    only_lower: bool = False,
    shard: tuple[int, int] | None = None,
) -> dict[str, Any]:
    if skip_lower and only_lower:
        raise ValueError("--skip-lower and --only-lower are mutually exclusive")
    if shard is not None and not only_lower:
        raise ValueError("--shard requires --only-lower")
    if not skip_lower and not checker_bin:
        raise ValueError("--checker is required unless --skip-lower is set")

    t_start = time.monotonic()

    t0 = time.monotonic()
    hashed_files = verify_manifest(bundle_dir)
    t_manifest = time.monotonic() - t0
    print(f"[1/4] Manifest SHA-256 verified: {hashed_files} files ({t_manifest:.2f}s)", flush=True)

    # 2. Lower-bound witnesses.
    t0 = time.monotonic()
    lower_path = bundle_dir / "data" / "lower_witnesses.jsonl"
    raw_lower_meta: list[dict[str, Any]] = []
    raw_lower_objs: list[dict[str, Any]] = []
    seen_wids: set[str] = set()
    for line_no, raw in enumerate(lower_path.read_text(encoding="utf-8").splitlines(), start=1):
        if not raw.strip():
            continue
        obj = _load_strict_json(raw)
        meta = validate_lower_record(obj, check_algebra=False)
        if meta["id"] in seen_wids:
            raise ValueError(f"Duplicate lower witness id at line {line_no}: {meta['id']}")
        seen_wids.add(meta["id"])
        raw_lower_meta.append(meta)
        if not skip_lower:
            raw_lower_objs.append(obj)

    total_lower_count = len(raw_lower_meta)
    lower_records: list[dict[str, Any]] = raw_lower_meta
    cpp_results: list[dict[str, Any]] = []
    max_w_sec = 0.0

    if only_lower:
        if shard is not None:
            s_idx, s_tot = shard
            selected = select_shard_records(raw_lower_meta, s_idx, s_tot)
            shard_label = f"shard {s_idx}/{s_tot}"
        else:
            selected = list(range(total_lower_count))
            shard_label = "all"
        checked_records = [validate_lower_record(raw_lower_objs[idx], check_algebra=True) for idx in selected]
        assert checker_bin is not None
        cpp_results = _run_cpp_lower_checks(checked_records, checker_bin, jobs, timeout_sec)
        t_lower = time.monotonic() - t0
        max_w_sec = max((r["sec"] for r in cpp_results), default=0.0)
        t_total = time.monotonic() - t_start
        print(
            f"[2/4] Lower witnesses verified ({shard_label}, isotropy + rank + exact distance/purity): "
            f"{len(checked_records)}/{total_lower_count} witnesses, max_checker={max_w_sec:.2f}s ({t_lower:.2f}s)",
            flush=True,
        )
        print(f"PARTIAL seed distance verification ({shard_label}) in {t_total:.2f}s", flush=True)
        return {
            "ok": True,
            "mode": "only_lower",
            "shard": f"{shard[0]}/{shard[1]}" if shard is not None else None,
            "hashed_files": hashed_files,
            "lower_witnesses_total": total_lower_count,
            "lower_witnesses_checked": len(checked_records),
            "checked_ids": [r["id"] for r in checked_records],
            "wall_sec": round(t_total, 4),
            "max_checker_sec": round(max_w_sec, 4),
        }

    if skip_lower:
        t_lower = time.monotonic() - t0
        print(
            f"[2/4] Lower witnesses schema/IDs/count validated (algebra + C++ skipped via --skip-lower): "
            f"{total_lower_count} witnesses ({t_lower:.2f}s)",
            flush=True,
        )
    else:
        checked_records = [validate_lower_record(obj, check_algebra=True) for obj in raw_lower_objs]
        assert checker_bin is not None
        cpp_results = _run_cpp_lower_checks(checked_records, checker_bin, jobs, timeout_sec)
        lower_records = checked_records
        t_lower = time.monotonic() - t0
        max_w_sec = max((r["sec"] for r in cpp_results), default=0.0)
        print(
            f"[2/4] Lower witnesses verified (isotropy + rank + exact distance/purity): "
            f"{len(lower_records)} witnesses, max_checker={max_w_sec:.2f}s ({t_lower:.2f}s)",
            flush=True,
        )

    # 2b. Optional algebraic stabilizer witnesses (always verified in full; pure stdlib).
    alg_path = bundle_dir / "data" / "algebraic_witnesses.jsonl"
    has_alg_file = alg_path.exists() or alg_path.is_symlink()
    algebraic_records: list[dict[str, Any]] = []
    if has_alg_file:
        t_alg0 = time.monotonic()
        av = _load_algebraic_verifier()
        algebraic_records = av.verify_algebraic_jsonl(alg_path)
        for arec in algebraic_records:
            if arec["id"] in seen_wids:
                raise ValueError(f"Algebraic witness id collides with lower witness id: {arec['id']}")
        t_alg = time.monotonic() - t_alg0
        print(
            f"[2b/4] Algebraic lower witnesses verified (exact stdlib): "
            f"{len(algebraic_records)} witnesses ({t_alg:.2f}s)",
            flush=True,
        )

    all_lower_records: list[dict[str, Any]] = [*lower_records, *algebraic_records]

    # 3. Upper-bound Farkas certificates (.jsonl or .jsonl.gz).
    t0 = time.monotonic()
    upper_path = _resolve_upper_path(bundle_dir)
    upper_lines = [
        (line_no, raw)
        for line_no, raw in enumerate(_read_text_or_gzip(upper_path).splitlines(), start=1)
        if raw.strip()
    ]
    upper_records: list[dict[str, Any]] = []
    seen_uids: set[str] = set()
    if jobs > 1 and len(upper_lines) >= 200:
        n_workers = max(1, min(jobs, len(upper_lines)))
        chunks: list[list[tuple[int, str]]] = [[] for _ in range(n_workers)]
        for idx, item in enumerate(upper_lines):
            chunks[idx % n_workers].append(item)
        work_chunks = [ch for ch in chunks if ch]
        verified_pairs: list[tuple[int, dict[str, Any]]] = []
        with ProcessPoolExecutor(max_workers=len(work_chunks)) as ex:
            for chunk_res in ex.map(_verify_farkas_chunk, work_chunks):
                verified_pairs.extend(chunk_res)
        verified_pairs.sort(key=lambda pair: pair[0])
    else:
        verified_pairs = _verify_farkas_chunk(upper_lines)
    for line_no, parsed_u in verified_pairs:
        if parsed_u["id"] in seen_uids:
            raise ValueError(f"Duplicate upper certificate id at line {line_no}: {parsed_u['id']}")
        seen_uids.add(parsed_u["id"])
        upper_records.append(parsed_u)
    t_upper = time.monotonic() - t0
    print(
        f"[3/4] Upper Farkas certificates verified (exact Q): "
        f"{len(upper_records)} certs ({t_upper:.2f}s)",
        flush=True,
    )

    # 4. Propagation DAG + independent fixpoint replay + bounds_table.json comparison.
    t0 = time.monotonic()
    table = "seed_bounds_table.json" if (bundle_dir / "horizon").is_dir() else "bounds_table.json"
    bounds_obj = _load_strict_json((bundle_dir / "data" / table).read_text(encoding="utf-8"))
    if not isinstance(bounds_obj, dict) or set(bounds_obj.keys()) != {"summary", "cells"}:
        raise ValueError("bounds_table.json must have exact keys {'summary', 'cells'}")
    summary = bounds_obj["summary"]
    cells_raw = bounds_obj["cells"]
    expected_summary_keys = set(SUMMARY_KEYS)
    if has_alg_file:
        expected_summary_keys.add("algebraic_witnesses")
        allowed_summary_keys = expected_summary_keys
    else:
        allowed_summary_keys = set(SUMMARY_KEYS) | set(OPTIONAL_SUMMARY_KEYS)
    if (
        not isinstance(summary, dict)
        or not expected_summary_keys.issubset(summary.keys())
        or not set(summary.keys()).issubset(allowed_summary_keys)
    ):
        raise ValueError(f"bounds_table.json summary keys mismatch: {sorted(summary.keys()) if isinstance(summary, dict) else type(summary)}")
    qs = [_require_int(x, "summary.qs[]") for x in summary["qs"]]
    max_n = _require_int(summary["max_n"], "summary.max_n")
    if len(qs) != len(set(qs)) or any(q < 2 for q in qs) or max_n < 1:
        raise ValueError("Invalid qs or max_n in bounds_table.json summary")
    raw_max_n_by_q = summary["max_n_by_q"]
    if not isinstance(raw_max_n_by_q, dict) or set(raw_max_n_by_q.keys()) != {str(q) for q in qs}:
        raise ValueError("bounds_table.json summary.max_n_by_q keys must match summary.qs")
    max_n_by_q = {q: _require_int(raw_max_n_by_q[str(q)], f"summary.max_n_by_q[{q}]") for q in qs}
    if any(v < 1 for v in max_n_by_q.values()) or max(max_n_by_q.values()) != max_n:
        raise ValueError(f"bounds_table.json summary.max_n={max_n} != max(max_n_by_q)={max(max_n_by_q.values())}")

    expected_bounds: dict[tuple[int, int, int], tuple[int, int]] = {}
    if not isinstance(cells_raw, dict):
        raise ValueError("bounds_table.json 'cells' must be an object")
    for cid, pair in cells_raw.items():
        m_cid = CELL_ID_RE.fullmatch(cid)
        if not m_cid:
            raise ValueError(f"Invalid cell id in bounds_table.json: {cid!r}")
        q, n, k = int(m_cid.group(1)), int(m_cid.group(2)), int(m_cid.group(3))
        canonical_cid = f"q{q}-n{n}-k{k}"
        if cid != canonical_cid:
            raise ValueError(f"Non-canonical cell id in bounds_table.json: {cid!r} (expected {canonical_cid!r})")
        if (q, n, k) in expected_bounds:
            raise ValueError(f"Duplicate cell coordinate in bounds_table.json: {(q, n, k)}")
        if not isinstance(pair, list) or len(pair) != 2:
            raise ValueError(f"bounds_table.json[{cid}] must be [d_lo, d_hi]")
        lo_v = _require_int(pair[0], f"{cid}[0]")
        hi_v = _require_int(pair[1], f"{cid}[1]")
        expected_bounds[(q, n, k)] = (lo_v, hi_v)

    expected_keys = {
        (q, n, k)
        for q in qs
        for n in range(1, max_n_by_q[q] + 1)
        for k in range(0, n + 1)
    }
    if set(expected_bounds.keys()) != expected_keys:
        raise ValueError(
            f"bounds_table.json cell set mismatch: got {len(expected_bounds)}, expected {len(expected_keys)}"
        )

    lower_seeds_by_id = {r["id"]: r for r in all_lower_records}
    upper_seeds_by_id = {r["id"]: r for r in upper_records}
    dag_edges = verify_dag(
        bundle_dir / "data" / "propagation_dag.jsonl",
        qs,
        max_n_by_q,
        lower_seeds_by_id,
        upper_seeds_by_id,
        expected_bounds,
    )

    replayed_lo, replayed_hi = replay_textbook_grid(qs, max_n_by_q, all_lower_records, upper_records)
    conflicts = 0
    exact_cells = 0
    open_cells = 0
    for key in sorted(expected_keys):
        r_lo = replayed_lo[key]
        r_hi = replayed_hi[key]
        if r_lo > r_hi:
            conflicts += 1
            raise ValueError(f"Conflict at {key}: d_lo={r_lo} > d_hi={r_hi}")
        exp_lo, exp_hi = expected_bounds[key]
        if r_lo != exp_lo or r_hi != exp_hi:
            raise ValueError(
                f"Replay mismatch at {key}: replayed=({r_lo}, {r_hi}) != table=({exp_lo}, {exp_hi})"
            )
        if r_lo == r_hi:
            exact_cells += 1
        else:
            open_cells += 1

    expected_summary = {
        "total_cells": len(expected_keys),
        "exact_cells": exact_cells,
        "open_cells": open_cells,
        "conflicts": conflicts,
        "lower_witnesses": len(lower_records),
        "upper_certificates": len(upper_records),
        "propagation_edges": dag_edges,
    }
    if has_alg_file or "algebraic_witnesses" in summary:
        expected_summary["algebraic_witnesses"] = len(algebraic_records)
    for k, v in expected_summary.items():
        if _require_int(summary[k], f"summary.{k}") != v:
            raise ValueError(f"bounds_table.json summary.{k} mismatch: got {summary[k]}, expected {v}")

    t_prop = time.monotonic() - t0
    t_total = time.monotonic() - t_start
    print(
        f"[4/4] DAG ({dag_edges} edges) + fixpoint replay verified: "
        f"{len(expected_keys)} cells, {exact_cells} exact, {open_cells} open, "
        f"{conflicts} conflicts ({t_prop:.2f}s)",
        flush=True,
    )
    status = "PARTIAL seed replay" if skip_lower else "Seed replay complete"
    print(f"{status} in {t_total:.2f}s", flush=True)
    return {
        "ok": True,
        "mode": "skip_lower" if skip_lower else "full",
        "hashed_files": hashed_files,
        "lower_witnesses": len(lower_records),
        "algebraic_witnesses": len(algebraic_records),
        "upper_certificates": len(upper_records),
        "propagation_edges": dag_edges,
        "total_cells": len(expected_keys),
        "exact_cells": exact_cells,
        "open_cells": open_cells,
        "conflicts": conflicts,
        "wall_sec": round(t_total, 4),
        "max_checker_sec": round(max_w_sec, 4),
    }


def require_metal_lease() -> None:
    from horizon.checks.verify_w17_sym_bz import _reslock_blocks_gpu
    if _reslock_blocks_gpu():
        raise ValueError("--metal requires an active GPU lease (RESLOCK_HELD with gpu:1). "
                         "Omit --metal for full CPU verification.")


def _confirm_generation(bundle_dir: Path, digest: str) -> None:
    verify_manifest(bundle_dir)
    if _sha256_file(bundle_dir / "manifest.json") != digest:
        raise ValueError("Archive manifest changed during verification")


def verify_bundle(
    bundle_dir: Path,
    checker_bin: str | None,
    jobs: int,
    timeout_sec: float,
    *,
    skip_lower: bool = False,
    only_lower: bool = False,
    shard: tuple[int, int] | None = None,
    native_shard: int | None = None,
    metal: bool = False,
) -> dict[str, Any]:
    """Full proof by default. Partial modes are disjoint obligations in CI."""
    t0 = time.monotonic()
    root = Path(__file__).resolve().parent
    canonical = bundle_dir.resolve() == root
    horizon = canonical or (bundle_dir / "horizon").exists() or (bundle_dir / "data/seed_bounds_table.json").exists()
    if horizon and (not canonical or not (root / "horizon").is_dir()
                    or not (root / "data/seed_bounds_table.json").is_file()):
        raise ValueError("Run the complete horizon verifier from the bundle being checked")
    if metal and (not horizon or skip_lower or only_lower or native_shard is not None):
        raise ValueError("Metal acceleration is for complete local replay only")
    if type(jobs) is not int or jobs < 1:
        raise ValueError("--jobs must be a positive integer")
    if metal:
        require_metal_lease()
    manifest = bundle_dir / "manifest.json"
    if manifest.is_symlink() or not manifest.is_file():
        raise ValueError("manifest.json must be a regular file")
    digest = _sha256_file(manifest)
    if native_shard is not None:
        if not horizon or skip_lower or only_lower or shard is not None:
            raise ValueError("native shard requires a standalone partial invocation")
        verify_manifest(bundle_dir)
        result = {"ok": True, "mode": "partial_native", "shard": native_shard}
    else:
        result = _verify_seed(bundle_dir, checker_bin, jobs, timeout_sec,
                              skip_lower=skip_lower, only_lower=only_lower, shard=shard)
        if only_lower or not horizon:
            _confirm_generation(bundle_dir, digest)
            return result
    # Keep the actual native premises alive until the last distance check.
    from horizon.native import catalogue, verify_native
    tasks = catalogue()
    if native_shard is None:
        from horizon.pipeline import verify_horizon
        result.update(verify_horizon(tasks))
        if skip_lower:
            _confirm_generation(bundle_dir, digest)
            print("PARTIAL structural verification. Requires every seed and native shard.", flush=True)
            return result
    old = os.environ.get("CERTBOUNDS_NATIVE_CACHE")
    try:
        with tempfile.TemporaryDirectory(prefix="expanded-native-") as cache:
            os.environ["CERTBOUNDS_NATIVE_CACHE"] = cache
            verify_native(tasks, min(jobs, 6), metal=metal, shard=native_shard)
    finally:
        if old is None:
            os.environ.pop("CERTBOUNDS_NATIVE_CACHE", None)
        else:
            os.environ["CERTBOUNDS_NATIVE_CACHE"] = old
    _confirm_generation(bundle_dir, digest)
    result["wall_sec"] = round(time.monotonic() - t0, 4)
    if native_shard is None:
        print(f"VERIFICATION OK in {result['wall_sec']:.2f}s", flush=True)
    return result


def main() -> int:
    ap = argparse.ArgumentParser(
        description="Verify expanded quantum code bounds bundle.",
        allow_abbrev=False,
    )
    ap.add_argument("--bundle-dir", type=Path, default=Path(__file__).resolve().parent)
    ap.add_argument("--checker", type=str, required=False)
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--timeout-sec", type=float, default=120.0)
    ap.add_argument("--skip-lower", action="store_true")
    ap.add_argument("--native-shard", type=int)
    ap.add_argument("--metal", action="store_true")
    ap.add_argument("--only-lower", action="store_true")
    ap.add_argument("--shard", type=str, default=None)
    ap.add_argument("--verify-matrix-json", type=Path, default=None)
    ap.add_argument("--verify-farkas-json", type=Path, default=None)
    ap.add_argument("--verify-algebraic-json", type=Path, default=None)
    args = ap.parse_args()

    try:
        single_flags = [
            args.verify_matrix_json is not None,
            args.verify_farkas_json is not None,
            args.verify_algebraic_json is not None,
        ]
        if sum(single_flags) > 1:
            raise ValueError(
                "--verify-matrix-json, --verify-farkas-json, and --verify-algebraic-json are mutually exclusive"
            )
        single_mode = any(single_flags)
        if single_mode and (args.native_shard is not None or args.metal or args.skip_lower or args.only_lower or args.shard is not None):
            raise ValueError("--skip-lower/--only-lower/--shard cannot be combined with single-record flags")
        if args.verify_matrix_json is not None:
            if not args.checker:
                raise ValueError("--checker is required with --verify-matrix-json")
            rec = validate_lower_record(_load_strict_json(args.verify_matrix_json.read_text(encoding="utf-8")))
            res = _check_chunk_with_cpp((args.checker, [rec], args.timeout_sec))[0]
            print(json.dumps({"ok": True, **res}))
            return 0
        if args.verify_farkas_json is not None:
            res = verify_farkas_record(_load_strict_json(args.verify_farkas_json.read_text(encoding="utf-8")))
            print(json.dumps({"ok": True, **res}))
            return 0
        if args.verify_algebraic_json is not None:
            av = _load_algebraic_verifier()
            res = av.verify_algebraic_record(av.load_strict_json(args.verify_algebraic_json.read_text(encoding="utf-8")))
            print(json.dumps({"ok": True, **res}))
            return 0
        if args.skip_lower and args.only_lower:
            raise ValueError("--skip-lower and --only-lower are mutually exclusive")
        shard_tuple = parse_shard_spec(args.shard) if args.shard is not None else None
        if shard_tuple is not None and not args.only_lower:
            raise ValueError("--shard requires --only-lower")
        if not args.skip_lower and args.native_shard is None and not args.checker:
            raise ValueError("--checker is required unless --skip-lower is set")
        verify_bundle(
            args.bundle_dir.resolve(),
            args.checker,
            args.jobs,
            args.timeout_sec,
            skip_lower=args.skip_lower,
            only_lower=args.only_lower,
            shard=shard_tuple,
            native_shard=args.native_shard,
            metal=args.metal,
        )
        return 0
    except Exception as exc:
        print(f"VERIFICATION FAILED: {exc}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
