"""Closure of checked additive stabilizer bounds, with a replayable proof DAG.

The caller checks the construction and exclusion certificates before passing
them here, in stable input order. No proposed result table supplies premises.
For dependent constructions, close each batch first and pass the resolved
node IDs as parents. A node's distance, purity and linearity travel together.
"""

from __future__ import annotations

from heapq import heappop, heappush
from itertools import zip_longest
import json
from pathlib import Path
from typing import Iterable, NamedTuple


MAX_N_BY_Q = {
    2: 256, 3: 160, 4: 160, 5: 160, 7: 130, 8: 130, 9: 130,
    11: 130, 13: 180, 16: 100, 17: 100, 19: 100, 23: 100, 25: 100,
    27: 100, 29: 100, 31: 100, 32: 100,
}
_PRIMES = frozenset({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31})
Key = tuple[int, int, int]


def _cell(q: int, n: int, k: int) -> str:
    return f"q{q}-n{n}-k{k}"


def _singleton(n: int, k: int) -> int:
    return (n - k) // 2 + 1


class Node(NamedTuple):
    id: int
    q: int
    n: int
    k: int
    value: int
    pure_to: int
    linear: bool
    rule: str
    parents: tuple[int, ...]
    source: str

    @property
    def direction(self) -> str:
        return "lower" if self.pure_to else "upper"

    def record(self) -> dict:
        return dict(id=self.id, q=self.q, n=self.n, k=self.k, dir=self.direction,
                    value=self.value, pure_to=self.pure_to, linear=self.linear,
                    rule=self.rule, parents=list(self.parents), source=self.source)


def _covers(a: Node, d: int, pt: int, linear: bool) -> bool:
    # A weaker pure premise can shorten when a stronger impure one cannot.
    return (a.value >= d and a.pure_to >= pt and (a.linear or not linear)
            and (pt < d or a.pure_to == a.value))


class Horizon:
    """Monotone, incremental closure with independent lower and upper fronts."""

    def __init__(self, max_n_by_q: dict[int, int] | None = None):
        grid = MAX_N_BY_Q if max_n_by_q is None else max_n_by_q
        if not grid or any(type(q) is not int or q not in MAX_N_BY_Q or
                           type(n) is not int or not 1 <= n <= MAX_N_BY_Q[q]
                           for q, n in grid.items()):
            raise ValueError("invalid horizon")
        self.max_n_by_q = dict(sorted(grid.items()))
        self._low: dict[Key, list[Node]] = {}
        self._high: dict[Key, Node] = {}
        self._nodes: list[Node] = []
        self._bases: dict[tuple[Key, bool], Node] = {}
        self._pending: list[tuple[int, int, int, int]] = []
        self._inners = {q: [] for q in grid}
        self._outer = {}
        for q in self.max_n_by_q:
            degree, power = 1, q
            while power <= max(grid):
                if power in grid:
                    self._inners[power].append((q, degree))
                    self._outer[q, degree] = power
                degree += 1
                power *= q

    def _check(self, q: int, n: int, k: int, d: int = 1, pt: int = 1,
               linear: bool = False) -> None:
        if not (type(q) is type(n) is type(k) is type(d) is type(pt) is int
                and type(linear) is bool and 1 <= n <= self.max_n_by_q.get(q, 0)
                and 0 <= k <= n and 1 <= pt <= d <= _singleton(n, k)):
            raise ValueError(f"invalid parameters {(q, n, k, d, pt, linear)}")

    def _source(self, source: str, parents: Iterable[int]) -> tuple[int, ...]:
        if type(source) is not str or not source.strip():
            raise ValueError("missing checked source identifier")
        ids = tuple(parents)
        for i in ids:
            if type(i) is not int or not 1 <= i <= len(self._nodes):
                raise ValueError(f"unknown premise {i!r}")
        return ids

    def add_lower(self, q: int, n: int, k: int, d: int, pure_to: int = 1,
                  linear: bool = False, source: str = "", *,
                  parents: Iterable[int] = ()) -> Node | None:
        """Admit a checked construction. Composite linearity needs its own proof."""
        self._check(q, n, k, d, pure_to, linear)
        if k == 0 and pure_to != d:
            raise ValueError("state distance must be proved pure")
        ids = self._source(source, parents)
        return self._lower(q, n, k, d, pure_to, linear or q in _PRIMES,
                           "checked", ids, source)

    def specific_lower(self, q, n, k, d, pure_to, linear, source):
        """Keep the exact named code if its additional structure is used later.

        A stronger frontier point need not be CSS. A dominated code may still
        be cited for that property, without re-queuing its weaker endpoint.
        """
        node = self.add_lower(q, n, k, d, pure_to, linear, source)
        if node is None:
            node = Node(len(self._nodes) + 1, q, n, k, d, pure_to, linear or q in _PRIMES,
                        "checked", (), source)
            self._nodes.append(node)
        return node

    def add_upper(self, q: int, n: int, k: int, d: int, source: str = "", *,
                  parents: Iterable[int] = ()) -> Node | None:
        """Admit only a checked universal upper, covering degeneracy for k > 0."""
        self._check(q, n, k, d)
        return self._upper(q, n, k, d, "checked", self._source(source, parents), source)

    def _lower(self, q, n, k, d, pt, linear, rule, parents, source=""):
        if d < 2:
            return None
        key = (q, n, k)
        old = self._low.get(key)
        if old:
            for w in old:
                if _covers(w, d, pt, linear):
                    return None
        bound = self._high.get(key)
        if d > (bound.value if bound else _singleton(n, k)):
            raise ValueError(f"conflict at {_cell(*key)} from {rule} {source}")
        node = Node(len(self._nodes) + 1, q, n, k, d, pt, linear, rule, parents, source)
        if old:
            updated = [v for v in old if not _covers(node, v.value, v.pure_to, v.linear)]
            updated.append(node)
            updated.sort(key=lambda v: (-v.value, -v.pure_to, -v.linear, v.id))
            self._low[key] = updated
        else:
            self._low[key] = [node]
        self._nodes.append(node)
        heappush(self._pending, (-d, -pt, -linear, node.id))
        return node

    def _upper(self, q, n, k, d, rule, parents, source=""):
        key = (q, n, k)
        old = self._high.get(key)
        if d >= (old.value if old else _singleton(n, k)):
            return None
        lower = self._low.get(key)
        if lower and d < lower[0].value:
            raise ValueError(f"conflict at {_cell(*key)} from {rule} {source}")
        node = Node(len(self._nodes) + 1, q, n, k, d, 0, False, rule, parents, source)
        self._high[key] = node
        self._nodes.append(node)
        heappush(self._pending, (d, 0, 0, node.id))
        return node

    def add_archive(self, bundle_dir: Path) -> None:
        """Import a *previously verified* archive, including nonwinning edges.

        This is a transport adapter. Its caller must first verify all the
        named files as a single archive, including the raw distance checks.
        Raw data supply only additivity. Hermitian and CSS proofs for the
        listed algebraic constructions imply field linearity as well.
        """
        data = Path(bundle_dir) / "data"
        path = data / "seed_bounds_table.json"
        if not path.exists():
            path = data / "bounds_table.json"
        table = json.loads(path.read_bytes())
        grid = table["summary"]["max_n_by_q"]
        cells = table["cells"]
        for name in ("lower_witnesses", "algebraic_witnesses", "propagation_dag"):
            with (data / f"{name}.jsonl").open(encoding="utf-8") as stream:
                for line in stream:
                    r = json.loads(line)
                    if name == "propagation_dag":
                        if r["dir"] == "upper":
                            continue
                        if r["dir"] != "lower" or type(r["pure_to"]) is not int:
                            raise ValueError("invalid archive edge")
                        d = r["value"]
                        pt = min(d, r["pure_to"])
                    else:
                        if type(r["pure"]) is not bool:
                            raise ValueError("invalid archive purity")
                        d = r["d"]
                        pt = d if r["pure"] or not r["k"] else 1
                    linear = name == "algebraic_witnesses" and r["kind"] in {
                        "one_point_ag", "punctured_hermitian_bch", "plotkin_nested_cyclic",
                        "css_cyclic_bch", "css_constacyclic_bch", "hermitian_constacyclic_bch",
                        "reed_muller_css", "hermitian_curve_ag", "elliptic_curve_ag",
                    }
                    self.add_lower(r["q"], r["n"], r["k"], d, pt, linear, "seed/" + r["id"])
        count = 0
        for q in sorted(map(int, grid)):
            limit = grid[str(q)]
            if type(limit) is not int or not 1 <= limit <= self.max_n_by_q.get(q, 0):
                raise ValueError("archive outside horizon")
            for n in range(1, limit + 1):
                for k in range(n + 1):
                    cid = _cell(q, n, k)
                    lo, hi = cells[cid]
                    self._check(q, n, k, lo)
                    if lo > hi or lo != self.lower(q, n, k).value:
                        raise ValueError(f"archive lower mismatch at {cid}")
                    self.add_upper(q, n, k, hi, source="seed/" + cid)
                    count += 1
        if len(cells) != count:
            raise ValueError("archive cell count mismatch")

    def _base(self, q, n, k, upper=False):
        # Materialize trivial premises only when requested by a construction.
        # They are mathematical defaults and never enter the work queue.
        key = ((q, n, k), upper)
        if key in self._bases:
            return self._bases[key]
        node = Node(len(self._nodes) + 1, q, n, k, _singleton(n, k) if upper else 1,
                    0 if upper else 1, not upper, "singleton" if upper else "trivial",
                    (), "")
        self._nodes.append(node)
        self._bases[key] = node
        return node

    def frontier(self, q: int, n: int, k: int) -> tuple[Node, ...]:
        """Nondominated actual witnesses in decreasing distance order."""
        self._check(q, n, k)
        old = self._low.get((q, n, k))
        return tuple(old) if old else (self._base(q, n, k),)

    def lower(self, q: int, n: int, k: int, d: int = 1, pure_to: int = 1,
              linear: bool = False) -> Node | None:
        """Find one witness jointly proving the requested guarantees."""
        self._check(q, n, k, d, linear=linear)
        if type(pure_to) is not int or pure_to < 1:
            raise ValueError("invalid purity request")
        for node in self.frontier(q, n, k):
            if node.value >= d and node.pure_to >= pure_to and (not linear or node.linear):
                return node
        if d == pure_to == 1 and linear:
            # Full-space and product-code identities remain available even
            # if a stronger, merely additive witness replaced them.
            return self._base(q, n, k)
        return None

    def upper(self, q: int, n: int, k: int) -> Node:
        self._check(q, n, k)
        return self._high.get((q, n, k)) or self._base(q, n, k, True)

    def _next_upper(self, w: Node) -> None:
        q, n, k, u = w.q, w.n, w.k, w.value
        if not k:
            return
        ids = (w.id,)
        if n > k:
            self._upper(q, n-1, k, u, "lengthening_upper", ids)
            self._upper(q, n, k+1, u, "subcode_upper", ids)
        if n < self.max_n_by_q[q]:
            if q in _PRIMES:
                self._upper(q, n+1, k, u+1, "puncturing_upper", ids)
            # Equality in even-redundancy Singleton forces purity. A
            # putative longer QMDS code would shorten to the excluded one.
            t = _singleton(n, k)
            if (n-k) % 2 == 0 and t >= 3 and u < t:
                self._upper(q, n+1, k-1, t, "qmds_shortening_upper", ids)

    def _next_lower(self, w: Node) -> None:
        q, n, k, d, pt, lin = w.q, w.n, w.k, w.value, w.pure_to, w.linear
        ids = (w.id,)
        if k and n < self.max_n_by_q[q]:
            self._lower(q, n+1, k, d, 1, lin, "lengthening", ids)
        if k > 1 or (k == 1 and pt == d):
            self._lower(q, n, k-1, d, pt, lin, "subcode", ids)
        if d > 2:
            if lin or pt >= 2:
                self._lower(q, n-1, k, d-1, max(1, pt-1), lin, "puncturing", ids)
            if pt == d:
                self._lower(q, n-1, k+1, d-1, d-1, lin, "shortening", ids)
        for base, r in self._inners[q]:
            if r > 1 and r*n <= self.max_n_by_q[base]:
                self._lower(base, r*n, r*k, d, pt, lin or base in _PRIMES, "symbol_split", ids)

    def _concat(self, inner: Node, outer: Node) -> None:
        q = inner.q
        self._lower(q, inner.n * outer.n, inner.k * outer.k,
                    inner.value * outer.value, min(inner.pure_to, inner.value * outer.pure_to),
                    q in _PRIMES or (inner.k == 1 and inner.linear and outer.linear),
                    "concatenation", (inner.id, outer.id))

    def _products(self, w: Node) -> None:
        if w.k == 0:
            return
        # Try both roles, including when a later batch improves an outer code.
        for q, r in self._inners[w.q]:
            for n in range(max(2, r), self.max_n_by_q[q] // w.n + 1):
                for v in self._low.get((q, n, r), ()):
                    self._concat(v, w)
        outer = self._outer.get((w.q, w.k))
        if outer:
            limit = min(self.max_n_by_q[outer], self.max_n_by_q[w.q] // w.n)
            for n in range(2, limit + 1):
                for k in range(1, n-1):
                    for v in self._low.get((outer, n, k), ()):
                        self._concat(w, v)

    def _sum_needed(self, w: Node) -> bool:
        # If a shorter operand covers a lengthened one, take the sum first,
        # then lengthen. Likewise a subcode can be taken after the sum.
        # The order (n, -k) strictly decreases in both reductions.
        q, n, k = w.q, w.n, w.k
        if k:
            if w.pure_to == 1:
                for v in self._low.get((q, n-1, k), ()):
                    if v.value >= w.value and (v.linear or not w.linear):
                        return False
            for v in self._low.get((q, n, k+1), ()):
                if (v.value >= w.value and v.pure_to >= w.pure_to
                        and (v.linear or not w.linear)
                        and (w.pure_to < w.value or v.value == w.value)):
                    return False
        return True

    def _sums(self, q: int, fresh: list[Node]) -> None:
        limit = self.max_n_by_q[q]
        active = [w for w in fresh if self._sum_needed(w)]
        if not active:
            return
        largest_partner = limit - min(w.n for w in active)
        by_length = [[] for _ in range(largest_partner + 1)]
        for n in range(2, largest_partner + 1):
            for k in range(n-1):
                for w in self._low.get((q, n, k), ()):
                    if self._sum_needed(w):
                        by_length[n].append(w)
        fresh_ids = {w.id for w in active}
        for a in active:
            for n in range(2, limit - a.n + 1):
                length = a.n + n
                for b in by_length[n]:
                    if b.id < a.id and b.id in fresh_ids:
                        continue
                    k = a.k + b.k
                    d = min(a.value, b.value)
                    pt = min(a.pure_to, b.pure_to)
                    linear = a.linear and b.linear
                    old = self._low.get((q, length, k))
                    if old and _covers(old[0], d, pt, linear):
                        continue
                    self._lower(q, length, k, d, pt, linear, "direct_sum", (a.id, b.id))

    def close(self) -> None:
        """Saturate from changed facts. No work is repeated for an idle batch."""
        while self._pending:
            changed = set()
            while self._pending:
                w = self._nodes[heappop(self._pending)[3] - 1]
                key = (w.q, w.n, w.k)
                if w.pure_to:
                    if w in self._low[key]:
                        changed.add(key)
                        self._next_lower(w)
                elif w is self._high[key]:
                    self._next_upper(w)
            by_q = {}
            for key in sorted(changed):
                by_q.setdefault(key[0], []).extend(self._low[key])
            for q, fresh in by_q.items():
                for w in fresh:
                    self._products(w)
                self._sums(q, fresh)

    def _grid(self):
        for q, limit in self.max_n_by_q.items():
            for n in range(1, limit + 1):
                for k in range(n + 1):
                    key = (q, n, k)
                    lo, hi = self._low.get(key), self._high.get(key)
                    yield _cell(*key), [lo[0].value if lo else 1, hi.value if hi else _singleton(n, k)]

    def cells(self) -> dict[str, list[int]]:
        self.close()
        return dict(self._grid())

    def _proof(self):
        self.close()
        # Keep surviving alternatives and their exact ancestors. Omit
        # superseded intermediate relaxations and unused default lookups.
        needed = {w.id for front in self._low.values() for w in front}
        needed.update(w.id for w in self._high.values())
        for w in reversed(self._nodes):
            if w.id in needed:
                needed.update(w.parents)
        for w in self._nodes:
            if w.id in needed:
                yield w

    def trace(self):
        """Yield JSON-compatible rows in topological order. IDs can have gaps."""
        for w in self._proof():
            yield w.record()

    def _check_step(self, w: Node) -> None:
        """Independently check the conclusion from its immutable premises."""
        q, n, k, d, pt, lin = w.q, w.n, w.k, w.value, w.pure_to, w.linear
        self._check(q, n, k, d, pt or 1, lin)
        if any(p <= 0 or p >= w.id for p in w.parents):
            raise ValueError(f"non-topological premise at {w.id}")
        if w.rule == "checked":
            # Admitted only by the caller's certificate check. The archive
            # trace is compared with this exact checked row, never imported.
            if not w.source or (pt and not k and pt != d):
                raise ValueError(f"invalid source at {w.id}")
            return
        if w.rule == "singleton":
            good = not w.parents and not pt and not lin and d == _singleton(n, k)
        elif w.rule == "trivial":
            good = not w.parents and d == pt == 1 and lin
        elif w.rule in {"direct_sum", "concatenation"}:
            a, b = (self._nodes[i-1] for i in w.parents)
            good = a.q == q and a.pure_to > 0 and b.pure_to > 0
            if w.rule == "direct_sum":
                good = (good and b.q == q and n == a.n+b.n and k == a.k+b.k
                        and d == min(a.value, b.value) and pt == min(a.pure_to, b.pure_to)
                        and lin == (a.linear and b.linear))
            else:
                good = (good and a.k > 0 and b.k > 0 and b.q == q**a.k
                        and n == a.n*b.n and k == a.k*b.k and d == a.value*b.value
                        and pt == min(a.pure_to, a.value*b.pure_to)
                        and lin == (q in _PRIMES or (a.k == 1 and a.linear and b.linear)))
        else:
            (i,) = w.parents
            a = self._nodes[i-1]
            if w.rule == "symbol_split":
                r = n // a.n
                good = (r >= 2 and q**r == a.q and r*a.n == n and r*a.k == k
                        and d == a.value and pt == a.pure_to > 0
                        and lin == (q in _PRIMES or a.linear))
            elif pt:
                good = a.q == q and a.pure_to > 0 and lin == a.linear
                if w.rule == "lengthening":
                    good = (good and k == a.k > 0 and n == a.n+1
                            and d == a.value and pt == 1)
                elif w.rule == "subcode":
                    good = (good and n == a.n and k+1 == a.k and d == a.value
                            and pt == a.pure_to and (k > 0 or pt == d))
                elif w.rule == "puncturing":
                    good = (good and n+1 == a.n and k == a.k and d+1 == a.value
                            and pt == max(1, a.pure_to-1) and (a.linear or a.pure_to >= 2)
                            and (k > 0 or a.pure_to == a.value))
                elif w.rule == "shortening":
                    good = (good and n+1 == a.n and k == a.k+1
                            and a.pure_to == a.value == d+1 and pt == d)
                else:
                    good = False
            else:
                good = a.q == q and a.k > 0 and a.pure_to == 0 and not lin
                if w.rule == "subcode_upper":
                    good = good and n == a.n and k == a.k+1 and d == a.value
                elif w.rule == "lengthening_upper":
                    good = good and n+1 == a.n and k == a.k and d == a.value
                elif w.rule == "puncturing_upper":
                    good = (good and q in _PRIMES and n == a.n+1
                            and k == a.k and d == a.value+1)
                elif w.rule == "qmds_shortening_upper":
                    good = (good and n == a.n+1 and k+1 == a.k
                            and d >= 3 and a.n-a.k == 2*(d-1) and a.value < d)
                else:
                    good = False
        if not good:
            raise ValueError(f"invalid {w.rule} step at {w.id}")

    def verify(self, cells: dict, trace: Iterable[dict]) -> None:
        """Check exact DAG and all endpoints against closure from checked inputs.

        Supply JSON decoded with duplicate keys, floats and constants rejected.
        The checked seed stream must be identical to the builder's, including
        construction order. No witness flags are read back from the proposed DAG.
        """
        self.close()
        if type(cells) is not dict:
            raise ValueError("expected cell map")
        count = 0
        for cid, interval in self._grid():
            pair = cells.get(cid)
            if (type(pair) is not list or pair != interval
                    or any(type(v) is not int for v in pair)):
                raise ValueError(f"interval mismatch at {cid}")
            count += 1
        if len(cells) != count:
            raise ValueError("unexpected cell")
        for w, row in zip_longest(self._proof(), trace):
            if (w is None or type(row) is not dict or row != w.record()
                    or type(row["linear"]) is not bool
                    or any(type(row[f]) is not int for f in ("id", "q", "n", "k", "value", "pure_to"))
                    or any(type(i) is not int for i in row["parents"])):
                raise ValueError(f"trace mismatch at {w.id if w else 'end'}")
            self._check_step(w)
