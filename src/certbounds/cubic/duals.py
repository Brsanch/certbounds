"""Exact character combinations for binary additive stabilizers.

Each Column holds N times the coefficient of a single A_i. The case split
and hypotheses live in Python. A JSON file may supply only integer weights.
"""

from fractions import Fraction
import json
from math import comb


def require(condition: bool, label: str) -> None:
    if not condition:
        raise ValueError(f"binary cubic check failed for {label}")


def _unique_pairs(pairs: list[tuple[str, object]]) -> dict[str, object]:
    obj = {}
    for key, value in pairs:
        require(key not in obj, f"duplicate key {key!r}")
        obj[key] = value
    return obj


def multipliers(raw: bytes) -> dict[str, dict[str, int]]:
    data = json.loads(raw, object_pairs_hook=_unique_pairs)
    require(type(data) is dict and bool(data), "multiplier file")
    for name, row in data.items():
        require(type(row) is dict and bool(row), name)
        require(all(type(v) is int for v in row.values()), name)
    return data


def kraw(n: int, j: int, i: int) -> int:
    return sum((-1) ** t * 3 ** (j - t) * comb(i, t) * comb(n - i, j - t) for t in range(j + 1))


class Column:
    def __init__(self, n: int, k: int, d: int, i: int, data: dict[str, dict[str, int]]):
        self.i = i
        self.size = size = 1 << (n - k)
        self.a = a = [size * (i == j) for j in range(n + 1)]
        self.b = b = [kraw(n, j, i) for j in range(n + 1)]
        self.c = c = [(-1) ** i * x for x in b]
        self.u = [size * (-1) ** (i // 2) * x for x in b]
        self.v = [(-1) ** i * x for x in self.u]
        self.low = sum(a[1:d])
        self.zero = {f"D{j}": b[j] - a[j] for j in range(d)}
        self.nonnegative = {f"C{j}": x for j, x in enumerate(c)}
        self.data = data
        self.residuals: dict[str, int] = {}

    def check(
        self,
        name: str,
        goal: int | Fraction = 0,
        threshold: int | Fraction | None = None,
        *,
        equal: dict[str, int] | None = None,
        positive: dict[str, int] | None = None,
        strict: bool = True,
    ) -> None:
        """Prove goal > threshold (or >=), or refute the rows if no threshold."""
        require(name in self.data and name not in self.residuals, name)
        weights = self.data[name].copy()
        if threshold is None:
            # The entire combination is <= 0, strictly negative at A_0.
            require(goal == 0, name)
            slack = 0
        else:
            den = weights.pop("den")
            constant = weights.pop("A0")
            require(den > 0, name)
            bound = Fraction(constant, den)
            require(bound > threshold if strict else bound >= threshold, name)
            slack = den * goal - constant * self.a[0]

        zero = self.zero | (equal or {})
        nonnegative = self.nonnegative | (positive or {})
        for key, value in weights.items():
            if key in zero:
                slack -= value * zero[key]
            else:
                require(key in nonnegative and value >= 0, f"{name} multiplier {key}")
                slack -= value * nonnegative[key]
        require(slack >= 0 and (threshold is not None or self.i > 0 or slack > 0), name)
        require(slack == int(slack), name)
        self.residuals[name] = int(slack)
