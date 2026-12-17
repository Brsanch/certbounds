"""Elementary finite bounds shared by the seven cases."""

from math import comb, isqrt

from .duals import require


def pair_cap(r: int) -> int:
    """Largest h with binom(h,2) <= 2^r - 1."""
    return (1 + isqrt(8 * (2**r - 1) + 1)) // 2


def small_forms(bits: int) -> list[tuple[int, int, int, int]]:
    """Weight, effective bits, largest and next nonzero-frequency caps.

    The zero function, products of an affine bit and a paired quadratic,
    and the exceptional sum of two three-bit indicators exhaust weight < 1/4.
    """
    size = 1 << bits
    forms = [(0, 0, 0, 0)]
    for t in range(1, (bits - 1) // 2 + 1):
        weight = size // 4 - (size >> (t + 2))
        forms.append((weight, 1 + 2 * t, 2 * weight, size >> (t + 1)))
    forms.append((7 * size // 32, 6, 3 * size // 16, 3 * size // 16))
    return forms


def shortening() -> list:
    """The common impossible 24-site shortening and its further projections."""
    weights = (16, 18, 20, 22)
    rows = [(24, 10, (459, 168, 324, 72))]
    for b in range(25):
        rows.append((23, 8, (159 - b, 24 + 3 * b, 72 - 3 * b, b)))
    for n, m, counts in rows:
        for j in range(4 if n == 24 else 3):
            # Polynomials in n-w of successive degrees have full rank here.
            observed = sum(v * comb(n - w, j) for v, w in zip(counts, weights, strict=True))
            require(observed == comb(n, j) * ((1 << (m - 2 * j)) - 1), "shortened moment")
        require(counts[1] + counts[3] > 0, "positive restricted weight")
    require([r for w, r, *_ in small_forms(10) if w == 168 + 72] == [9], "rank eight")
    average = 168 * 6 + 72 * 2
    minima = [
        (b, r, (1 << (b - 1)) - (1 << (b - 1 - r // 2))) for b in (7, 8) for r in range(4, b + 1, 2)
    ]
    require(
        average == 24 * 48 and [(b, r) for b, r, w in minima if w <= 48] == [(7, 4)],
        "radical forced in every shortening",
    )
    return [rows, minima]
