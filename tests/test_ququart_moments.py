"""Cross-check the alternating equations against polynomial weights on GF(16)."""

from itertools import combinations, product

import pytest

from certbounds import ququart_moments as moments
from certbounds.stabilizer import FiniteField


def test_local_forms_by_pfaffian():
    good = moments._nonsingular()
    for mask in range(64):
        a, b, c, d, e, f = ((mask >> j) & 1 for j in range(6))
        assert (mask in good) == bool(a*f ^ b*e ^ c*d)


@pytest.mark.parametrize("t,points", [(5, (*range(16), None)), (4, tuple(range(2, 16)))])
def test_kernel_by_trace_weights(t, points):
    # Compare every assignment with the span of Tr(a(uv² + u²v)). For five
    # rows a runs through homogeneous cubics. For four rows use sextics
    # vanishing at infinity, 0, 1, hence x(x+1) times an affine cubic.
    field = FiniteField(2, 4, (1, 1, 0, 0, 1))
    basis = field.basis_powers()
    products = [field.mul(u, field.mul(v, v)) ^ field.mul(v, field.mul(u, u))
                for u, v in combinations(basis, 2)]
    forms = [sum(field.trace(field.mul(a, y)) << j for j, y in enumerate(products))
             for a in range(16)]
    span = {0}
    for c, degree in product(basis, range(4)):
        vector = 0
        for site, x in enumerate(points):
            if x is None:
                weight = c if degree == 3 else 0
            else:
                weight = field.mul(c, field.pow(x, degree))
                if t == 4:
                    weight = field.mul(weight, field.mul(x, x ^ 1))
            vector |= forms[weight] << (6 * site)
        span |= {word ^ vector for word in span}
    assert len(span) == 65_536
    assert set(moments._kernel(t, points)) == span


def test_moment_replay():
    moments.check_moments()


@pytest.mark.parametrize("target", [4, 5])
def test_reject_unexpected_full_support(monkeypatch, target):
    kernel = moments._kernel

    def changed(t, points):
        rows = kernel(t, points)
        if t == target:
            # Repeat an invertible form at every site, keeping the count fixed.
            rows[0] = sum(12 << (6 * i) for i in range(len(points)))
        return rows

    monkeypatch.setattr(moments, "_kernel", changed)
    with pytest.raises(ValueError, match="support distribution"):
        moments.check_moments()


def test_reject_incomplete_enumeration(monkeypatch):
    monkeypatch.setattr(moments, "_kernel", lambda t, points: [0] * 65_536)
    with pytest.raises(ValueError, match="incomplete"):
        moments.check_moments()
