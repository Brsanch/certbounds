"""Field orders and the quantum Singleton bound."""
from __future__ import annotations



def prime_power_factors(q: int) -> tuple[int, int]:
    """Return (p, m) such that q == p**m with p prime, or raise ValueError."""
    if q < 2:
        raise ValueError(f"q must be >= 2, got {q}")
    n = q
    p = 2
    while p * p <= n:
        if n % p == 0:
            m = 0
            while n % p == 0:
                n //= p
                m += 1
            if n != 1:
                raise ValueError(f"q={q} is not a prime power")
            return p, m
        p += 1
    return q, 1


def is_prime(q: int) -> bool:
    p, m = prime_power_factors(q)
    return m == 1 and p == q


def quantum_singleton(n: int, k: int) -> int:
    """Quantum Singleton upper bound floor((n - k) / 2) + 1."""
    return (n - k) // 2 + 1
