"""Replay binary additive distance exclusions from docs/design/binary_cubic.md."""

from functools import cache
from hashlib import sha256
import json
from pathlib import Path

PROFILE = "binary_cubic_v1"
TARGETS = (
    (25, 11, 6),
    (25, 13, 5),
    (26, 9, 7),
    (26, 12, 6),
    (26, 14, 5),
    (27, 10, 7),
    (28, 11, 7),
)


@cache
def _replay(n: int, k: int, d: int, raw: bytes) -> str:
    from .cubic import characters, finish

    data, residuals = characters.replay(n, k, d, raw)
    comparisons = finish.replay(n, k)
    transcript = [PROFILE, n, k, d, data, residuals, comparisons]
    encoded = json.dumps(transcript, separators=(",", ":"), sort_keys=True).encode("ascii")
    return "sha256:" + sha256(encoded).hexdigest()


def census_sha256(n: int, k: int, d: int) -> str:
    """Check the entire exclusion at the threshold d, then digest its transcript."""
    if any(type(x) is not int for x in (n, k, d)) or (n, k, d) not in TARGETS:
        raise ValueError("unsupported binary cubic parameters")
    try:
        # Bind the cache to the actual bytes, even after a successful replay.
        path = Path(__file__).with_name("cubic") / f"n{n}k{k}.json"
        return _replay(n, k, d, path.read_bytes())
    except (
        ArithmeticError,
        ImportError,
        LookupError,
        OSError,
        RecursionError,
        StopIteration,
        TypeError,
    ) as exc:
        raise ValueError(f"binary cubic replay unavailable or failed: {exc}") from exc
