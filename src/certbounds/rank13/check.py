"""Check coverage and reject any surviving disjoint-pair configuration."""

from collections import Counter
from sys import stdin

if not __debug__:
    raise SystemExit("Run with assertions")

if __name__ == "__main__":
    bases, output = (part.splitlines() for part in stdin.read().split("---\n"))
    assert len(bases) == len(output) == 496
    types = (
        (6, 1, 17),
        (5, 1, 19),
        (4, 1, 46),
        (3, 0, 9),
        (3, 1, 28),
        (2, 0, 60),
        (2, 1, 264),
        (0, 0, 29),
        (0, 1, 24),
    )
    ids = [(t, z, j) for t, z, n in types for j in range(n)]
    ranks = Counter()
    visited = Counter()
    cliques = Counter()
    for src, out, key in zip(bases, output, ids):
        row = tuple(map(int, src.split()))
        assert len(row) == 3 + 14 * 16
        assert set(row[3:]) <= {0, 1, 2}
        assert row[:3] == key
        words = out.split()
        assert tuple(map(int, words[:3])) == key
        if words[3:] == ["rank2-null"]:
            assert key[1] == 1
            ranks[0] += 1
            continue
        assert words[3] == "r" and words[5] == "P"
        r = int(words[4])
        ranks[r] += 1
        rest = words[7:]
        for w in range(7 - r, r + 1):
            assert rest[0] == "w" + str(w)
            assert [s[0] for s in rest[1:5]] == list("LABC")
            counts = [int(s[1:]) for s in rest[1:5]]
            visited[w] += 1
            cliques[w] += counts[-1]
            rest = rest[5:]
        assert rest == [], (key, rest)
    assert ranks == {0: 395, 2: 13, 3: 4, 4: 6, 5: 53, 6: 25}
    assert visited == {1: 25, 2: 78, 3: 84, 4: 84, 5: 78, 6: 25}
    assert cliques == {6: 420, 5: 0, 4: 0, 3: 0, 2: 0, 1: 0}
    print(
        "496 representatives, 395 rank exclusions,",
        sum(visited.values()),
        "weight cases,",
        sum(cliques.values()),
        "axis sets, no survivors",
    )
