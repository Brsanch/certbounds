"""Finite norm and physical exclusions beyond the quartic bound. See NORMS.md."""

from functools import lru_cache
from math import comb
from pathlib import Path
import subprocess
import tempfile

THREE_PAIR = "three_pair_sextic"
DEGREES = {"paired_quintic": 5, "paired_sextic": 6, "paired_septic": 7, THREE_PAIR: 6}


@lru_cache(maxsize=1)
def _compiled():
    directory = tempfile.TemporaryDirectory(prefix="bounds-higher-norm-")
    exe = Path(directory.name) / "higher_norm"
    subprocess.run(["c++", "-std=c++17", "-O3", "-Wall", "-Wextra", "-Werror", str(Path(__file__).with_suffix(".cpp")),
                    "-o", str(exe)], check=True, capture_output=True, timeout=90)
    return directory, exe


def _receipt(proc, q, h, degree, pairs, *, three_pair=False):
    lines = proc.stdout.splitlines()
    if proc.returncode or len(lines) != degree-2:
        raise ValueError("Higher norm checker did not complete")

    def read(line, tag, count):
        fields = line.split()
        if (len(fields) != count+1 or fields[0] != tag
                or any(not x.isascii() or not x.isdecimal() for x in fields[1:])):
            raise ValueError("Malformed higher norm receipt")
        return [int(x) for x in fields[1:]]

    stages = []
    for delta, line in enumerate(lines[:-1], 4):
        index, trials, kept, factors, survivors = read(line, "NORM", 5)
        take = min(delta-1, pairs-(degree-delta))
        expected = q**5 if delta == 4 else comb(pairs, take)*(q+1)**take
        if (index != delta or trials != expected or not kept or not factors
                or kept > q**(delta+1)*sum(q**j for j in range(delta-3))
                or factors > kept*2**delta or survivors > factors
                or survivors > (2 if three_pair else 1) * int(delta == degree)):
            raise ValueError("Incomplete higher norm exclusion")
        stages.append(dict(delta=delta, trials=trials, filtered=kept, factors=factors, projections=survivors))
    masks, restrictions, lines_checked = read(lines[-1], "COVER", 3)
    projections = stages[-1]["projections"]
    if projections:
        groups = 2 if three_pair else 3
        choices = comb((2*q+2)//groups, (q+degree-1-h)//groups)
        if (not three_pair and (q, h, degree) not in ((13, 10, 6), (17, 12, 7))
                or masks != projections*2**h or restrictions != masks*groups*choices or not lines_checked):
            raise ValueError("Incomplete physical exclusion")
    elif masks or restrictions or lines_checked:
        raise ValueError("Unexpected physical receipt")
    return dict(norm_stages=stages, unequal_pairs=pairs, zero_masks=masks,
                restrictions=restrictions, physical_lines=lines_checked)


def check_higher(w, nu, poly, histogram, options, rank_fp):
    q, n, sites = w["q"], w["n"], w["sites"]
    degree = DEGREES[w["proof"]]
    three_pair = w["proof"] == THREE_PAIR
    h = len(sites)
    if (q not in (11, 13, 17, 19) or 2*degree >= q or not degree < h <= 12
            or n != 2*q+2+2*h or w["d"] != q+degree or any(histogram[h-degree+2:])):
        raise ValueError("Invalid higher norm parameters or linear singleton bound")
    entries = [q, nu, h, degree, *poly]
    ratios = {}
    pairs = 0
    for (t, y), values in zip(sites, options, strict=True):
        if len(values) != 1 or 1 in values:
            raise ValueError("Expected a common nontrivial ratio per reference block")
        ratio, = values
        key = tuple(t)
        if key in ratios and ratios[key] != ratio:
            pairs += 1
        ratios[key] = ratio
        entries.extend([*t, *y, ratio])
    if three_pair:
        if q not in (13, 17) or h != 9 or pairs != 3 or len(ratios) != 6:
            raise ValueError("Three-pair sextic requires three unequal pairs and three isolated sites")
    elif pairs < degree-2:
        raise ValueError("Insufficient unequal opposite pairs for interpolation")

    if three_pair or (q, h, degree) in ((13, 10, 6), (17, 12, 7)):
        # The cover tests one phase. Verify that multiplying by i preserves the
        # span, including every weighted old symbol and every physical reference.
        rotated = []
        for row in w["matrix"]:
            new = []
            for j, wt in enumerate(w["weights"] + [1]*(2*h)):
                new.extend((nu*row[2*j+1]*pow(wt, -1, q) % q, wt*row[2*j] % q))
            rotated.append(new)
        if rank_fp(w["matrix"] + rotated, q) != n:
            raise ValueError("Physical span is not closed under phase scaling")

    entries.extend(w["weights"])
    for row in w["matrix"]:
        entries.extend(row)
    directory, exe = _compiled()
    command = [str(exe)] + (["--three-pair-sextic"] if three_pair else [])
    proc = subprocess.run(command, input=" ".join(map(str, entries))+"\n",
                          text=True, capture_output=True, timeout=3600 if three_pair else 1800)
    return q+degree, _receipt(proc, q, h, degree, pairs, three_pair=three_pair)
