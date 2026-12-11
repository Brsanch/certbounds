# Three qutrit constructions and two shortened codes

These files preserve the original matrices. The bounds below describe the
CertBounds grid. The construction credits belong to the named sources.

| Pure parameters | Matrix source | Input arrays | Supports checked |
| --- | --- | --- | ---: |
| `[[13,1,6]]_3` | [Katsutoshi Hashimoto, v1.2.1](https://doi.org/10.5281/zenodo.24624905), [matrix](QECC_q3_n13_k1_d6.json) | X, Z | 1,287 |
| `[[19,9,5]]_3` | [nondoli11, pinned revision](https://github.com/nondoli11/qutrit-code-records/blob/4eafb8d1b63b4449a6e1b3583bb8bb3244344c30/codes/qutrit_19_9_5.json), [matrix](qutrit_19_9_5.json) | H_X, H_Z | 3,876 |
| `[[20,10,5]]_3` | [Katsutoshi Hashimoto, v1.2.1](https://doi.org/10.5281/zenodo.24624905), [matrix](QECC_q3_n20_k10_d5.json) | X, Z | 4,845 |
| `[[18,10,4]]_3` | Shortening the length-19 matrix at its first site | Derived | 816 |
| `[[19,11,4]]_3` | Shortening the length-20 matrix at its first site | Derived | 969 |

The two Hashimoto files are the corresponding members under `certificates/`
in the versioned archive. The original MIT notices for [Hashimoto](LICENSE-Hashimoto)
and [nondoli11](LICENSE-nondoli11) accompany the data.

Run `.venv/bin/python scripts/certify_qutrit_imports.py` from the repository
root. The script checks the source digests, reads only the paired prime-field
rows for the construction, replays the [cut-rank check](../../docs/design/cut_rank.md),
and applies all qutrit lower-bound consequences. Every support of size
d−1 has full syndrome rank 2(d−1). The registry already contains matching
upper bounds from the [general LP](../../docs/design/lp_farkas_general_v1.md).

The length-19 and length-20 source matrices each have rank ten. The
projection onto the first coordinate pair has rank two. Restricting to
combinations vanishing on that pair therefore leaves eight independent
rows. Deleting the pair yields the two shorter codes in the table.

The registry checks these two matrices directly to avoid circular
dependencies through superseded records. For example, an earlier
length-20 bound at k = 10 depended on the k = 11 subcode step. A chain
from that parent through shortening to length 19 and lengthening back
to length 20 at k = 11 would close a cycle. Direct checks preserve the
older records and let the registry propagate the improved bounds.

The [replay test](../../tests/test_qutrit_imports.py) lifts the shortened
generators back into each parent by inserting the deleted zero pair.
It also verifies a minimum-weight logical operator for all five codes.
