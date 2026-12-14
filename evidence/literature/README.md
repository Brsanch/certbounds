# Reading the additive supplement

[additive.yaml](additive.yaml) lists the unassisted stabilizer claims selected
from fourteen additional source identifiers. The unit is a paper, cell and
direction. Several sources can support the same cell. The two releases
[10.5281/zenodo.23303035](https://doi.org/10.5281/zenodo.23303035) and
[10.5281/zenodo.23481970](https://doi.org/10.5281/zenodo.23481970) contain
disjoint lists of codes. Their titles are abbreviated in the registry.

Each group specifies the alphabet, distance convention, direction and
passage. Read each row as length, logical dimension exponent, distance and
optional row detail. The year for an arXiv identifier is the first posting
year. The separate version field selects the text that was read. File hashes
refer to the original PDFs and ZIP archives. The online table at
[10.3934/amc.2023036](https://doi.org/10.3934/amc.2023036) has a row locator
instead of a file hash.

From the repository root, regenerate or check the records offline with

```sh
.venv/bin/python scripts/index_additive.py --write
.venv/bin/python scripts/index_additive.py --check
.venv/bin/pytest -q tests/test_additive_index.py
```

The check compares the transcriptions with the generated YAML. It does
not replay a paper's proof or check a matrix's distance. The paper records
stay at L0. Separate cell certificates may establish some of the same
inequalities. Only strict improvements enter the grid's claimed layer.
For equal best values we keep all attaining sources from this supplement
and prefer a pure existence claim for propagation. The site derives
additional bounds without treating them as direct quotations.

## Selection limits

- A construction supplies a lower bound. An exclusion supplies an upper
  bound only within the family it covers. The argument in
  [arXiv:2401.06618v2](https://arxiv.org/abs/2401.06618v2), Section 5.2,
  covers additive stabilizers via binary symplectic geometry. At length
  seven Singleton equality forces purity. At length eight the projection
  in Lemma 49 excludes the putative pure state.
- In [arXiv:2202.08084v1](https://arxiv.org/abs/2202.08084v1), Section 3
  identifies the zero-ebit inner codes. Tables 1 and 2 use net transmission
  for the outer codes. For instance, the apparent ququart length-17
  dimension-one entry comes from a dimension-five code consuming four
  ebits. Only the explicit unassisted inputs enter the supplement.
- In [arXiv:1906.04964v1](https://arxiv.org/abs/1906.04964v1), the opening of
  Example 6, the field of order nine and the two ternary consequences agree.
  The later binary subscript is inconsistent with those data. We omit
  the two state rows of Table I to avoid inferring a pure distance from
  unspecified state conventions.
- In [arXiv:2405.15057v2](https://arxiv.org/abs/2405.15057v2), Section VI,
  the extension parameter counts coordinates. In Table IV, the row for
  length 18 and dimension eight gives index two, co-index seven and two
  extra coordinates, totaling 16. We omit that row and use only primary
  constructions, excluding the comparison list in Table I.
- In [arXiv:1602.00413v4](https://arxiv.org/abs/1602.00413v4), Examples 1
  and 2 give exclusions. Example 3 retains a possible weight distribution,
  so it supplies no exclusion for length 23 and dimension one.
