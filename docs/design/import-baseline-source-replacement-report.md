# Claimed bounds that cited only the internal import baseline (2026-12-03)

Bryan (5:41pm MT): find the original papers for the 27 claimed bounds that cited only the
import baseline, and drop any that cannot be sourced. Local only.

Result: 20 sourced, 7 dropped.

## Sourced (20): all are quantum Singleton upper bounds

Citation: E. M. Rains, "Nonbinary quantum codes", arXiv:quant-ph/9703048 (1997), Theorem 2.
Verified by downloading the arXiv PDF and reading Theorem 2: for K > 1, K <= alpha^(n-2d+2);
"a pure ((n, 1, d))_alpha satisfies 2d <= n + 2". Checked for each row that the stored value equals
floor((n-k)/2)+1 (k >= 1) or floor(n/2)+1 (k = 0, pure).

| Cell | Bound | Citation | Note |
| --- | --- | --- | --- |
| q3-n2-k0 | d_upper 2 | arXiv:quant-ph/9703048 Thm 2 | pure k=0 case |
| q3-n3-k0 | d_upper 2 | same | pure k=0 |
| q3-n4-k0 | d_upper 3 | same | pure k=0 |
| q3-n5-k0 | d_upper 3 | same | pure k=0 |
| q3-n6-k0 | d_upper 4 | same | pure k=0 |
| q3-n7-k0 | d_upper 4 | same | pure k=0 |
| q3-n9-k0 | d_upper 5 | same | pure k=0 |
| q3-n10-k0 | d_upper 6 | same | pure k=0 |
| q4-n9-k0 | d_upper 5 | same | pure k=0 |
| q4-n9-k1 | d_upper 5 | same | K > 1 case |
| q4-n10-k0 | d_upper 6 | same | pure k=0 |
| q4-n10-k2 | d_upper 5 | same | K > 1 |
| q4-n11-k2 | d_upper 5 | same | K > 1 |
| q4-n11-k3 | d_upper 5 | same | K > 1 |
| q4-n12-k2 | d_upper 6 | same | K > 1 |
| q4-n12-k3 | d_upper 5 | same | K > 1 |
| q4-n12-k4 | d_upper 5 | same | K > 1 |
| q4-n13-k1 | d_upper 7 | same | K > 1 |
| q4-n14-k0 | d_upper 8 | same | pure k=0 |
| q4-n17-k9 | d_upper 5 | same | K > 1 |

## Dropped (7): claimed lower bounds with no verified original paper

| Cell | Dropped claimed bound | What the cell shows now |
| --- | --- | --- |
| q3-n11-k2 | d_lower 4 | open gap: no stand-behind lower bound; claimed d_upper 4 (paper doi:10.5281/zenodo.24603361) |
| q4-n9-k0 | d_lower 5 | exact_certified (certified L2 lower 5, L3 upper 5) |
| q4-n10-k2 | d_lower 4 | certified (L2 lower 4, L3 upper 5) |
| q4-n12-k2 | d_lower 5 | certified (L2 lower 5, L3 upper 6) |
| q4-n12-k4 | d_lower 4 | certified (L2 lower 4, L3 upper 5) |
| q4-n13-k1 | d_lower 6 | certified L2 lower 5 (lengthening), L3 upper 7 |
| q4-n14-k0 | d_lower 7 | open gap: no lower bound; claimed d_upper 8 (Rains) |

Searched without finding a paper that states these exact lower bounds: Looi et al. arXiv:0712.1979
(qutrit wheel-graph table gives an additive ((11, 81, 4))_3, i.e. k = 4, not k = 2; not used because the
parameters differ and the entry is a computer search), Grassl-Roetteler arXiv:1502.05267 (q = 4 QMDS
constructions: [[9, 1, 5]]_4, [[10, 0, 6]]_4, d = 4 families; none gives [[14, 0, 7]]_4, [[13, 1, 6]]_4,
[[12, 4, 4]]_4, [[12, 2, 5]]_4 or [[10, 2, 4]]_4 explicitly), Huber-Grassl arXiv:1907.07733 Table 3
(q = 4 QMDS family lower bounds are d = 4 entries), Ball arXiv:1907.04391. Bryan's own qutrit preprint
(doi:10.5281/zenodo.24603361) says an explicit [[11, 2, 4]]_3 code is recorded in the import baseline,
so it does not itself supply the construction.

Other claimed bounds that had the import baseline next to a paper source: the import entry was removed
and source_type changed from the import label to paper_claim. No cell YAML mentions the import baseline any more.
