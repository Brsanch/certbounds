# Release proofs-v1 (oversized LRAT assets)

Date: 2026-12-01  
Tag: `proofs-v1` on `Brsanch/certbounds` (`https://github.com/Brsanch/certbounds/releases/tag/proofs-v1`). No Git LFS required.

Oversized trimmed binary LRAT proofs live as zstd-compressed GitHub Release assets, pinned by `sha256` in the corresponding `*.cert.json`. CI regenerates the `qecc-dist-cnf-v1.2` CNF from the certificate tableau, fetches the asset (`gh` or `curl` fallback), verifies the compressed SHA-256 digest, streams decompression with an explicit size cap, checks `lrat_sha256`, and runs `cake_lpr`. A missing asset or hash mismatch fails closed. CNFs are not uploaded; they are a few tens of kilobytes and are rebuilt deterministically.

| Cell | Bound certified | Proof (trimmed binary / zstd) | Local `cake_lpr` |
| --- | --- | --- | --- |
| `q3-n15-k0` | `certified.d_lower = 7` (L2, loopless `graph_state` `witness_2`). `d_upper = 7` stays claimed (`AME(15, 3)` nonexistence uses cube-and-conquer / symmetry-breaking not yet in `graph_state_selfdual_v1`). | 16.7 MiB / 8.8 MiB | 0.68 s |
| `q4-n17-k9` | `certified.d_lower = 5` (L2, unique GRS `fq2_hermitian`). Quantum Singleton `d_upper = 5` stays claimed (no Lean L3 comparator wired yet). | 51.7 MiB / 23.4 MiB | 2.29 s |

Asset URLs are `https://github.com/Brsanch/certbounds/releases/download/proofs-v1/<filename>`. The family-classification claim `thm-3-qmds-classification-q4` remains `literature-cited`; the atomic construction claim `thm-3-grs-17-9-5` records the certified `d_lower`.
