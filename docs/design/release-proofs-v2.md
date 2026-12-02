# proofs-v2 Release assets

Tag `proofs-v2` on `Brsanch/certbounds` (`https://github.com/Brsanch/certbounds/releases/tag/proofs-v2`) holds oversized
`class_nonexistence_lrat` proofs that stay outside direct git storage (the 5 MB
direct-git cap). Certificates pin the compressed asset by SHA-256 and
the decompressed LRAT by `lrat_sha256`. CI fetches (`gh` or `curl` fallback),
verifies both digests, decompresses, and runs `cake_lpr` against a
CI-regenerated `graph_state_selfdual_v1` CNF.

| Asset | Compression | Compressed SHA-256 | Decompressed lrat_sha256 | Bound |
| --- | --- | --- | --- | --- |
| q3-n7-d5.lrat.zst | zstd | sha256:98d6a4a093e955a10b9897d95028046ed77b18519036fc1b476d179863c5c371 | sha256:94eb6a19217012bdf6aaf85b04e0ec29f14910e003631fad4279506484c543c1 | no additive stabilizer [[7, 0, 5]]_3; d_upper = 4 |

Local `cake_lpr` time for this proof was about 1.5 s after a 23 s `cadical` solve.
