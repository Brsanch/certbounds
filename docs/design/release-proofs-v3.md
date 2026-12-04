# proofs-v3 Release asset (UPLOADED 2026-12-03)

Bryan approved (2026-12-03, t44u) hosting the [[12, 6, 4]]_4 LRAT proof as a pinned GitHub Release
asset, and said push (t46u). Release `proofs-v3` was created on commit a6da342 and the asset was
uploaded. The downloaded asset's SHA-256 matches the compressed digest below, and its URL matches
the certificate. `proofs-v1` and `proofs-v2` were not touched.

| Asset | Compression | Size (bytes) | Compressed SHA-256 | Decompressed lrat_sha256 | Cell |
| --- | --- | --- | --- | --- | --- |
| q4-n12-k6-d4.lrat.xz | xz -9 | 1,610,200 | sha256:4255e77bdd5d12cdf6e5c74f8890ad4eb76516c4ad134bf2e8a165546db46703 | sha256:93f2f7c036e0b1c86bb95613588f7a1efdae7c355ea466583b32c129b061675b | q4-n12-k6 (d_lower 4, L2 stabilizer_and_lrat, fq2_hermitian) |

Raw LRAT size: 7,031,477 bytes (over the 5 MB direct-git cap), so it is no longer stored under
`certificates/`; a local backup copy is kept outside the repository.
URL: `https://github.com/Brsanch/certbounds/releases/download/proofs-v3/q4-n12-k6-d4.lrat.xz`

Certificate: `certificates/sha256/79/7903acc23044b17f77d10e1e5bcd387be35d78d5aafb162f16f074bf33de9ce7.cert.json`
(the old id `50ab0491...` changed because adding `distance_unsat.lrat_asset` changes the JCS hash;
`cells/q=04/n=0012/k=0006.yaml` now references the new id).

Offline verification: the compressed asset is cached (gitignored) at
`scratch/release-assets/4255e77bdd5d12cdf6e5c74f8890ad4eb76516c4ad134bf2e8a165546db46703`.
`./certify verify cells/q=04/n=0012/k=0006.yaml` passes with cake_lpr using that cache.

