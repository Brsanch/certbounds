# proofs-v4 Release asset (UPLOADED 2026-12-03)

Bryan approved (2026-12-03, t58u) pushing the `certify-three-table-codes` work and creating the
GitHub release `proofs-v4` with two pinned xz LRAT assets. Release `proofs-v4` was created on commit
69fafa8 and both assets were uploaded. Each downloaded asset's size and compressed SHA-256 match the
table below and its certificate's `distance_unsat.lrat_asset`, and each decompressed LRAT SHA-256
matches the certificate's `lrat_sha256`. `proofs-v1`, `proofs-v2` and `proofs-v3` are not touched.

| Asset | Compression | Size (bytes) | Compressed SHA-256 | Decompressed lrat_sha256 | Cell |
| --- | --- | --- | --- | --- | --- |
| q4-n13-k1-d6.lrat.xz | xz | 6,138,516 | sha256:d6f3e50630e55f57454d777eba2d708c1525eae7a3dee986cd8f72ca7c4d1004 | sha256:29b941fcdc09e50d66b5032b111444974ceff06f3b13d70deff83aa66d5a8bab | q4-n13-k1 (d_lower 6, L2 stabilizer_and_lrat) |
| q4-n14-k0-d7.lrat.xz | xz | 7,757,712 | sha256:1b8b81cdc4f5036652ad526c0546dd32711ca19a7c16f366c0d01ccf1a6c1aee | sha256:8361045647e453ce1658509d0673f734e069cbf4f9517a77979ca4ab3219e60f | q4-n14-k0 (d_lower 7, L2 stabilizer_and_lrat, pure) |

Raw LRAT sizes: 13,439,205 bytes (q4-n13-k1-d6) and 16,529,109 bytes (q4-n14-k0-d7), both over the
5 MB direct-git cap, so they are not stored under `certificates/`.

URLs:
- `https://github.com/Brsanch/certbounds/releases/download/proofs-v4/q4-n13-k1-d6.lrat.xz`
- `https://github.com/Brsanch/certbounds/releases/download/proofs-v4/q4-n14-k0-d7.lrat.xz`

Certificates:
- `certificates/sha256/a9/a907043449800338226fdc3ae462168514c6abea38533dc4907c13129c23f6bc.cert.json` (q4-n13-k1)
- `certificates/sha256/e2/e2f9f05038160b3a82753f5799eedae2eb65e84c2c3f9afd2d337f709f2cc252.cert.json` (q4-n14-k0)

Offline verification: the compressed assets are cached (gitignored) under
`scratch/release-assets/<compressed sha256>`.
