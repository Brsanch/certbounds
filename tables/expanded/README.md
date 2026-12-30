# Expanded stabilizer code bounds

For each alphabet size `q`, length `n` and logical dimension `k`, the table gives an inclusive interval for the best minimum distance of an additive stabilizer code. Equal endpoints settle that parameter choice.

| Alphabet size | Largest length | Cells per alphabet |
| --- | ---: | ---: |
| 2 | 256 | 33,152 |
| 3, 4, 5 | 160 | 13,040 |
| 7, 8, 9, 11 | 130 | 8,645 |
| 13 | 180 | 16,470 |
| 16, 17, 19, 23, 25, 27, 29, 31, 32 | 100 | 5,150 |

The standalone table covers **169,672** cells, with **47,692** exact. The site's three-way union also uses the atlas and the original certified cells. It has **48,264** exact and **121,408** open. Each union interval uses the greatest lower bound and least upper bound available at that coordinate.

## Full offline replay

Use Python 3.12 with its standard library, Bash and a C++17 compiler. From this directory run

```sh
./verify.sh --with-tests --jobs 4
```

The full calculation is substantial. Individual witnesses can require hundreds of trillions of coefficient checks. The default uses the CPU. On Apple silicon with the Metal toolchain, `--metal` requests the optional accelerator for the Hermitian search only. This option requires an active scheduler GPU lease (a positive GPU slot in the environment variable `RESLOCK_HELD`). Without that scheduler use the default CPU mode. Supply a positive worker count. The seed replay uses the selected number of workers, and the subsequent native checks use up to six. The witness set and the distance threshold are identical in both modes. A missing compiler, timeout, operation limit, inconsistent bound or failed proof stops verification. The verifier creates fresh private build directories. It never accepts archived timing data as a proof.

## Reading a proof

1. `manifest.json` covers all other files in this directory. The verifier checks the complete inventory, regular-file types, size ceiling and digests. Compare the archive to a trusted revision before running its programs.
2. `data/seed_bounds_table.json` is the intermediate 84,842-cell grid. The verifier checks its 2,058 raw witnesses, 5,414 algebraic witnesses, 17,733 upper certificates and 106,306 propagation edges. It independently reconstructs every seed interval.
3. The additional proof inputs live under `horizon/`. The 30 fixed lower shards contain 65,551 records. The other lower batches contain 12,670 constructions and 982 records checked by the distance kernels, including 47 algebraic shift arguments. The structural pass also checks the auxiliary, quaternary, elliptic, Frobenius, trace-quotient, Reed–Solomon and atlas premises. The native pass checks all 31 additional paired-place states.
4. `upper-01.jsonl.gz` and `split-01.jsonl.gz` contain 33,700 direct and 155 dependent upper proofs. The checker derives each claimed endpoint using integers or rational numbers. A split proof must cover all relevant purity cases. Any upper used as a premise comes from a previous proof. The odd-spread argument independently excludes distance 4 at `q7-n51-k45`.
5. `horizon/shadow/` contains the released checker and data from [Shadow packing and quotient hyperplanes for additive quantum stabilizer codes](https://doi.org/10.5281/zenodo.25777483), [version 1.0.0](https://github.com/Brsanch/shadow-quotient-quantum-bounds/tree/9421f316496385272a80f8cb295f789138101d2c). All 82 upper bounds, 459 case checks and 32 attaining matrices are replayed independently. These upper proofs overlap the pack catalogue. Counts of proof records include repeated endpoints.
6. `data/horizon_dag.jsonl.gz` records the retained proof nodes in topological order. Find the coordinate and direction, then follow the parent IDs and the source. IDs can have gaps because superseded nodes without retained descendants are omitted. Sources of the form `file.jsonl.gz#i` refer to one-based decompressed line numbers. The verifier reconstructs the frontier, checks the trace and compares every cell of `data/bounds_table.json`.

The table's summary counts all input records by proof path, including auxiliary proofs. Its propagation count combines seed edges and retained horizon proof nodes. A lower witness carries a distance, a guaranteed purity threshold and a field-linearity flag. All three properties used for a parent must come from one code. In particular, 136 earlier field-linear labels and nine Hermitian labels have been conservatively restricted to additive stabilizers. The weaker family claim preserves the verified distance and purity of each witness. No dependent proof may use the discarded structure.

### Mathematics and scope of trust

A raw stabilizer must have full rank and commute under the trace-symplectic form. The distance search excludes all smaller nontrivial logical operators, and a pure claim also excludes nonzero stabilizer elements below its purity threshold. For a state the distance is the minimum nonzero stabilizer weight. The code uses exact support ranks, enumeration, meet-in-the-middle searches and symmetry reductions. The finite-field checkers validate the hypotheses of the constructions, including divisor, rank, orthogonality and nested-code conditions. The upper checkers verify the signs, column inequalities and strict contradiction of each applicable dual, or a finite counting obstruction.

The seed closure uses lengthening, subcodes, puncturing, shortening, direct sums, symbol splitting, concatenation and generalized concatenation. Upper contrapositives have their own preconditions. The second closure also applies a quantum MDS shortening obstruction where its dimension and purity conditions hold. Both closures enforce alphabet-dependent length limits and reject conflicting endpoints.

Readers rely on the mathematical construction and exclusion theorems, these checkers, Python, the compiler, the operating system and the execution hardware. The replay is a computational verification. Relevant atlas proofs and their field routines are adapted from the [stabilizer distance atlas](https://doi.org/10.5281/zenodo.25509625). See `horizon/checks/ATLAS-LICENSE` and `horizon/shadow/LICENSE` for their respective notices.

## CPU work distribution

The workflow combines three requirements for the same revision.

- `--with-tests --skip-lower` performs the structural replay and the mutation suites. Its result is conditional on both distance passes.
- `--only-lower --shard i/8` checks one of eight exhaustive seed partitions.
- `--native-shard i` checks one of 224 CPU partitions of the 982 additional records and 31 paired states. The matrix runs on ARM64 Linux. Each job has four CPU threads and a 300-minute limit.

For the most expensive symmetry searches the CPU checker assigns each canonical support to one residue class using its indices. All coefficient choices on that support stay together. Shared algebraic checks are repeated. A partial C++ run returns status 6 and a partition-specific marker. The complete verifier accepts only status 0 and the full marker. The scheduling hints in `horizon/data/work.json` set relative weights and partition counts. The planner checks their key set against the actual catalogue, creates every residue for each split record and assigns each task once. All jobs are mandatory. A partial result cannot authorize publication.

The repository builder `scripts/build_expanded_bounds.py` reconstructs the table and trace in a staging directory from the supplied proof inputs. It runs the complete staged verifier and uses a rollback journal before replacing the public derivatives.
