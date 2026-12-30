"""Native proof obligations, exhaustive partitioning and optional local Metal acceleration."""

from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
import importlib
import time

from .common import DATA, check_lower, decode, ensure, parse_cell, records
from .construction import LINEAR
from .extra import check_paired_state, logical_records

# Only the six QT extensions use external codes. The structural pass must
# establish these precise premises from the seed archive before using them.
AUX = {
    "q2-n6-k3": (2, True),
    "q2-n8-k3": (3, False),
    "q2-n4-k2": (2, False),
}
KERNELS = {
    "verify_w11_selfdual_k0", "verify_w12_f4_cyclic_mitm", "verify_w14_qt_additive_mitm",
    "verify_rig_oracle_pack", "verify_w17_sym_bz", "exact_stabilizer_v1",
}
SHARDS = 224
MAX_OPS = 600_000_000_000_000


def _premise(key):
    d, linear = AUX[key]
    return dict(d_lo=d, lo_pure_to=d,
                lo_fam="fq_linear_stabilizer" if linear else "additive_stabilizer")


def bind_native(engine, tasks):
    """Link conclusions to the corresponding mandatory native checks.

    This operation alone is conditional. No native verdict is read from disk.
    """
    nodes = {}
    for key, (d, linear) in AUX.items():
        node = engine.lower(*parse_cell(key), d, d, linear)
        ensure(node is not None, f"missing pure QT premise {key}")
        nodes[key] = node.id
    for task in tasks:
        source, row = task.source, task.proof
        if task.paired:
            engine.add_lower(row["q"], row["n"], row["k"], row["d"], row["d"], source=source)
            continue
        name, q, n, k, d, mode, pt, family, parents, batch, cert = row
        ensure(name in KERNELS and batch is None, source)
        ensure(not parents or name == "verify_w14_qt_additive_mitm", "unexpected parent")
        engine.add_lower(q, n, k, d, pt, family in LINEAR, source,
                         parents=[nodes[key] for key in parents])


def check_native(row, *, threads, metal=False, part=None):
    name, q, n, k, d, mode, pt, family, parents, batch, cert = row
    ensure(name in KERNELS and batch is None, "unknown native checker")
    ensure((not metal and part is None) or name == "verify_w17_sym_bz", "partition or backend")
    module = "verify_exact_stabilizer" if name == "exact_stabilizer_v1" else name
    checker = importlib.import_module(".checks." + module, __package__)
    if name == "verify_w17_sym_bz":
        options = dict(threads=threads, max_ops=MAX_OPS, timeout_sec=86400)
        if part is None:
            result = checker.verify_witness(cert, use_gpu=metal, force_cpu=not metal, **options)
        else:
            ensure(not metal, "CPU partition required")
            piece = checker.verify_piece(cert, *part, **options)
            ensure(piece["partial"] == part, "piece ID")
            result = piece["claim"]
        ensure((cert["kind"], cert["id"]) == (result["kind"], result["id"]), "witness ID")
    elif name == "exact_stabilizer_v1":
        result = checker.verify_witness(cert, threads=threads)
    elif name == "verify_rig_oracle_pack":
        result = checker.verify_graph_state_k0_witness(cert)
    elif name == "verify_w14_qt_additive_mitm":
        result = checker.verify_witness_record(cert, threads=threads,
                                               base_cells={key: _premise(key) for key in parents})
    else:
        result = checker.verify_witness_record(cert, threads=threads)
    check_lower(row, result)
    ensure(result["d"] == d and result["pure_to"] == pt, "native distance or purity")
    ensure(result.get("parents", []) == parents, "native parent IDs")
    return result.get("ops")


@dataclass(frozen=True)
class Task:
    source: str
    proof: object
    part: tuple | None = None

    @property
    def paired(self):
        return self.source.startswith("paired.json#")


def catalogue():
    tasks = [Task(src, row) for src, row in records("native")]
    tasks.extend(Task("paired.json#" + key, w) for key, w in logical_records())
    ensure(len(tasks) == len({task.source for task in tasks}) == 1013, "native inventory")
    return tasks


def plan(tasks):
    """Hints affect scheduling only. Enumerate all residues of every split record."""
    hints = decode((DATA / "work.json").read_bytes())
    ensure(set(hints) == {t.source for t in tasks}, "work hint coverage")
    work = []
    for task in tasks:
        cost, pieces = hints[task.source]
        ensure(type(cost) is int and cost > 0, "job weight")
        ensure(type(pieces) is int and 1 <= pieces <= SHARDS, "job partition")
        if pieces > 1:
            row = task.proof
            ensure(not task.paired and row[0] == "verify_w17_sym_bz" and
                   row[-1]["kind"].startswith("hermitian_"), "illegal partition")
            for i in range(pieces):
                work.append(((cost + pieces - 1)//pieces, Task(task.source, row, (i, pieces))))
        else:
            work.append((cost, task))
    bins = [[] for _ in range(SHARDS)]
    loads = [0] * SHARDS
    for cost, task in sorted(work, key=lambda x: -x[0]):
        slot = min(range(SHARDS), key=loads.__getitem__)
        loads[slot] += cost
        bins[slot].append(task)
    ensure(all(bins), "empty shard")
    return bins


def _execute(task, threads, metal):
    start = time.monotonic()
    ops = None
    try:
        if task.paired:
            check_paired_state(task.proof)
        else:
            ops = check_native(task.proof, threads=threads, metal=metal, part=task.part)
    except Exception as exc:
        raise ValueError(f"{task.source} part={task.part}: {exc}") from exc
    elapsed = time.monotonic() - start
    print(f"checked {task.source} part={task.part} ops={ops} seconds={elapsed:.4f}", flush=True)


def verify_native(tasks, jobs, *, metal=False, shard=None):
    ensure(1 <= jobs <= 6, "native thread count")
    bins = plan(tasks)
    if shard is not None:
        ensure(not metal and 1 <= shard <= SHARDS, "invalid native shard")
        for task in bins[shard - 1]:
            _execute(task, jobs, False)
        print(f"PARTIAL native shard {shard}/{SHARDS} complete", flush=True)
        return
    # Unpartitioned local replay never consults any other machine's results.
    # The norm verifier is single-threaded. Overlap it with the distance work.
    def norm_checks():
        for task in tasks:
            if task.paired:
                _execute(task, 1, False)

    with ThreadPoolExecutor(1) as pool:
        if jobs == 1:
            norm_checks()
        future = pool.submit(norm_checks) if jobs > 1 else None
        for task in tasks:
            if task.paired:
                continue
            if future is not None and future.done():
                future.result()
                future = None
            row = task.proof
            gpu = (metal and row[0] == "verify_w17_sym_bz" and
                   row[-1]["kind"].startswith("hermitian_"))
            _execute(task, jobs - int(future is not None), gpu)
        if future is not None:
            future.result()
    print("Full native replay finished, 982 witnesses plus 31 paired states.", flush=True)
