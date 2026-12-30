"""The Hermitian lower construction from the mixed second-wave pack."""

from ..checks.verify_w2_track1 import verify_hermitian_fq2_stabilizer


def verify_witness_record(wit):
    result = verify_hermitian_fq2_stabilizer(wit)
    if result["direction"] != "lower":
        raise ValueError("expected a lower construction")
    return dict(result, d=result["value"], parents=[])
