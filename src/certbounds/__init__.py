"""CertBounds schema validation, cross-file semantic gate, policy linter, and M2 checkers."""

# SPDX-License-Identifier: MIT

from certbounds.cnf import (
    ENCODER_VERSION,
    TRIVIAL_UNSAT_CNF_BYTES,
    CnfArtifact,
    build_quotient_basis,
    compute_canonical_normalizer_rref,
    generate_distance_cnf,
    scale_onehot,
)
from certbounds.diagnostics import Diagnostic, json_pointer
from certbounds.lrat import (
    CAKE_LPR_COMMIT,
    CAKE_LPR_REPO,
    CAKE_LPR_SOURCE_SHA256,
    CakeLprResult,
    SolveLratResult,
    find_cadical,
    find_cake_lpr,
    solve_cnf_with_cadical,
    verify_certificate_math,
    verify_unsat_with_cake_lpr,
)
from certbounds.policy import (
    VENUE_HASH_SALT,
    check_diagnostic_note,
    extract_html_text,
    hash_venue_phrase,
    lint_html_text,
    lint_record_policy,
    lint_text,
    load_venue_hashes,
)
from certbounds.propagation import (
    PropagationStepCheck,
    load_cells_from_directories,
    validate_propagation_graph,
    validate_single_propagation_step,
)
from certbounds.schemas import SchemaBundle, load_schema_bundle, validate_structured_file
from certbounds.semantics import validate_record_semantics
from certbounds.site import SiteBuildResult, build_site, serve_site
from certbounds.stabilizer import (
    CONWAY_POLYNOMIALS,
    FiniteField,
    HermitianProjector,
    ValidatedStabilizer,
    canonical_modulus_poly,
    default_field_spec,
    factor_prime_power,
    flatten_pauli_row,
    idx_x,
    idx_z,
    validate_logical_witness,
    validate_stabilizer_tableau,
)

__all__ = [
    "CAKE_LPR_COMMIT",
    "CAKE_LPR_REPO",
    "CAKE_LPR_SOURCE_SHA256",
    "CONWAY_POLYNOMIALS",
    "CakeLprResult",
    "CnfArtifact",
    "Diagnostic",
    "ENCODER_VERSION",
    "FiniteField",
    "HermitianProjector",
    "PropagationStepCheck",
    "SchemaBundle",
    "SiteBuildResult",
    "SolveLratResult",
    "TRIVIAL_UNSAT_CNF_BYTES",
    "VENUE_HASH_SALT",
    "ValidatedStabilizer",
    "build_quotient_basis",
    "build_site",
    "canonical_modulus_poly",
    "check_diagnostic_note",
    "compute_canonical_normalizer_rref",
    "default_field_spec",
    "extract_html_text",
    "factor_prime_power",
    "find_cadical",
    "find_cake_lpr",
    "flatten_pauli_row",
    "generate_distance_cnf",
    "hash_venue_phrase",
    "idx_x",
    "idx_z",
    "json_pointer",
    "lint_html_text",
    "lint_record_policy",
    "lint_text",
    "load_cells_from_directories",
    "load_schema_bundle",
    "load_venue_hashes",
    "scale_onehot",
    "serve_site",
    "solve_cnf_with_cadical",
    "validate_logical_witness",
    "validate_propagation_graph",
    "validate_record_semantics",
    "validate_single_propagation_step",
    "validate_stabilizer_tableau",
    "validate_structured_file",
    "verify_certificate_math",
    "verify_unsat_with_cake_lpr",
]

__version__ = "0.2.0"
