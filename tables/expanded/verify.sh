#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
TMPDIR_BUILD="$(mktemp -d)"
trap 'rm -rf "$TMPDIR_BUILD"' EXIT

WITH_TESTS=0
PASS_ARGS=()
for arg in "$@"; do
    case "$arg" in
        --with-tests)
            WITH_TESTS=1
            ;;
        --metal)
            (cd "$ROOT" && python3 -B -c 'import verify; verify.require_metal_lease()')
            PASS_ARGS+=("$arg")
            ;;
        --checker|--checker=*|--bundle-dir|--bundle-dir=*)
            echo "ERROR: overriding --checker or --bundle-dir is not permitted via verify.sh" >&2
            exit 2
            ;;
        *)
            PASS_ARGS+=("$arg")
            ;;
    esac
done

CXX="${CXX:-c++}"
"$CXX" -O3 -std=c++17 -Wall -Wextra -Werror "$ROOT/distance_checker.cpp" -o "$TMPDIR_BUILD/distance_checker"

if [[ "$WITH_TESTS" -eq 1 ]]; then
    export CERTBOUNDS_NATIVE_CACHE="$TMPDIR_BUILD/native"
    python3 -B "$ROOT/tests/test_tamper.py" --bundle-dir "$ROOT" --checker "$TMPDIR_BUILD/distance_checker"
    python3 -B "$ROOT/tests/test_algebraic_verifier.py"
    CERTBOUNDS_CHECKER="$TMPDIR_BUILD/distance_checker" python3 -B "$ROOT/tests/test_algebraic_verifier_v2.py"
    for suite in test_horizon_propagation test_q16 test_auxiliary test_fixed_lower test_horizon; do
        python3 -B "$ROOT/tests/$suite.py"
    done
fi

if [[ ${#PASS_ARGS[@]} -gt 0 ]]; then
    python3 -B "$ROOT/verify.py" --bundle-dir "$ROOT" --checker "$TMPDIR_BUILD/distance_checker" "${PASS_ARGS[@]}"
else
    python3 -B "$ROOT/verify.py" --bundle-dir "$ROOT" --checker "$TMPDIR_BUILD/distance_checker"
fi
