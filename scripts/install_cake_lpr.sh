#!/usr/bin/env sh
# Build or verify cake_lpr from the pinned upstream commit.
#
# Pin:
#   Repository: https://github.com/tanyongkiam/cake_lpr.git
#   Commit:     033aad53d1733bd4b8ca41cf6f1b5fb5d84f8de2 (tag: cake_lpr/v1.0.0)
#   Checksums:  scripts/cake_lpr.sha256 (verified before compiling)
#
# Usage:
#   scripts/install_cake_lpr.sh [--dest <path>] [--source-dir <path>] [--force-build]
#
# Default destination: <repo>/third_party/cake_lpr/cake_lpr (gitignored).
# Locally, if a verified source checkout exists at "$HOME/src/cake_lpr" at the exact
# pinned commit, it is used without network access; otherwise the pinned commit is
# fetched from GitHub (used on ubuntu-latest CI).

set -eu

SCRIPT_DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
REPO_ROOT=$(CDPATH= cd -- "$SCRIPT_DIR/.." && pwd)
PIN_SHA256_FILE="$SCRIPT_DIR/cake_lpr.sha256"

CAKE_LPR_REPO="https://github.com/tanyongkiam/cake_lpr.git"
CAKE_LPR_COMMIT="033aad53d1733bd4b8ca41cf6f1b5fb5d84f8de2"
DEST_BIN="$REPO_ROOT/third_party/cake_lpr/cake_lpr"
SOURCE_DIR=""
FORCE_BUILD=0

while [ "$#" -gt 0 ]; do
    case "$1" in
        --dest)
            if [ "$#" -lt 2 ]; then
                echo "install_cake_lpr.sh: --dest requires a path argument" >&2
                exit 2
            fi
            DEST_BIN="$2"
            shift 2
            ;;
        --source-dir)
            if [ "$#" -lt 2 ]; then
                echo "install_cake_lpr.sh: --source-dir requires a path argument" >&2
                exit 2
            fi
            SOURCE_DIR="$2"
            shift 2
            ;;
        --force-build)
            FORCE_BUILD=1
            shift 1
            ;;
        *)
            echo "install_cake_lpr.sh: unknown argument: $1" >&2
            exit 2
            ;;
    esac
done

verify_sha256_file() {
    dir="$1"
    if command -v sha256sum >/dev/null 2>&1; then
        (cd -- "$dir" && grep -v '^#' "$PIN_SHA256_FILE" | sha256sum -c -)
    elif command -v shasum >/dev/null 2>&1; then
        (cd -- "$dir" && grep -v '^#' "$PIN_SHA256_FILE" | shasum -a 256 -c -)
    else
        echo "install_cake_lpr.sh: neither sha256sum nor shasum found" >&2
        exit 2
    fi
}

self_test_binary() {
    bin="$1"
    [ -x "$bin" ] || return 1
    tmp_dir="$REPO_ROOT/third_party/cake_lpr/.selftest-$$"
    mkdir -p "$tmp_dir"
    printf 'p cnf 1 2\n1 0\n-1 0\n' > "$tmp_dir/t.cnf"
    printf '3 0 1 2 0\n' > "$tmp_dir/ok.lrat"
    : > "$tmp_dir/empty.lrat"
    ok_out=$("$bin" "$tmp_dir/t.cnf" "$tmp_dir/ok.lrat" 2>"$tmp_dir/ok.err") || { rm -rf "$tmp_dir"; return 1; }
    bad_out=$("$bin" "$tmp_dir/t.cnf" "$tmp_dir/empty.lrat" 2>/dev/null) || bad_out=""
    ok_err=$(cat "$tmp_dir/ok.err")
    rm -rf "$tmp_dir"
    [ "$ok_out" = "s VERIFIED UNSAT" ] && [ -z "$ok_err" ] && [ "$bad_out" != "s VERIFIED UNSAT" ]
}

# Reuse an existing self-tested binary if present and --force-build was not requested.
if [ "$FORCE_BUILD" -eq 0 ] && self_test_binary "$DEST_BIN"; then
    echo "cake_lpr already installed and self-tested at $DEST_BIN"
    exit 0
fi

if [ "$FORCE_BUILD" -eq 0 ] && [ -x "$HOME/.local/bin/cake_lpr" ]; then
    # Verify that the local source checkout matches the exact pin AND self-test the binary.
    if [ -d "$HOME/src/cake_lpr/.git" ]; then
        if LOCAL_COMMIT=$(git -C "$HOME/src/cake_lpr" rev-parse HEAD 2>/dev/null) \
            && [ "$LOCAL_COMMIT" = "$CAKE_LPR_COMMIT" ] \
            && verify_sha256_file "$HOME/src/cake_lpr" >/dev/null 2>&1 \
            && self_test_binary "$HOME/.local/bin/cake_lpr"; then
            mkdir -p "$(dirname -- "$DEST_BIN")"
            cp "$HOME/.local/bin/cake_lpr" "$DEST_BIN"
            chmod +x "$DEST_BIN"
            echo "Reused self-tested local cake_lpr ($CAKE_LPR_COMMIT) -> $DEST_BIN"
            exit 0
        fi
    fi
fi

BUILD_DIR="$REPO_ROOT/third_party/cake_lpr/src"
mkdir -p "$(dirname -- "$DEST_BIN")"

LOCAL_SRC_MATCH=0
if [ -z "$SOURCE_DIR" ] && [ -d "$HOME/src/cake_lpr/.git" ]; then
    if LOCAL_COMMIT=$(git -C "$HOME/src/cake_lpr" rev-parse HEAD 2>/dev/null) \
        && [ "$LOCAL_COMMIT" = "$CAKE_LPR_COMMIT" ]; then
        LOCAL_SRC_MATCH=1
    fi
fi

if [ -n "$SOURCE_DIR" ]; then
    SRC="$SOURCE_DIR"
elif [ "$LOCAL_SRC_MATCH" -eq 1 ]; then
    SRC="$HOME/src/cake_lpr"
else
    rm -rf "$BUILD_DIR"
    mkdir -p "$BUILD_DIR"
    git init "$BUILD_DIR" >/dev/null
    git -C "$BUILD_DIR" remote add origin "$CAKE_LPR_REPO"
    git -C "$BUILD_DIR" fetch --depth 1 origin "$CAKE_LPR_COMMIT"
    git -C "$BUILD_DIR" checkout --detach FETCH_HEAD >/dev/null
    SRC="$BUILD_DIR"
fi

ACTUAL_COMMIT=$(git -C "$SRC" rev-parse HEAD)
if [ "$ACTUAL_COMMIT" != "$CAKE_LPR_COMMIT" ]; then
    echo "install_cake_lpr.sh: commit mismatch: got $ACTUAL_COMMIT, expected $CAKE_LPR_COMMIT" >&2
    exit 1
fi

verify_sha256_file "$SRC"

# Compile in a repo-local build directory so external source checkouts stay untouched.
COMPILE_DIR="$REPO_ROOT/third_party/cake_lpr/build"
rm -rf "$COMPILE_DIR"
mkdir -p "$COMPILE_DIR"
cp "$SRC/Makefile" "$SRC/basis_ffi.c" "$SRC/cake_lpr.S" "$SRC/cake_lpr_arm8.S" "$COMPILE_DIR/"
verify_sha256_file "$COMPILE_DIR"
make -C "$COMPILE_DIR"
cp "$COMPILE_DIR/cake_lpr" "$DEST_BIN"
chmod +x "$DEST_BIN"

if ! self_test_binary "$DEST_BIN"; then
    echo "install_cake_lpr.sh: built binary failed UNSAT self-test" >&2
    exit 1
fi

echo "Built and self-tested cake_lpr ($CAKE_LPR_COMMIT) -> $DEST_BIN"
