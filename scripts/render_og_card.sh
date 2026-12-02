#!/usr/bin/env sh
# SPDX-License-Identifier: MIT
# Optional maintainer helper: rasterize site/assets/og-card.svg to 1200x630 PNG.
# Not invoked by ./certify site or CI; commit the resulting PNG alongside the SVG.
set -eu

SCRIPT_DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
REPO_ROOT=$(CDPATH= cd -- "$SCRIPT_DIR/.." && pwd)
SRC="$REPO_ROOT/site/assets/og-card.svg"
DST="$REPO_ROOT/site/assets/og-card.png"
CHROME_MAC="/Applications/Google Chrome.app/Contents/MacOS/Google Chrome"

if command -v rsvg-convert >/dev/null 2>&1; then
    rsvg-convert -w 1200 -h 630 -o "$DST" "$SRC"
    if command -v magick >/dev/null 2>&1; then
        magick "$DST" -strip PNG24:"$DST"
    fi
elif [ -x "$CHROME_MAC" ] && command -v magick >/dev/null 2>&1; then
    TMPDIR_OG=$(mktemp -d)
    trap 'rm -rf "$TMPDIR_OG"' EXIT INT TERM
    SRC_URI=$(python3 -c 'import pathlib, sys; print(pathlib.Path(sys.argv[1]).resolve().as_uri())' "$SRC")
    "$CHROME_MAC" \
        --headless=new --disable-gpu --no-sandbox \
        --user-data-dir="$TMPDIR_OG/profile" \
        --window-size=1200,630 --hide-scrollbars --force-device-scale-factor=2 \
        --screenshot="$TMPDIR_OG/raw.png" "$SRC_URI" 2>/dev/null
    magick "$TMPDIR_OG/raw.png" -resize 1200x630! -strip PNG24:"$DST"
elif command -v magick >/dev/null 2>&1; then
    magick -background none -density 144 "$SRC" -resize 1200x630! -strip PNG24:"$DST"
else
    echo "render_og_card.sh: install rsvg-convert or ImageMagick (magick)" >&2
    exit 1
fi

echo "Wrote $DST (1200x630)"
