#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
[[ "$(uname -sm)" == "Linux x86_64" ]] || exit 1
out="$PWD/bin/linux-x86_64"
mkdir -p "$out"
lake build jury replay
(cd rust && cargo build --release --locked -p gyre --example process)
cp .lake/build/bin/{jury,replay} rust/target/release/examples/process "$out/"
strip --strip-unneeded "$out"/{jury,replay,process}
tmp=$(mktemp -d "$PWD/.freeze-XXXXXXXX")
trap 'rm -rf -- "$tmp"' EXIT
PYINSTALLER_CONFIG_DIR="$tmp/cache" python3 -m PyInstaller --noconfirm --onefile --noupx \
  --distpath "$out" --workpath "$tmp/build" --specpath "$tmp" --paths "$PWD" \
  --hidden-import issue --hidden-import audit --hidden-import test_bundle --hidden-import test_reports \
  --name helper packaging/helper.py
