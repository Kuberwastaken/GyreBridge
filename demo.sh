#!/usr/bin/env bash
set -euo pipefail
base=$PWD
dir=${1:-run-$(date +%s)}
[[ "$dir" = /* ]] || dir="$base/$dir"
artifact=()
if [[ $# -gt 1 ]]; then artifact=("$(realpath "$2")"); fi
cd "$(dirname "$0")"
if [[ -e "$dir" || -L "$dir" ]]; then echo "Output exists" >&2; exit 1; fi
stage=$(mktemp -d "$(dirname "$dir")/.gyre.XXXXXXXX")
trap 'rm -rf -- "$stage"' EXIT
lake build jury
(cd rust && cargo build --release --locked -p gyre --example process)
timeout 120 python3 issue.py rust/target/release/examples/process "$stage/public" "${artifact[@]}"
bash verify.sh "$stage/public"
mv -Tn -- "$stage/public" "$dir"
test ! -e "$stage/public"
printf 'Verified bundle saved to %s\n' "$dir"
