#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
dir=${1:-run-$(date +%s)}
(cd rust && cargo build --release --locked -p gyre --example issuer)
python3 issue.py rust/target/release/examples/issuer "$dir"
bash verify.sh "$dir"
