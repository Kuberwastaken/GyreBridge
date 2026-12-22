#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
bash verify.sh
python3 test_bundle.py
python3 test_reports.py
python3 audit.py conflict/members conflict/issuer.raw 1 conflict/report.bin
.lake/build/bin/jury conflict/members conflict/issuer.raw 1 audit conflict/report.bin
