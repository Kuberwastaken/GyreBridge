#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sed 's/^\\newpage$/<div class="break"><\/div>/' PAPER.md | pandoc --template=paper.html -f markdown -s -t html5 | python3 -m weasyprint -s paper.css - GyreBridge.pdf
