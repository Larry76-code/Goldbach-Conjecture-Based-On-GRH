#!/usr/bin/env bash
# One-command build + verification for GHProof.
set -euo pipefail
cd "$(dirname "$0")/.."
LAKE="${LAKE:-lake}"
PYTHON="${PYTHON:-python3}"
echo "==> lake exe cache get"
$LAKE exe cache get || echo "warning: cache download failed" >&2
bash scripts/build_sequential.sh
echo "==> verify (no sorry / standard axioms only)"
$PYTHON scripts/verify_build.py --log build.log
echo "==> verify Arb certificates"
$PYTHON scripts/verify_certs.py
echo "==> ALL CHECKS PASSED"
