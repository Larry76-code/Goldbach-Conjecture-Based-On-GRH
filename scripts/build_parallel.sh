#!/usr/bin/env bash
# Parallel build (fast but needs enough RAM: each module loads Mathlib).
set -euo pipefail
cd "$(dirname "$0")/.."
LAKE="${LAKE:-lake}"
$LAKE build 2>&1 | tee build.log
