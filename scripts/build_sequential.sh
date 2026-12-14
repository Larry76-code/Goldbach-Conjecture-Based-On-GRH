#!/usr/bin/env bash
# Sequential build of the GHProof library.
#
# Building the modules one at a time keeps peak RAM around 4-5 GB (each module
# imports Mathlib).  Use scripts/build_parallel.sh on machines with plenty of RAM.
set -euo pipefail
cd "$(dirname "$0")/.."
LAKE="${LAKE:-lake}"

: > build.log
for m in GHProof.Ladder GHProof.E1E6 GHProof.FiniteCore GHProof.BlockIdentity GHProof.Newton GHProof.Compression GHProof.CycleClasses GHProof.PositiveSublemmas GHProof.CrossMap GHProof.Reduction GHProof.Statement GHProof.PairedExplicit GHProof.WeilIdentity GHProof.PSD GHProof.W1Sufficiency GHProof.W1Spec; do
  echo "==> build $m"
  if ! $LAKE build "$m" 2>&1 | tee -a build.log; then
    echo "FAILED: $m" >&2
    exit 1
  fi
done
echo "==> build GHProof (library root)"
if ! $LAKE build GHProof 2>&1 | tee -a build.log; then
  echo "FAILED: GHProof" >&2
  exit 1
fi
echo "==> build complete"
