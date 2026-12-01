#!/bin/sh
set -eu
cd "$(dirname "$0")"
# Prepare public dependency artifacts in a new checkout.
lake exe cache get
# The last chunks are large; run the sixteen certificate builds sequentially.
for part in 00 01 02 03 04 05 06 07 08 09 10 11 12 13 14 15; do
  lake build "PhaseData$part"
done
lake build
lake env lean Statements.lean
lake env lean ./Audit.lean
lake env lean -s 131072 --run ./KernelReplay.lean
