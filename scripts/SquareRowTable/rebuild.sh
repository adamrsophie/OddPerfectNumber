#!/usr/bin/env bash
# Untrusted helper script for the OddPerfect Lean library.
# Regenerates the four generated modules OddPerfect/SquareRow<Name>Data.lean (special primes
# 13, 97, 193 and 769) with gen.py and compares them byte for byte with a checkout. gen.py
# computes every table from scratch (root lifting, trial division below 100000, Fermat test
# with base 2), so nothing is read from a stored search result.
# Run: bash rebuild.sh <checkout> <outDir>; outDir must not exist or be empty. Exits nonzero
# on any difference. Every written file stays in outDir.
# Requires: bash and Python 3, standard library only (the recorded run used Python 3.12.14).
# Interpreter: the environment variable PYTHON if set, otherwise python3 from PATH, run in
# isolated mode (-I).
# Deterministic. Running time: ten to twenty minutes.
set -eu
[ $# -eq 2 ] || { echo "usage: rebuild.sh <checkout> <outDir>"; exit 2; }
here=$(cd "$(dirname "$0")" && pwd)
co=$(cd "$1" && pwd)
out=$2
PY=${PYTHON:-python3}
mkdir -p "$out"
[ -z "$(ls -A "$out")" ] || { echo "outDir is not empty"; exit 2; }
"$PY" -I "$here/gen.py" 13 2048 7,19 > "$out/SquareRowThirteenData.lean"
"$PY" -I "$here/gen.py" 97 1024 7 Thirteen > "$out/SquareRowNinetySevenData.lean"
"$PY" -I "$here/gen.py" 193 1024 97 NinetySeven > "$out/SquareRowOneNinetyThreeData.lean"
"$PY" -I "$here/gen.py" 769 1024 5 OneNinetyThree > "$out/SquareRowSevenSixtyNineData.lean"
n=0
for f in "$out"/SquareRow*Data.lean; do
  cmp "$f" "$co/OddPerfect/$(basename "$f")"
  n=$((n + 1))
done
[ "$n" = 4 ] || { echo "expected 4 modules, found $n"; exit 1; }
# no data module of this family in the checkout is left without a regenerated copy
for f in "$co"/OddPerfect/SquareRow*Data.lean; do
  [ -f "$out/$(basename "$f")" ] || { echo "not regenerated: $(basename "$f")"; exit 1; }
done
echo "rebuild OK: 4 modules equal byte for byte"
