#!/usr/bin/env bash
# Untrusted helper script for the OddPerfect Lean library.
# Regenerates the 20 generated modules OddPerfect/IndexCoreScanData00.lean to 19 with gen.py
# and compares them byte for byte with a checkout. gen.py computes every row from scratch
# (trial division, Pratt certificates, the search for a rejection prime), so nothing is read
# from a stored search result.
# Run: bash rebuild.sh <checkout> <outDir>; outDir must not exist or be empty. Exits nonzero
# on any difference. Every written file stays in outDir.
# Requires: bash and Python 3, standard library only (the recorded run used Python 3.12.14).
# Interpreter: the environment variable PYTHON if set, otherwise python3 from PATH, run in
# isolated mode (-I).
# Deterministic. Running time: about ten seconds.
set -eu
[ $# -eq 2 ] || { echo "usage: rebuild.sh <checkout> <outDir>"; exit 2; }
here=$(cd "$(dirname "$0")" && pwd)
co=$(cd "$1" && pwd)
out=$2
PY=${PYTHON:-python3}
mkdir -p "$out"
[ -z "$(ls -A "$out")" ] || { echo "outDir is not empty"; exit 2; }
"$PY" -I "$here/gen.py" "$out" > "$out/gen.log"
n=0
for f in "$out"/IndexCoreScanData*.lean; do
  cmp "$f" "$co/OddPerfect/$(basename "$f")"
  n=$((n + 1))
done
[ "$n" = 20 ] || { echo "expected 20 modules, found $n"; exit 1; }
# no data module of this family in the checkout is left without a regenerated copy
for f in "$co"/OddPerfect/IndexCoreScanData*.lean; do
  [ -f "$out/$(basename "$f")" ] || { echo "not regenerated: $(basename "$f")"; exit 1; }
done
echo "rebuild OK: 20 modules equal byte for byte"
