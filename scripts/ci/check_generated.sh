#!/usr/bin/env bash
# Regenerate the Lean certificates in a scratch tree and compare them byte for byte.
# Needs python3 with sympy. Usage: scripts/ci/check_generated.sh [python]
set -euo pipefail
cd "$(dirname "$0")/../.."
PY="${1:-python3}"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

hubbard=DFT/Lattice/Spin/HubbardCertificates.lean
square=DFT/Lattice/Bridge/FrustratedSquareCertificates.lean
mkdir -p "$tmp/scripts/gen" "$tmp/$(dirname "$hubbard")" "$tmp/$(dirname "$square")"
cp scripts/gen/gen_hubbard_sym_lean.py "$tmp/scripts/gen/"
"$PY" "$tmp/scripts/gen/gen_hubbard_sym_lean.py" > /dev/null
"$PY" scripts/gen/gen_frustrated_square_lean.py > "$tmp/$square"

for output in "$hubbard" "$square"; do
  diff -u "$output" "$tmp/$output"
  echo "reproducible: $output"
done
