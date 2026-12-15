# memory: scripts/ci/check_axioms.sh

## Purpose
Shell wrapper that prepends the pinned Lean toolchain from `lean-toolchain` (respecting `ELAN_HOME`, defaulting to `$HOME/.elan`), builds `ForMathlib`, `QM`, and `DFT`, executes `scripts/ci/AxiomCheck.lean`, and requires both exit 0 and `axiom check OK` in the output.

## Invariants & Conventions
- Runs from the repository root (resolved via `dirname "$0"`).
- Must stay executable and exit non-zero whenever `lake build` fails, `lean` fails, or the `axiom check OK` banner is absent.

## Decisions & Reasons
- Uses `${ELAN_HOME:-$HOME/.elan}` rather than hardcoding `$HOME/.elan` so environments with relocated elan toolchains select the pinned toolchain binary directly while keeping `$HOME/.elan` and existing `PATH` working.

## Pitfalls
- Keep `out=$(...) || { echo "$out"; exit 1; }` under `set -euo pipefail` so build/audit errors are printed before exiting.
