# memory: scripts/ci/test_axiom_check.sh

## Purpose
Self-test of `scripts/ci/AxiomCheck.lean`. Compiles temporary project modules (`ForMathlib.AxiomCheckSelfTest`, `module`-system `QM.AxiomCheckSelfTestMod`, clean `DFT.AxiomCheckSelfTestClean`) and an outside-project module (`ExternalSelfTest.Outside` in namespace `DFT`), runs a clean-only audit check, splices planted public/private violations and clean proofs into a temporary copy of `scripts/ci/AxiomCheck.lean`, and verifies the exact set of flagged declaration names and non-standard axiom lists.

## Invariants & Conventions
- Always runs inside a temporary `mktemp -d` directory passed as `--root="$tmp"` and removed via `trap` on `EXIT`, so private names deterministically start with `_private.SelfTest.0.` and the repository stays untouched.
- Resolves `LEAN_PATH` once via `lake env printenv LEAN_PATH` and prepends `$tmp`; respects `${ELAN_HOME:-$HOME/.elan}` for the pinned toolchain.
- Creates a shallow symlink overlay inside `$tmp` for `.lake/build/lib/lean/{ForMathlib,QM,DFT}.*` and top-level entries of `.lake/build/lib/lean/{ForMathlib,QM,DFT}/` because Lean's `findOLean` caches one search-path root per top-level module prefix (without the overlay, `$tmp/ForMathlib/` shadows `.lake/build/lib/lean/ForMathlib.olean`).
- Fails if exit status is 0 on the planted run, if `axiom check OK` appears, if any unexpected Lean error or duplicate flagged line appears, or if the flagged `{name: axioms}` mapping differs in any entry from `expected`.
- Writes Lean outputs to files in `$tmp` rather than passing large strings via command-line arguments.

## Decisions & Reasons
- Asserts exact `{name: axioms}` equality (14 expected violations covering public `DFT.fakeAxiom`/`DFT.usesFake`/`Matrix.usesSorry_selfTest`, private axiom/dependent/`sorry`, escaped leading-underscore private axiom/dependent, imported regular project module private axiom/dependent/foreign-namespace private axiom, and imported `module`-system private axiom/dependent/implicitly-private dependent) because a count alone can mask swapped or missed declarations.
- Uses `Classical.em` in clean private proofs to confirm all three allowed standard axioms (`propext`, `Classical.choice`, `Quot.sound`) remain accepted, and places `DFT.outside*` in `ExternalSelfTest.Outside` to verify ownership follows module prefix rather than namespace.

## Pitfalls
- Requires `ForMathlib`, `QM`, and `DFT` to be built in `.lake/build` because the spliced `SelfTest.lean` keeps `scripts/ci/AxiomCheck.lean`'s full imports.
- Lean's `AxiomCheck.lean` prints axioms in single brackets `[a, b]` (not `#[a, b]`).
