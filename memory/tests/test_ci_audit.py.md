# memory: tests/test_ci_audit.py

## Purpose
Stdlib `unittest` (pytest-compatible) regression suite covering `scripts/ci/check_hygiene.py` and the audit body of `scripts/ci/AxiomCheck.lean` without requiring the full 1568-module `.lake/build`.

## Invariants & Conventions
- All temporary Lean files and compiled `.olean` artifacts live in `tempfile.TemporaryDirectory` instances and never mutate the working tree.
- `TestCheckHygieneAxioms` tests bare and modified `axiom` declarations (all 8 Lean 4.36 `declModifiers`, single/multiple/nested/multi-line attributes, `... in` prefixes, inline/nested comments, strings containing `/-`/`--`, char literals, guillemets, EOF), non-code exclusions (docstrings, nested comments, `/-/` opening, multiline strings, identifiers starting with `axiom`), duplicate/strict/size checks, `strip_comments`, and the real repository via `HYGIENE_ROOT` CLI with `--strict`.
- `TestAxiomCheckAuditBody` extracts the audit body starting at `open Lean Elab Command`, compiles temporary `ForMathlib.AuditReg`, `module`-system `QM.AuditModSub` → `QM.AuditMod` (transitive private import), `DFT.AuditClean`, and `ExternalSelfTest.Outside`, and asserts exact `{name: axioms}` equality (including `private`, escaped `«_...»`, and `partial def` `._unsafe_rec`) plus a passing clean-only run with `Classical.em`.

## Decisions & Reasons
- Loads `check_hygiene.py` in-process via `importlib` for bulk fixture checks (fast and directly counted in Python coverage) while keeping `subprocess` CLI checks for `HYGIENE_ROOT`, `--strict`, and the live repository.
- Invokes `lean` directly with `LEAN_PATH=<tmp>:<lean --print-libdir>` for standalone `import Lean` tests so unit tests run in seconds even before `lake build ForMathlib QM DFT`.

## Pitfalls
- `AxiomCheck.lean` formats axiom lists as `[a, b]` on one line; keep `FLAGGED_RE` synchronized with its log format.
- Uses `--root=<tmp>` so Lean derives deterministic `_private.<Module>.0.` names independent of the random temp directory path.
