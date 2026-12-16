# memory: scripts/ci/AxiomCheck.lean

## Purpose
Lean 4 axiom-audit entrypoint importing `ForMathlib`, `QM`, and `DFT` and verifying via `collectAxioms` that every declaration owned by a project module (or declared in the current file) depends only on `propext`, `Classical.choice`, and `Quot.sound`. Logs `axiom check OK: <N> declarations use only standard axioms` on success or one deterministic error line per offending constant (`<name> uses non-standard axioms [<a, b>]`).

## Invariants & Conventions
- Module ownership is determined strictly by `env.getModuleIdxFor? n` (`some idx` whose module name has `DFT`, `QM`, or `ForMathlib` as a `Name.isPrefixOf` prefix; `none` for current-file declarations), regardless of declaration namespace.
- Must remain a non-`module` file (no leading `module` header) so Lean loads private declarations of imported `module`-system files via `importAll`.
- Keep `open Lean Elab Command` as a standalone anchor line and keep the `#eval` block below it depending only on `Lean`; `scripts/ci/test_axiom_check.sh` and `tests/test_ci_audit.py` splice or extract starting at that line.
- Calls `(← getEnv).setExporting false` so `getModuleIdxFor?` always reads the private constant-to-module index.
- Sorts `bad` with `Name.lt` and renders each error with `MessageData.ofFormat <| Format.text ...` so long `_private...` names never wrap across lines.

## Decisions & Reasons
- Removed the former `!name.isInternal` filter (Lean 4 Issue #6). In Lean 4.36, `private` declarations are prefixed with `_private.<mod>.0`, so `Name.isInternal` silently skipped unreachable private declarations. Stripping only `_private` via `privateToUserName` would still miss escaped leading-underscore declarations (`«_foo»`) and `partial def` bodies (`._unsafe_rec`), whereas `env.constants` contains only kernel-level constants (not `_closed`/`_boxed` compiler artifacts or transient `#eval` terms), so checking every project-owned constant in `env.constants` closes all of those gaps.
- Filters `ours n` while folding `env.constants` to avoid retaining hundreds of thousands of Mathlib/Physlib names.

## Pitfalls
- Do not add a `module` header to this file; without `importAll`, private declarations in `module`-system project files disappear from `env.constants`.
- `collectAxioms` is called per project constant; for non-`module` imports Lean 4.36 uses precomputed `exportedAxiomsExt` entries, while `module`-private constants are traversed from the loaded `.olean.private` environment.
