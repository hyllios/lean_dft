# memory: scripts/ci/check_hygiene.py

## Purpose
Static source hygiene checker for `ForMathlib/`, `QM/`, and `DFT/` (or `HYGIENE_ROOT`). Enforces forbidden constructs (`sorry`, `native_decide`, `implemented_by`, `unsafe`, bare and modified `axiom` declarations, `admit`) and cross-file duplicate non-private declaration names; in `--strict` mode also enforces justified `set_option maxHeartbeats`, `/-!` module docstrings, `≤ 1000` lines per file, and `≤ 40` direct `.lean` files per folder. Exposes `scan_lean_line`, `strip_comments`, `has_axiom_decl`, `check_root`, and `main`.

## Invariants & Conventions
- `scan_lean_line(line, block_depth, in_string)` tracks nested Lean block-comment depth (`/-`, `/--`, `/-!` increment; `-/` decrements), skips `--` line comments outside strings, masks `"..."` (including multiline and `\"`/`\\` escapes) to `""`, masks `«...»` to `«»`, and masks char literals (`'a'`, `'\''`, `'"'`) only when not preceded by an identifier character (preserving primes like `x'`).
- Closing a top-level block comment emits a single `' '` so inline comments such as `private/-c-/axiom` remain separate tokens.
- `DECL_MODIFIERS` mirrors Lean 4.36's `declModifiers` parser: `private`, `public`, `protected`, `meta`, `noncomputable`, `unsafe`, `partial`, `nonrec`.
- `has_axiom_decl(code, attr_depth)` recognizes `axiom` (not followed by an identifier character) after zero or more balanced (and possibly multi-line) `@[...]` attributes and `DECL_MODIFIERS`, either at line start or immediately after a standalone `in` keyword (not preceded by an identifier char or `.`).
- `strip_comments(line, in_block)` preserves the 2-argument `(code, block_depth)` compatibility signature (accepting `bool` or `int`).
- CLI exit code, `HYGIENE_ROOT`, `--strict`, and summary line format are unchanged; only `if __name__ == '__main__':` calls `sys.exit(main())` so tests can import the module directly.

## Decisions & Reasons
- Replacing the boolean `in_block` with a nesting counter and masking string/guillemet/char literals prevents both false negatives (e.g., `def s := "/-"` swallowing subsequent `private axiom` lines, or `private/-x-/axiom`) and false positives (e.g., `axiom` after a nested `/- ... -/` inside a docstring, inside multiline strings, or inside `«axiom»`).
- Only walks the three subdirectories `ForMathlib`, `QM`, `DFT` (not root `ForMathlib.lean`/`QM.lean`/`DFT.lean`, which have no module docstrings and are checked by `mk_all` and `AxiomCheck.lean`).

## Pitfalls
- Lean's `/-/` inside an open block comment opens a nested comment (it does not close on `-/`); advancing by 2 after matching `/-` enforces this.
- Do not treat every `'` as a character literal because Lean identifiers frequently contain primes (`x'`, `a'`).
