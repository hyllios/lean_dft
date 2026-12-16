import ForMathlib
import QM
import DFT

/-!
# Axiom audit

Every declaration *defined in a module of this repository* (module name starting with `DFT`, `QM` or `ForMathlib`,
whatever its namespace)—including `private` declarations, `module`-private declarations, and internal kernel
constants—may depend only on `propext`, `Classical.choice` and `Quot.sound`.
A `sorry` shows up as `sorryAx` and fails the audit. Declarations in the file being checked are included too.

Keep this file outside the Lean `module` system (no leading `module` header) so Lean loads private declarations
of imported `module` files via `importAll`.

Run via `scripts/ci/check_axioms.sh`; `scripts/ci/test_axiom_check.sh` checks that the audit itself works.
-/

open Lean Elab Command

#eval show CommandElabM Unit from do
  let env := (← getEnv).setExporting false
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let ourRoots : List Name := [`DFT, `QM, `ForMathlib]
  let ours (n : Name) : Bool :=
    match env.getModuleIdxFor? n with
    | some idx => ourRoots.any (·.isPrefixOf env.header.moduleNames[idx.toNat]!)
    | none => true   -- declared in the current file
  let names := env.constants.fold (init := (#[] : Array Name)) fun acc n _ =>
    if ours n then acc.push n else acc
  let mut bad : Array (Name × Array Name) := #[]
  for name in names do
    let axs ← liftCoreM <| collectAxioms name
    let extra := axs.filter (fun a => !allowed.contains a)
    if !extra.isEmpty then
      bad := bad.push (name, extra)
  if bad.isEmpty then
    logInfo m!"axiom check OK: {names.size} declarations use only standard axioms"
  else
    for (n, axs) in bad.qsort (fun a b => Name.lt a.1 b.1) do
      let rendered := ", ".intercalate (axs.toList.map toString)
      logError <| MessageData.ofFormat <| Format.text s!"{n} uses non-standard axioms [{rendered}]"
