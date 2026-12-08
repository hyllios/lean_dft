import Lean
import Mathlib.Combinatorics.SimpleGraph.Basic
import QM.ManyBody.Lattice.Hubbard
import QM.ManyBody.Lattice.LiebAttractive
import QM.ManyBody.Lattice.HubbardParticleHole

/-!
# Unit tests (lean_dft#5, K1 milestones 1, 2, 3a)

Covers:
1. Environment and axiom audit for all SPEC §2–§5 declarations in `QM.ManyBody`, including
   `phDn_mulVec_single` (held-out coverage).
2. Edge cases: `n = 0` (vacuum), `n = M` (full filling), non-bipartite connected graph (`K_3`)
   with nonzero site potentials (SPEC D3), and non-symmetric `t` for H4 conservation laws.
3. Partial particle–hole action on explicit basis vectors (`phDn_mulVec_single`) and half-filled
   sector mapping `(a, M - a) ↦ (a, a)` for both even and odd `M` (SPEC D2).
4. Bridge sanity check: conjugating repulsive `hubbardHamPH t U` (`U > 0`, bipartite `t`) by
   `phDn A` yields an attractive `hubbardHam` (shifted by a constant) to which L1 applies.
-/

open QM.ManyBody Matrix
open scoped ComplexOrder

/-! ### 1. Environment and standard-axiom audit -/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let expected : List Name := [
    -- §2 definitions
    `QM.ManyBody.hubbardHam,
    `QM.ManyBody.hubbardHamPH,
    `QM.ManyBody.numUp,
    `QM.ManyBody.numDn,
    `QM.ManyBody.spinPlus,
    `QM.ManyBody.spinMinus,
    `QM.ManyBody.spinZ,
    `QM.ManyBody.spinSq,
    `QM.ManyBody.numSector,
    `QM.ManyBody.upDnSector,
    `QM.ManyBody.IsGroundEnergyOn,
    `QM.ManyBody.eigenspaceOn,
    `QM.ManyBody.coeffMat,
    `QM.ManyBody.sublatticeSign,
    `QM.ManyBody.phDn,
    -- H1–H5
    `QM.ManyBody.hubbardHam_isHermitian,
    `QM.ManyBody.hubbardHamPH_isHermitian,
    `QM.ManyBody.hubbardHam_const,
    `QM.ManyBody.hubbardHamPH_eq,
    `QM.ManyBody.numTot_eq_numUp_add_numDn,
    `QM.ManyBody.spinZ_isHermitian,
    `QM.ManyBody.spinMinus_eq_conjTranspose,
    `QM.ManyBody.spinPlus_mul_spinMinus_sub,
    `QM.ManyBody.spinSq_eq,
    `QM.ManyBody.hubbardHam_commute_numUp,
    `QM.ManyBody.hubbardHam_commute_numDn,
    `QM.ManyBody.hubbardHam_commute_spinPlus,
    `QM.ManyBody.hubbardHam_commute_spinMinus,
    `QM.ManyBody.hubbardHam_commute_spinSq,
    `QM.ManyBody.mem_numSector_iff,
    `QM.ManyBody.mem_upDnSector_iff,
    -- L1–L4
    `QM.ManyBody.hubbard_attractive_posDef,
    `QM.ManyBody.hubbard_attractive_unique_upDnSector,
    `QM.ManyBody.hubbard_attractive_unique,
    `QM.ManyBody.hubbardDimer_attractive,
    `QM.ManyBody.hubbardPath3_attractive,
    -- P1–P4
    `QM.ManyBody.phDn_mul_conjTranspose,
    `QM.ManyBody.phDn_mulVec_single,
    `QM.ManyBody.phDn_ann_upM,
    `QM.ManyBody.phDn_ann_dnM,
    `QM.ManyBody.phDn_numUp,
    `QM.ManyBody.phDn_numDn,
    `QM.ManyBody.phDn_spinPlus,
    `QM.ManyBody.phDn_spinOneBody,
    `QM.ManyBody.phDn_hubbardHamPH,
    `QM.ManyBody.phDn_mem_upDnSector_iff
  ]
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  for n in expected do
    unless env.contains n do
      throwError "expected declaration missing from environment: {n}"
    let axs ← liftCoreM <| collectAxioms n
    for ax in axs do
      unless allowed.contains ax do
        throwError "declaration {n} depends on forbidden axiom {ax}"

/-! ### 2. Non-symmetric hopping conservation laws (H4) -/

example : Commute (hubbardHam !![(1 : ℝ), 2; -3, 4] ![5, -7]) spinPlus :=
  hubbardHam_commute_spinPlus _ _

example : Commute (hubbardHam !![(1 : ℝ), 2; -3, 4] ![5, -7]) spinMinus :=
  hubbardHam_commute_spinMinus _ _

example : Commute (hubbardHam !![(1 : ℝ), 2; -3, 4] ![5, -7]) spinSq :=
  hubbardHam_commute_spinSq _ _

/-! ### 3. Edge cases for Lieb's attractive theorem (L1–L3) -/

/-- Non-bipartite connected graph `K_3` with nonzero diagonal site potentials and arbitrary
even filling `2n` (`n = 0, 1, 2, 3`), testing SPEC D3. -/
example {n : ℕ} (hn : n ≤ 3) :
    ∃ E : ℝ, IsGroundEnergyOn (hubbardHam !![(2 : ℝ), -1, 3; -1, -5, 2; 3, 2, 1] ![-1, -4, -2])
        (numSector (3 + 3) (2 * n)) E ∧
      Module.finrank ℂ (eigenspaceOn
        (hubbardHam !![(2 : ℝ), -1, 3; -1, -5, 2; 3, 2, 1] ![-1, -4, -2])
        (numSector (3 + 3) (2 * n)) E) = 1 ∧
      ∀ Ψ ∈ eigenspaceOn (hubbardHam !![(2 : ℝ), -1, 3; -1, -5, 2; 3, 2, 1] ![-1, -4, -2])
        (numSector (3 + 3) (2 * n)) E, toFockCLM spinSq Ψ = 0 := by
  have ht : (!![(2 : ℝ), -1, 3; -1, -5, 2; 3, 2, 1]).IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hG : (⊤ : SimpleGraph (Fin 3)).Connected := SimpleGraph.connected_top
  have hGt : ∀ x y : Fin 3, (⊤ : SimpleGraph (Fin 3)).Adj x y →
      (!![(2 : ℝ), -1, 3; -1, -5, 2; 3, 2, 1]) x y ≠ 0 := by
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp at hxy ⊢
  have hU : ∀ x : Fin 3, (![(-1 : ℝ), -4, -2]) x < 0 := by
    intro x; fin_cases x <;> norm_num
  exact hubbard_attractive_unique (M := 3) ht hG hGt hU hn

/-- Vacuum (`n = 0`) and full filling (`n = 2`) on the attractive dimer satisfy L1 (`PosDef`). -/
example :
    ∃ (E : ℝ) (Ψ : Fock (2 + 2)),
      IsGroundEnergyOn (hubbardHam !![0, -1; -1, 0] fun _ => -4) (upDnSector 2 0 0) E ∧
      eigenspaceOn (hubbardHam !![0, -1; -1, 0] fun _ => -4) (upDnSector 2 0 0) E =
        Submodule.span ℂ {Ψ} ∧
      (coeffMat 0 Ψ).PosDef := by
  have ht : (!![(0 : ℝ), -1; -1, 0]).IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hGt : ∀ x y : Fin 2, (SimpleGraph.pathGraph 2).Adj x y →
      (!![(0 : ℝ), -1; -1, 0]) x y ≠ 0 := by
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp [SimpleGraph.pathGraph_adj] at hxy ⊢
  exact hubbard_attractive_posDef (M := 2) ht (SimpleGraph.connected_pathGraph_add_one 1) hGt
    (fun _ => by norm_num) (n := 0) (by decide)

example :
    ∃ (E : ℝ) (Ψ : Fock (2 + 2)),
      IsGroundEnergyOn (hubbardHam !![0, -1; -1, 0] fun _ => -4) (upDnSector 2 2 2) E ∧
      eigenspaceOn (hubbardHam !![0, -1; -1, 0] fun _ => -4) (upDnSector 2 2 2) E =
        Submodule.span ℂ {Ψ} ∧
      (coeffMat 2 Ψ).PosDef := by
  have ht : (!![(0 : ℝ), -1; -1, 0]).IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hGt : ∀ x y : Fin 2, (SimpleGraph.pathGraph 2).Adj x y →
      (!![(0 : ℝ), -1; -1, 0]) x y ≠ 0 := by
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp [SimpleGraph.pathGraph_adj] at hxy ⊢
  exact hubbard_attractive_posDef (M := 2) ht (SimpleGraph.connected_pathGraph_add_one 1) hGt
    (fun _ => by norm_num) (n := 2) (by decide)

/-! ### 4. Partial particle–hole action on basis vectors and half-filled sectors (P1, P3, P4) -/

/-- Explicit check of `phDn_mulVec_single` (exercising the held-out signature). -/
example {M : ℕ} (A u v : Finset (Fin M)) :
    phDn A *ᵥ Pi.single (spinConf u v) 1 =
      (∏ x ∈ vᶜ, (-1) ^ (x : ℕ) * sublatticeSign A x) • Pi.single (spinConf u vᶜ) 1 :=
  phDn_mulVec_single A u v

/-- On `M = 2` with `A = {0}`, `phDn A` maps `|{0}↑ ∪ ∅↓⟩` to `|{0}↑ ∪ {0, 1}↓⟩` with sign `+1`
since `(-1)^0 * 1 * (-1)^1 * (-1) = 1`. -/
example :
    phDn ({0} : Finset (Fin 2)) *ᵥ Pi.single (spinConf {0} ∅) 1 =
      Pi.single (spinConf {0} Finset.univ) 1 := by
  rw [phDn_mulVec_single, Finset.compl_empty]
  have hprod : ∏ x ∈ (Finset.univ : Finset (Fin 2)),
      ((-1 : ℂ) ^ (x : ℕ) * sublatticeSign ({0} : Finset (Fin 2)) x) = 1 := by
    rw [Fin.prod_univ_two]
    simp [sublatticeSign]
  rw [hprod, one_smul]

/-- Half-filled sector `(a, M - a)` maps bijectively to `(a, a)` for odd `M = 3` (SPEC D2). -/
example (A : Finset (Fin 3)) (a : ℕ) (ha : a ≤ 3) (Ψ : Fock (3 + 3)) :
    toFockCLM (phDn A) Ψ ∈ upDnSector 3 a a ↔ Ψ ∈ upDnSector 3 a (3 - a) := by
  have h := phDn_mem_upDnSector_iff A (a := a) (b := 3 - a) (by omega) (Ψ := Ψ)
  rwa [Nat.sub_sub_self ha] at h

/-- Bridge check (SPEC §5 & §7): conjugating repulsive `hubbardHamPH t U` (`U > 0`, bipartite `t`)
by `phDn A` gives an attractive `hubbardHam` (shifted by a constant) whose `(a, a)` sector has a
unique positive-definite ground state. -/
example {M : ℕ} {t : Matrix (Fin M) (Fin M) ℝ} (ht : t.IsSymm)
    {G : SimpleGraph (Fin M)} (hG : G.Connected) (hGt : ∀ x y, G.Adj x y → t x y ≠ 0)
    (A : Finset (Fin M)) (hbip : ∀ x y, t x y ≠ 0 → (x ∈ A ↔ y ∉ A))
    {U : Fin M → ℝ} (hU : ∀ x, 0 < U x) {a : ℕ} (ha : a ≤ M) :
    phDn A * hubbardHamPH t U * (phDn A)ᴴ =
      hubbardHam (t - diagonal fun x => (-U) x / 2) (-U) +
        (((∑ x, (-U) x) / 4 : ℝ) : ℂ) • 1 ∧
    ∃ (E : ℝ) (Ψ : Fock (M + M)),
      IsGroundEnergyOn (hubbardHam (t - diagonal fun x => (-U) x / 2) (-U)) (upDnSector M a a) E ∧
      eigenspaceOn (hubbardHam (t - diagonal fun x => (-U) x / 2) (-U)) (upDnSector M a a) E =
        Submodule.span ℂ {Ψ} ∧
      (coeffMat a Ψ).PosDef := by
  constructor
  · rw [phDn_hubbardHamPH A ht hbip U, hubbardHamPH_eq]
  · have ht' : (t - diagonal fun x => (-U) x / 2).IsSymm := ht.sub (isSymm_diagonal _)
    have hGt' : ∀ x y, G.Adj x y → (t - diagonal fun x => (-U) x / 2) x y ≠ 0 := by
      intro x y hxy
      have hne : x ≠ y := G.ne_of_adj hxy
      simp [Matrix.sub_apply, Matrix.diagonal_apply_ne _ hne, hGt x y hxy]
    exact hubbard_attractive_posDef ht' hG hGt' (fun x => neg_lt_zero.mpr (hU x)) ha
