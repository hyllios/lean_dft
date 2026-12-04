/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.Schrodinger.Molecular

/-!
# The variational ground-state energy (H1)

Stage H1 of `docs/proposals/hvz-ground-state-2026-12.md`. For a quantum system with an essentially
self-adjoint, bounded-below Hamiltonian, `formEnergy Q` is the infimum of `Re⟨ψ, H̄ψ⟩` over unit
vectors in the domain of the closure. For the molecule with `N` electrons, nuclei at `R` with
charges
`Z`, in atomic units, this is `molEnergy N R Z = E_N` (no symmetry constraint).

## Main results

* `molecule`, `formEnergy`, `molEnergy`.
* `formEnergy_mul_le`: `E ‖ψ‖² ≤ Re⟨ψ, H̄ψ⟩` on the domain.
* `exists_form_lt`: near-minimisers exist.
-/

open QuantumMechanics QuantumMechanics.SpaceDQuantumSystem

open MeasureTheory Filter Topology Constants

namespace QM.Schrodinger.HVZ

variable {d : ℕ}

/-- The molecule with `N` electrons and nuclei of charges `Z k` at `R k`, in atomic units
(`m = ℏ²`). -/
noncomputable def molecule (N : ℕ) {K : ℕ} (R : Fin K → EuclideanSpace ℝ (Fin 3)) (Z : Fin K → ℝ) :
    SpaceDQuantumSystem (N * 3) where
  m := (ℏ : ℝ) ^ 2
  hm := by have := ℏ_pos; positivity
  potential := molecularPotential R (fun (_ : Fin N) k => -Z k) (fun _ _ => (1 : ℝ))

/-- The values `Re⟨ψ, H̄ψ⟩` of the quadratic form on unit vectors of the domain of the closure. -/
def _root_.QuantumMechanics.SpaceDQuantumSystem.formValues (Q : SpaceDQuantumSystem d) : Set ℝ :=
  {e | ∃ ψ : Q.hamiltonianOperator.closure.domain, ‖(ψ : Q.HS)‖ = 1 ∧
    e = (inner ℂ (ψ : Q.HS) (Q.hamiltonianOperator.closure ψ)).re}

/-- **The variational ground-state energy** `inf {Re⟨ψ, H̄ψ⟩ : ‖ψ‖ = 1}`
(blueprint `def:form-energy`). -/
noncomputable def _root_.QuantumMechanics.SpaceDQuantumSystem.formEnergy (Q : SpaceDQuantumSystem d) : ℝ := sInf Q.formValues

/-- `E_N` for the molecule with `N` electrons (no symmetry constraint). -/
noncomputable def molEnergy (N : ℕ) {K : ℕ} (R : Fin K → EuclideanSpace ℝ (Fin 3))
    (Z : Fin K → ℝ) : ℝ :=
  (molecule N R Z).formEnergy

section General

variable (Q : SpaceDQuantumSystem d)

lemma _root_.QuantumMechanics.SpaceDQuantumSystem.form_smul (ψ : Q.hamiltonianOperator.closure.domain) (c : ℂ) :
    (inner ℂ ((c • ψ : Q.hamiltonianOperator.closure.domain) : Q.HS)
      (Q.hamiltonianOperator.closure (c • ψ))).re =
      ‖c‖ ^ 2 * (inner ℂ (ψ : Q.HS) (Q.hamiltonianOperator.closure ψ)).re := by
  rw [LinearPMap.map_smul]
  simp only [Submodule.coe_smul, inner_smul_left, inner_smul_right, ← mul_assoc]
  rw [Complex.mul_conj, Complex.re_ofReal_mul, Complex.normSq_eq_norm_sq]

/-- A dense submodule of a space with a nonzero vector has a unit vector. -/
lemma _root_.QuantumMechanics.SpaceDQuantumSystem.exists_unit_of_dense {S : Submodule ℂ Q.HS} (hS : Dense (S : Set Q.HS)) {v : Q.HS}
    (hv : v ≠ 0) : ∃ ψ : S, ‖(ψ : Q.HS)‖ = 1 := by
  have hv0 : 0 < ‖v‖ := norm_pos_iff.mpr hv
  obtain ⟨w, hwS, hw⟩ := hS.exists_mem_open (Metric.isOpen_ball (x := v) (ε := ‖v‖))
    ⟨v, Metric.mem_ball_self hv0⟩
  have hw0 : w ≠ 0 := by
    rintro rfl
    simp at hw
  refine ⟨(‖w‖⁻¹ : ℂ) • ⟨w, hwS⟩, ?_⟩
  simp only [Submodule.coe_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_norm]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0)

variable {Q}

lemma formValues_nonempty (hD : Dense (Q.hamiltonianOperator.domain : Set Q.HS)) {v : Q.HS}
    (hv : v ≠ 0) :
    Q.formValues.Nonempty := by
  have hD' : Dense (Q.hamiltonianOperator.closure.domain : Set Q.HS) :=
    hD.mono (LinearPMap.le_closure _).1
  obtain ⟨ψ, hψ⟩ := Q.exists_unit_of_dense hD' hv
  exact ⟨_, ψ, hψ, rfl⟩

lemma formValues_bddBelow {C : ℝ} (hC : ∀ ψ : Q.hamiltonianOperator.closure.domain,
    -C * ‖(ψ : Q.HS)‖ ^ 2 ≤ (inner ℂ (ψ : Q.HS) (Q.hamiltonianOperator.closure ψ)).re) :
    BddBelow Q.formValues := by
  refine ⟨-C, ?_⟩
  rintro e ⟨ψ, hψ, rfl⟩
  have := hC ψ
  rwa [hψ, one_pow, mul_one] at this

/-- **`E ‖ψ‖² ≤ Re⟨ψ, H̄ψ⟩`** on the domain of the closure. -/
theorem formEnergy_mul_le (hb : BddBelow Q.formValues) (ψ : Q.hamiltonianOperator.closure.domain) :
    Q.formEnergy * ‖(ψ : Q.HS)‖ ^ 2 ≤
      (inner ℂ (ψ : Q.HS) (Q.hamiltonianOperator.closure ψ)).re := by
  by_cases h0 : (ψ : Q.HS) = 0
  · have hψ : ψ = 0 := Subtype.ext h0
    subst hψ
    simp
  set r := ‖(ψ : Q.HS)‖
  have hr : 0 < r := norm_pos_iff.mpr h0
  set φ : Q.hamiltonianOperator.closure.domain := ((r⁻¹ : ℝ) : ℂ) • ψ
  have hφ : ‖(φ : Q.HS)‖ = 1 := by
    simp only [φ, Submodule.coe_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_inv, abs_of_pos hr]
    exact inv_mul_cancel₀ hr.ne'
  have hle := csInf_le hb ⟨φ, hφ, rfl⟩
  rw [form_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos hr] at hle
  change Q.formEnergy ≤ _ at hle
  have hr2 : 0 < r ^ 2 := by positivity
  calc Q.formEnergy * r ^ 2 ≤ (r⁻¹ ^ 2 * (inner ℂ (ψ : Q.HS)
        (Q.hamiltonianOperator.closure ψ)).re) * r ^ 2 := mul_le_mul_of_nonneg_right hle hr2.le
    _ = _ := by field_simp

/-- **Near-minimisers exist.** -/
theorem exists_form_lt (hne : Q.formValues.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : Q.hamiltonianOperator.closure.domain, ‖(ψ : Q.HS)‖ = 1 ∧
      (inner ℂ (ψ : Q.HS) (Q.hamiltonianOperator.closure ψ)).re < Q.formEnergy + ε := by
  obtain ⟨e, ⟨ψ, hψ, rfl⟩, he⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right _ hε)
  exact ⟨ψ, hψ, he⟩

end General

end QM.Schrodinger.HVZ
