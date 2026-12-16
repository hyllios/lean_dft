/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import DFT.Scope.Qubits

/-!
# Affine identities and two-coordinate projections

## Main results

* `constant_pairing_iff` identifies affine identities on the ensemble range.
* `energy_shift` gives the change in energy in these field directions.
* `pauli_disk` and `dimer_ellipse` project the pure and ensemble Bloch ranges.
-/

namespace DFT.Scope
open Matrix RCLike

variable {𝕜 d m : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d] [Fintype m]
    (S : Scope 𝕜 d m)

theorem constant_pairing_iff (a : m → ℝ) (c : ℝ) :
    (∀ ρ ∈ S.Be, ρ ⬝ᵥ a = c) ↔ S.pot a = (c : 𝕜) • 1 := by
  constructor
  · intro h
    have hc (ψ : d → 𝕜) (hψ : ψ ∈ unitVecs) : expv (S.pot a) ψ = c := by
      rw [expv_pot]
      exact h _ (S.Bp_subset_Be ⟨ψ, hψ, rfl⟩)
    ext i j
    have he := (S.isHermitian_pot a).mulVec_eq_of_le
      (fun φ hφ => (hc φ hφ).ge) (single_mem_unitVecs j) (hc _ (single_mem_unitVecs j))
    simpa [Matrix.one_apply, Pi.single_apply, eq_comm] using congrFun he i
  · rintro h _ ⟨Γ,hΓ,rfl⟩
    rw [← trv_pot, h, trv, Matrix.mul_smul, Matrix.mul_one, trace_smul,
      hΓ.2, smul_eq_mul, mul_one, ofReal_re]

theorem energy_shift [Nonempty d] (v a : m → ℝ) {c : ℝ}
    (h : S.pot a = (c : 𝕜) • 1) : S.E (v+a) = S.E v + c := by
  have shift (ψ : d → 𝕜) (hψ : ψ ∈ unitVecs) :
      expv (S.ham (v+a)) ψ = expv (S.ham v) ψ + c := by
    have hp := (S.constant_pairing_iff a c).2 h _ (S.Bp_subset_Be ⟨ψ,hψ,rfl⟩)
    rw [expv_ham, expv_ham, dotProduct_add, hp, add_assoc]
  obtain ⟨ψ,hψ,eψ⟩ := S.exists_isGS v
  obtain ⟨φ,hφ,eφ⟩ := S.exists_isGS (v+a)
  have hi := S.E_le (v+a) hψ
  rw [shift ψ hψ, eψ] at hi
  rw [shift φ hφ] at eφ
  exact le_antisymm hi (by linarith [S.E_le v hφ])

variable {H : Matrix (Fin 2) (Fin 2) ℂ} (hH : H.IsHermitian)

/-- Take either the pure range or the ensemble range of the three Pauli matrices. -/
theorem pauli_disk {K : Set (Fin 3 → ℝ)}
    (hK : K = (blochScope H hH).Bp ∨ K = (blochScope H hH).Be) (x z : ℝ) :
    (∃ r ∈ K, r 0 = x ∧ r 2 = z) ↔ x^2 + z^2 ≤ 1 := by
  rw [blochScope_Bp, blochScope_Be] at hK
  constructor
  · rintro ⟨r, hr, rfl, rfl⟩
    rcases hK with rfl | rfl <;> simp only [Set.mem_ofPred_eq] at hr <;>
      linarith [sq_nonneg (r 1)]
  · intro h
    have hs := Real.sq_sqrt (show 0 ≤ 1 - (x^2 + z^2) by linarith)
    refine ⟨![x, Real.sqrt (1 - (x^2 + z^2)), z], ?_, rfl, rfl⟩
    rcases hK with rfl | rfl <;> simp <;> linarith

theorem dimer_ellipse {K : Set (Fin 3 → ℝ)}
    (hK : K = (blochScope H hH).Bp ∨ K = (blochScope H hH).Be) {t : ℝ}
    (ht : 0 < t) (x u : ℝ) :
    (∃ r ∈ K, r 2 / 2 = x ∧ -t * r 0 = u) ↔ 4*x^2 + (u/t)^2 ≤ 1 := by
  have h := pauli_disk hH hK (-(u/t)) (2*x)
  constructor
  · rintro ⟨r, hr, hx, hu⟩
    have he : r 0 = -(u/t) := by rw [← hu]; field_simp
    linarith [h.mp ⟨r, hr, he, by linarith⟩]
  · intro hle
    obtain ⟨r, hr, he, hz⟩ := h.mpr (by linarith)
    exact ⟨r, hr, by linarith, by rw [he]; field_simp⟩

/-- A field exposing the two states in the double-qubit mixture. -/
noncomputable def qqField : Fin 4 → ℝ := ![0, 0, -Real.sqrt 2, -Real.sqrt 2 / 2]

theorem qq_support : qqScope.E qqField = -3 * Real.sqrt 2 / 2 := by
  obtain ⟨ψ,hψ,hE⟩ := qqScope.exists_isGS qqField
  refine le_antisymm ?_ ?_
  · have h := qqScope.E_le qqField (single_mem_unitVecs 0)
    rw [expv_ham, qqScope_expv_H0, qqScope_densPure] at h
    simp [qqField, qqDens, dotProduct, Fin.sum_univ_four] at h
    unfold qqField
    linarith
  · rw [← hE, expv_ham, qqScope_expv_H0, qqScope_densPure]
    have hn := unit_four_iff.mp hψ
    simp [qqField, qqDens, dotProduct, Fin.sum_univ_four, Complex.normSq_apply] at hn ⊢
    let s := Real.sqrt 2
    have hs : s^2 = 2 := Real.sq_sqrt (by norm_num)
    have hc (x y : ℝ) : 0 ≤ s*x^2 + 4*x*y + 2*s*y^2 := by
      have h := mul_nonneg (show 0 ≤ s from Real.sqrt_nonneg _) (sq_nonneg (x + s*y))
      linarith only [h, congrArg (fun z : ℝ => z * (2*x*y+s*y^2)) hs]
    have hd := mul_nonneg (show 0 ≤ s from Real.sqrt_nonneg _)
      (add_nonneg (sq_nonneg (ψ 3).re) (sq_nonneg (ψ 3).im))
    linarith only [congrArg (fun z : ℝ => s*z) hn, hd, hc (ψ 1).re (ψ 2).re,
      hc (ψ 1).im (ψ 2).im]

theorem qq_Fe_exact : qqScope.Fe ![0, 0, 1/2, 0] = ((-Real.sqrt 2 : ℝ) : EReal) := by
  refine le_antisymm qq_Fe_le ?_
  obtain ⟨Γ,hΓ,hρ,hF⟩ := qqScope.Fe_attained (interior_subset qq_mem_interior)
  have he := qqScope.E_le_trv qqField hΓ
  rw [qq_support, trv_ham, hρ] at he
  simp [qqField, dotProduct, Fin.sum_univ_four] at he
  rw [hF, EReal.coe_le_coe_iff]
  linarith

end DFT.Scope
