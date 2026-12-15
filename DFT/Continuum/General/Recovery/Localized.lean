/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Continuum.General.Recovery.Approximation

/-! # A symmetric square root for a finite localized coupling -/

open MeasureTheory QM.ManyBody.CoordinateScaling
open Set Filter Finset
open scoped Topology

namespace DFT.Continuum.General.Scaling.Recovery
noncomputable section

variable {d : ℕ} {ρ φ : Site d → ℝ}

namespace Localized
variable (L : Localized φ)

lemma mass_nonneg (i : L.t.I) : 0 ≤ L.t.m i :=
  integral_nonneg (L.t.qn i)

private lemma masses (i j : L.t.I) (hb : L.B i j ≠ 0) : 0 < L.t.m i ∧ 0 < L.t.m j := by
  have hp := (L.coupled.nn i j).lt_of_ne hb.symm
  exact ⟨hp.trans_le ((single_le_sum (f := L.B i) (fun k _ ↦ L.coupled.nn i k)
    (mem_univ j)).trans_eq (L.coupled.row i)), hp.trans_le ((single_le_sum
      (f := fun k ↦ L.B k j) (fun k _ ↦ L.coupled.nn k j) (mem_univ i)).trans_eq
        (L.coupled.col j))⟩

/-- Each occupied block is normalized separately. -/
def factor (i j : L.t.I) := Real.sqrt (L.B i j / (L.t.m i * L.t.m j))

lemma factor_sq (i j : L.t.I) :
    L.factor i j ^ 2 = L.B i j / (L.t.m i * L.t.m j) :=
  Real.sq_sqrt (div_nonneg (L.coupled.nn i j)
    (mul_nonneg (L.mass_nonneg i) (L.mass_nonneg j)))

lemma factor_mass (i j : L.t.I) : L.factor i j ^ 2 * (L.t.m i * L.t.m j) = L.B i j := by
  rw [factor_sq]
  by_cases hb : L.B i j = 0
  · simp [hb]
  obtain ⟨hi, hj⟩ := L.masses i j hb
  exact div_mul_cancel₀ _ (mul_pos hi hj).ne'

lemma row_factor (i : L.t.I) (hi : 0 < L.t.m i) :
    ∑ j, L.factor i j ^ 2 * L.t.m j = 1 := by
  apply mul_left_cancel₀ hi.ne'
  rw [mul_sum, mul_one]
  conv_rhs => rw [← L.coupled.row i]
  exact sum_congr rfl fun j _ ↦ by
    rw [mul_left_comm, L.factor_mass]

/-- Amplitude of one ordered pair of windows. -/
def block (i j : L.t.I) (x y : Site d) := L.factor i j * L.t.b i x * L.t.b j y

lemma block_safe {i j : L.t.I} {x y : Site d} (hb : L.block i j x y ≠ 0) :
    2 * L.r < |L.a.f x - L.a.f y| ∧ (radius (x - y))⁻¹ ≤ L.C i j := by
  obtain ⟨h, hy⟩ := mul_ne_zero_iff.mp hb
  obtain ⟨hf, hx⟩ := mul_ne_zero_iff.mp h
  exact L.safe i j x y (fun he ↦ hf (by simp [factor, he])) hx hy

/-- Length of the vector of all blocks, including the zero blocks. -/
def amp (x y : Site d) := length fun ij : L.t.I × L.t.I ↦ L.block ij.1 ij.2 x y

lemma amp_sq (x y : Site d) :
    L.amp x y ^ 2 = ∑ i, ∑ j, L.block i j x y ^ 2 := by
  rw [amp, length_sq, Fintype.sum_prod_type]

lemma amp_symm (x y : Site d) : L.amp x y = L.amp y x := by
  have he : L.amp x y ^ 2 = L.amp y x ^ 2 := by
    rw [amp_sq, amp_sq, sum_comm]
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
    unfold block factor
    rw [L.symm j i, mul_comm (L.t.m j), mul_right_comm]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he

lemma amp_zero {x y : Site d} (h : |L.a.f x - L.a.f y| ≤ 2 * L.r) : L.amp x y = 0 := by
  have hz (i j) : L.block i j x y = 0 := by
    by_contra hb
    exact h.not_gt (L.block_safe hb).1
  apply sq_eq_zero_iff.mp
  simp [amp_sq, hz]

lemma lip_amp (hl : LocallyLipschitz φ) :
    LocallyLipschitz fun z : Config d 2 ↦ L.amp (z 0) (z 1) := by
  have he (k : Fin 2) : LocallyLipschitz fun z : Config d 2 ↦ z k :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ Site d)
      k).lipschitzWith.locallyLipschitz
  have hu (i : L.t.I) : LocallyLipschitz (L.t.b i) := lipMul hl (L.t.lip i)
  apply lipLength (fun ij : L.t.I × L.t.I ↦ fun z : Config d 2 ↦
    L.block ij.1 ij.2 (z 0) (z 1))
  intro ij
  exact lipMul (lipMul (LipschitzWith.const _).locallyLipschitz
    ((hu _).comp (he 0))) ((hu _).comp (he 1))


private lemma section_int (hc : Continuous φ) (hk : HasCompactSupport φ)
    (x : Site d) (i j : L.t.I) : Integrable fun y ↦ L.block i j x y ^ 2 := by
  simp only [block, mul_pow]
  exact (L.t.bi hc hk j).const_mul _

lemma amp_marginal (hc : Continuous φ) (hk : HasCompactSupport φ) (x : Site d) :
    (∫ y, L.amp x y ^ 2) = φ x ^ 2 := by
  simp_rw [amp_sq]
  rw [integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _
    fun j _ ↦ L.section_int hc hk x i j), ← L.t.split x]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ (fun j _ ↦ L.section_int hc hk x i j)]
  by_cases hx : L.t.b i x = 0
  · simp [block, hx]
  have hi : 0 < L.t.m i := by
    rw [L.t.mass hc]
    exact integral_pos_of_integrable_nonneg_ne_zero
      ((hc.mul (L.t.lip i).continuous).pow 2) (L.t.bi hc hk i)
        (fun _ ↦ sq_nonneg _) (pow_ne_zero 2 hx)
  simp only [block, mul_pow, integral_const_mul, ← L.t.mass hc]
  calc
    _ = L.t.b i x ^ 2 * ∑ j, L.factor i j ^ 2 * L.t.m j := by
      rw [mul_sum]
      exact sum_congr rfl fun j _ ↦ by ring
    _ = _ := by rw [L.row_factor i hi, mul_one]

/-- Joint probability contribution of an ordered pair. -/
def term (i j : L.t.I) (z : Config d 2) := L.block i j (z 0) (z 1) ^ 2

lemma term_integral (hc : Continuous φ) (hk : HasCompactSupport φ) (i j : L.t.I) :
    Integrable (L.term i j) ∧ (∫ z, L.term i j z) = L.B i j := by
  let f (z : Site d × Site d) := L.factor i j ^ 2 * (L.t.b i z.1 ^ 2 * L.t.b j z.2 ^ 2)
  have he : L.term i j = f ∘ MeasurableEquiv.finTwoArrow := by
    funext z
    simp [term, block, f, MeasurableEquiv.finTwoArrow_apply, mul_pow, mul_assoc]
  have hp := measurePreserving_finTwoArrow (volume : Measure (Site d))
  rw [he]
  have hi : Integrable f (volume.prod volume) :=
    ((L.t.bi hc hk i).mul_prod (L.t.bi hc hk j)).const_mul _
  refine ⟨(hp.integrable_comp hi.aestronglyMeasurable).2 hi,
    (hp.integral_comp MeasurableEquiv.finTwoArrow.measurableEmbedding f).trans ?_⟩
  unfold f
  rw [integral_const_mul, integral_prod_mul (fun x ↦ L.t.b i x ^ 2) (fun y ↦ L.t.b j y ^ 2),
    ← L.t.mass hc, ← L.t.mass hc, L.factor_mass]

end Localized

end
end DFT.Continuum.General.Scaling.Recovery
