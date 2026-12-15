/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Continuum.Torus.GroundState.SpinlessFourier

/-! # Cells of a uniform odd mesh on the configuration torus -/

open Filter Topology MeasureTheory ForMathlib UnitAddTorus Finset
open DFT.Continuum.Torus.GroundState QM.ManyBody.Torus.Ring
open scoped Real ComplexConjugate InnerProductSpace ENNReal

namespace DFT.Continuum.Torus.Grid
noncomputable section

variable {N n spin b : ℕ}

/-- Number of sites for a symmetric frequency box of radius `b`. -/
def sites (b : ℕ) := 2 * b + 1

lemma sites_pos (b : ℕ) : 0 < (sites b : ℝ) := by unfold sites; positivity

theorem sites_tendsto : Tendsto sites atTop atTop :=
  tendsto_atTop_mono (f := id) (fun b ↦ show b ≤ 2 * b + 1 by omega) tendsto_id

/-- Position in a cell, in units of mesh spacing. -/
def offset (b : ℕ) (x : UnitAddCircle) :=
  ((AddCircle.measurableEquivIco 1 0 (sites b • x)).val / sites b : ℝ)

/-- The site at the left endpoint of the cell containing the argument. -/
def node (b : ℕ) (x : UnitAddCircle) : UnitAddCircle := x - (offset b x : UnitAddCircle)

/-- Apply the same mesh in each particle coordinate. -/
def snap (b : ℕ) (x : UnitAddTorus (Fin N)) : UnitAddTorus (Fin N) := node b ∘ x

lemma node_meas (b : ℕ) : Measurable (node b) := by
  have hm : Measurable (offset b) := by
    unfold offset
    exact (measurable_subtype_coe.comp ((AddCircle.measurableEquivIco 1 0).measurable.comp
      (continuous_id.nsmul (sites b)).measurable)).div_const _
  exact measurable_id.sub ((AddCircle.continuous_mk' 1).measurable.comp hm)

lemma snap_meas (b : ℕ) : Measurable (snap (N := N) b) :=
  Measurable.of_eval fun i ↦ (node_meas b).comp (measurable_pi_apply i)

lemma node_grid (b : ℕ) (x : UnitAddCircle) : sites b • node b x = 0 := by
  rw [node, smul_sub, ← AddCircle.coe_nsmul, nsmul_eq_mul, offset,
    mul_div_cancel₀ _ (sites_pos b).ne']
  exact sub_eq_zero.mpr AddCircle.coe_equivIco.symm

lemma node_fixed {x : UnitAddCircle} (hx : sites b • x = 0) : node b x = x := by
  have he : (AddCircle.measurableEquivIco 1 0 0).val = 0 := by
    change (AddCircle.equivIco (1 : ℝ) 0 0).val = 0
    have H : AddCircle.equivIco (1 : ℝ) 0 0 = ⟨0, by simp⟩ :=
      (AddCircle.equivIco (1 : ℝ) 0).eq_symm_apply.mp (by exact (AddCircle.coe_zero _).symm)
    rw [H]
  simp [node, offset, hx, he]

lemma node_limit (x : UnitAddCircle) : Tendsto (fun b ↦ node b x) atTop (𝓝 x) := by
  have ht : Tendsto (fun b ↦ offset b x) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_one_div_atTop_nhds_zero_nat.comp sites_tendsto) ?_ ?_
    · exact fun b ↦ div_nonneg
        (AddCircle.measurableEquivIco 1 0 (sites b • x)).property.1 (sites_pos b).le
    intro b
    exact div_le_div_of_nonneg_right
      (by simpa using (AddCircle.measurableEquivIco 1 0 (sites b • x)).property.2.le)
      (sites_pos b).le
  simpa [node, Function.comp_def] using (tendsto_const_nhds (x := x)).sub
    (((AddCircle.continuous_mk' 1).tendsto 0).comp ht)

lemma snap_limit (x : UnitAddTorus (Fin N)) : Tendsto (fun b ↦ snap b x) atTop (𝓝 x) :=
  tendsto_pi_nhds.mpr fun i ↦ node_limit (x i)

lemma snap_shift (x h : UnitAddTorus (Fin N)) (hh : ∀ i, sites b • h i = 0) :
    snap b (x + h) = snap b x + h := by
  funext i
  simp only [snap, Function.comp_apply, Pi.add_apply, node, offset, smul_add, hh, add_zero]
  abel


/-- Translation by one lattice spacing in a single coordinate. -/
def step (b : ℕ) (j : Fin N) : UnitAddTorus (Fin N) :=
  Pi.single j (↑((sites b : ℝ)⁻¹) : UnitAddCircle)

lemma step_grid (b : ℕ) (j i : Fin N) : sites b • step b j i = 0 := by
  by_cases h : i = j
  · subst i
    rw [step, Pi.single_eq_same, ← AddCircle.coe_nsmul, nsmul_eq_mul,
      mul_inv_cancel₀ (sites_pos b).ne', AddCircle.coe_period]
  simp [step, Pi.single_eq_of_ne h]

lemma character_add (k : Fin N → ℤ) (x y : UnitAddTorus (Fin N)) :
    mFourier k (x + y) = mFourier k x * mFourier k y := by
  simp [mFourier, fourier_apply, smul_add, AddCircle.toCircle_add, prod_mul_distrib]

lemma character_step (k : Fin N → ℤ) (b : ℕ) (j : Fin N) :
    mFourier k (step b j) = fourier (k j) (↑((sites b : ℝ)⁻¹) : UnitAddCircle) := by
  change ∏ i, fourier (k i) (step b j i) = _
  rw [prod_eq_single j]
  · simp [step]
  · intro i _ h
    simp [step, Pi.single_eq_of_ne h, fourier_apply]
  simp

lemma character_norm (k : Fin N → ℤ) (x : UnitAddTorus (Fin N)) : ‖mFourier k x‖ = 1 := by
  change ‖∏ i, fourier (k i) (x i)‖ = 1
  simp [norm_prod, fourier_apply]

lemma distinct {k l : Fin N → ℤ} (hk : k ∈ modes N b) (hl : l ∈ modes N b)
    (hne : k ≠ l) : ∃ j, mFourier k (step b j) ≠ mFourier l (step b j) := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
  refine ⟨j, ?_⟩
  rw [character_step, character_step, fourier_apply, fourier_apply]
  intro e
  have he := AddCircle.injective_toCircle (one_ne_zero : (1 : ℝ) ≠ 0) (Subtype.ext e)
  rw [← AddCircle.coe_zsmul, ← AddCircle.coe_zsmul, ← sub_eq_zero,
    ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at he
  obtain ⟨z, hz⟩ := he
  simp only [zsmul_eq_mul, mul_one, ← div_eq_mul_inv, ← sub_div] at hz
  have he' : z * (sites b : ℤ) = k j - l j := by
    exact_mod_cast (eq_div_iff (sites_pos b).ne').mp hz
  have h₁ := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hk j)
  have h₂ := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hl j)
  have hp : (sites b : ℤ) = 2 * b + 1 := by simp [sites]
  rcases lt_trichotomy z 0 with h | h | h
  · have := mul_le_mul_of_nonneg_right (show z ≤ -1 by omega) (Int.natCast_nonneg (sites b))
    omega
  · subst z
    simp at he'
    omega
  have := mul_le_mul_of_nonneg_right (show 1 ≤ z by omega) (Int.natCast_nonneg (sites b))
  omega

end
end DFT.Continuum.Torus.Grid
