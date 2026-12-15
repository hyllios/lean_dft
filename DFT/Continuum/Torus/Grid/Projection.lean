/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Continuum.Torus.Grid.Kinetic

/-! # Normalized Fourier-box projection preserving fermionic symmetry -/

open Filter Topology MeasureTheory ForMathlib UnitAddTorus Finset
open DFT.Continuum.Torus.GroundState QM.ManyBody.Torus.Ring
open scoped Real ComplexConjugate InnerProductSpace ENNReal

namespace DFT.Continuum.Torus.Grid
noncomputable section

variable {N n spin b : ℕ}

variable (v : UnitFermion n spin)

private lemma exchange (s : Fin (n + 1) → Fin (spin + 1))
    (σ : Equiv.Perm (Fin (n + 1))) :
    (fun x ↦ v.val.val (s ∘ σ) (x ∘ σ)) =ᵐ[torusMeasure _]
      fun x ↦ ((Equiv.Perm.sign σ : ℤ) : ℂ) * v.val.val s x := by
  let c : ℂ := (Equiv.Perm.sign σ : ℤ)
  have he : Lp.compMeasurePreserving _ (perm_preserving σ) (v.val.val (s ∘ σ)) =
      c • v.val.val s := v.val.prop.2 s σ
  have hh := Lp.coeFn_compMeasurePreserving (v.val.val (s ∘ σ)) (perm_preserving σ)
  rw [he] at hh
  exact hh.symm.trans (Lp.coeFn_smul c (v.val.val s))

lemma box_exchange (b : ℕ) (s : Fin (n + 1) → Fin (spin + 1))
    (σ : Equiv.Perm (Fin (n + 1))) (x : UnitAddTorus (Fin (n + 1))) :
    boxPolynomial (v.val.val (s ∘ σ)) b (x ∘ σ) =
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * boxPolynomial (v.val.val s) b x := by
  apply boxPolynomial_exchange_of_coeff
  intro k
  let c : ℂ := (Equiv.Perm.sign σ : ℤ)
  rw [← mFourierCoeff_comp_equiv, mFourierCoeff_congr_ae (exchange v s σ) k]
  have he := mFourierCoeff_congr_ae (Lp.coeFn_smul c (v.val.val s)) k
  change mFourierCoeff (c • (v.val.val s : UnitAddTorus _ → ℂ)) k = _
  rw [← he, ← torusBasis_repr, map_smul, lp.coeFn_smul, Pi.smul_apply, torusBasis_repr]
  rfl

/-- Spin-preserving truncation. -/
def cut (b : ℕ) : fermionDomain (n + 1) spin :=
  ⟨fun s ↦ boxWave (v.val.val s) b, mem_fermionDomain_of_repr _
    (fun _ ↦ boxWave_memWs _ _ 1) (fun s ↦ ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ)
      (torusMeasure _) (boxPolynomial (v.val.val s) b)) fun s x σ ↦ box_exchange v b s σ x⟩

def mass (b : ℕ) := ∑ s, ‖(cut v b).val s‖ ^ 2

lemma mass_limit : Tendsto (mass v) atTop (𝓝 1) := by
  conv_rhs => rw [← v.prop]
  exact tendsto_finsetSum univ fun s _ ↦ (boxPolynomial_tendsto (v.val.val s)).norm.pow 2

def scale (b : ℕ) : ℂ := ↑(Real.sqrt (mass v b))⁻¹

lemma scale_limit : Tendsto (scale v) atTop (𝓝 1) := by
  unfold scale
  simpa [Function.comp_def] using
    (Complex.continuous_ofReal.tendsto _).comp
      (((Real.continuous_sqrt.tendsto 1).comp (mass_limit v)).inv₀ (by simp))

private def unitCut (b : ℕ) (hp : 0 < mass v b) : UnitFermion n spin := by
  refine ⟨scale v b • cut v b, ?_⟩
  change ∑ s, ‖scale v b • (cut v b).val s‖ ^ 2 = 1
  simp only [norm_smul, mul_pow, ← mul_sum]
  change ‖scale v b‖ ^ 2 * mass v b = 1
  rw [scale, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hp.le,
    inv_mul_cancel₀ hp.ne']

/-- Use a fixed fallback on meshes too small to keep a nonzero component. -/
def trial (b : ℕ) : UnitFermion n spin :=
  if hp : 0 < mass v b then unitCut v b hp else v

lemma trial_eq : ∀ᶠ b in atTop, ∀ s,
    (trial v b).val.val s = scale v b • boxWave (v.val.val s) b := by
  filter_upwards [(mass_limit v).eventually (lt_mem_nhds zero_lt_one)] with b hb s
  rw [trial, dite_eq_left hb]
  rfl


lemma trial_valid : ∀ᶠ b in atTop, OnGrid b (trial v b) := by
  filter_upwards [trial_eq v] with b hb
  intro s
  rw [hb]
  unfold Band
  apply eq_of_mFourierCoeff_eq
  intro k
  rw [coeff_boxWave]
  split
  · rfl
  rename_i h
  simp only [← torusBasis_repr, map_smul, lp.coeFn_smul, Pi.smul_apply]
  rw [torusBasis_repr, coeff_boxWave, ite_eq_right h, smul_zero]

lemma trial_limit (s) :
    Tendsto (fun b ↦ (trial v b).val.val s) atTop (𝓝 (v.val.val s)) := by
  have hh := (scale_limit v).smul (boxPolynomial_tendsto (v.val.val s))
  rw [one_smul] at hh
  exact hh.congr' ((trial_eq v).mono fun _ hb ↦ (hb s).symm)

lemma gridK_limit : Tendsto (fun b ↦ gridK b (trial v b)) atTop (𝓝 (stateKinetic v)) := by
  rw [kinetic_eq]
  refine tendsto_finsetSum univ fun s _ ↦ ?_
  have h := ((scale_limit v).norm.pow 2).mul
    (kinetic_limit (v.val.val s) (v.val.prop.1 s))
  rw [norm_one, one_pow, one_mul] at h
  apply h.congr'
  filter_upwards [trial_eq v] with b hb
  rw [hb, kinetic, kinetic, mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  have he : mFourierCoeff (scale v b • boxWave (v.val.val s) b) k =
      scale v b * mFourierCoeff (v.val.val s) k := by
    rw [← torusBasis_repr, map_smul, lp.coeFn_smul, Pi.smul_apply, torusBasis_repr,
      coeff_boxWave, ite_eq_left hk]
    rfl
  rw [he, norm_mul, mul_pow]
  ring

end
end DFT.Continuum.Torus.Grid
