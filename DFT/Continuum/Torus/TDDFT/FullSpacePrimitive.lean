/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TDDFT.FullHamiltonianEvolution
import ForMathlib.Analysis.ODE.UnitaryDuhamel

/-!
# Strong regularity for a full-space primitive Schrödinger equation

The bounded resolvent smooths the primitive to a strong equation. Commutation
with the unitary group removes the resolvent from its Duhamel formula.
-/

namespace DFT.Continuum.Torus.TDDFT

open Complex Set Filter Topology MeasureTheory
open scoped lp

variable {N D : ℕ}
local notation3 "X" => ℓ²(Fin N → Mom D, ℂ)

private theorem primitive_within {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] {T : ℝ} (hT : 0 ≤ T) {g : ℝ → Y}
    (hg : ContinuousOn g (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun u => ∫ s in (0 : ℝ)..u, g s) (g t) (Icc 0 T) t := by
  let clamp (s : ℝ) := max 0 (min s T)
  have hcl (s : ℝ) : clamp s ∈ Icc 0 T := ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩
  have hid {s : ℝ} (hs : s ∈ Icc 0 T) : clamp s = s := by simp [clamp, hs.1, hs.2]
  have hc : Continuous clamp := continuous_const.max (continuous_id.min continuous_const)
  have hext : Continuous (g ∘ clamp) := hg.comp_continuous hc hcl
  have he (s : ℝ) (hs : s ∈ Icc 0 T) :
      (∫ r in (0 : ℝ)..s, g r) = ∫ r in (0 : ℝ)..s, (g ∘ clamp) r := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hs.1]
    exact fun r hr => congrArg g (hid ⟨hr.1, hr.2.trans hs.2⟩).symm
  have hd := (hext.integral_hasStrictDerivAt 0 t).hasDerivAt.hasDerivWithinAt (s := Icc 0 T)
  rw [Function.comp_apply, hid ht] at hd
  exact hd.congr he (he t ht)

private theorem convolution_continuous {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [CompleteSpace Y] (U : ℝ → Y ≃ₗᵢ[ℂ] Y)
    (hadd : ∀ s t (z : Y), U (s+t) z = U s (U t z))
    (hc : Continuous (fun p : ℝ × Y => U p.1 p.2)) {τ : ℝ} (hτ : 0 ≤ τ)
    (J : ℝ → Y) (hi : IntervalIntegrable J volume 0 τ) :
    ContinuousOn (fun t => ∫ s in (0 : ℝ)..t, U (t-s) (J s)) (Icc 0 τ) := by
  let f := fun s => U (-s) (J s)
  have hm := hc.comp_aestronglyMeasurable
    (continuous_neg.aestronglyMeasurable.prodMk hi.def'.aestronglyMeasurable)
  have hf : IntervalIntegrable f volume 0 τ :=
    hi.mono_fun hm (Eventually.of_forall fun s => ((U (-s)).norm_map _).le)
  have hg : ContinuousOn (fun t => ∫ s in (0 : ℝ)..t, f s) (Icc 0 τ) := by
    simpa only [uIcc_of_le hτ] using intervalIntegral.continuousOn_primitive_interval' hf left_mem_uIcc
  apply (hc.comp_continuousOn (continuousOn_id.prodMk hg)).congr
  intro t _
  simp only [f, sub_eq_add_neg, hadd]
  exact (U t).toLinearIsometry.intervalIntegral_comp_comm _

private theorem movable_integral (R : X →L[ℂ] X) {U : ℝ → X ≃ₗᵢ[ℂ] X}
    (hc : Continuous (fun p : ℝ × X => U p.1 p.2))
    (hu : ∀ t z, U t (R z) = R (U t z)) {τ : ℝ} (t : ℝ) (ht : t ∈ Icc 0 τ)
    {F J : ℝ → X} (hj : IntervalIntegrable J volume 0 τ)
    (h : ∀ᵐ s ∂volume.restrict (Icc 0 τ), R (J s) = F s) :
    R (∫ s in (0 : ℝ)..t, U (t-s) (J s)) = ∫ s in (0 : ℝ)..t, U (t-s) (F s) := by
  have sub : uIcc 0 t ⊆ uIcc 0 τ := by
    rw [uIcc_of_le ht.1, uIcc_of_le (ht.1.trans ht.2)]
    exact Icc_subset_Icc le_rfl ht.2
  have hi := hj.mono_set sub
  have hh := hc.comp_aestronglyMeasurable
    ((show Continuous (fun s : ℝ => t-s) from continuous_const.sub continuous_id).aestronglyMeasurable.prodMk hi.def'.aestronglyMeasurable)
  have hker : IntervalIntegrable (fun s => U (t-s) (J s)) volume 0 t :=
    hi.mono_fun hh (Eventually.of_forall fun s => ((U (t-s)).norm_map _).le)
  rw [← R.intervalIntegral_comp_comm hker]
  apply intervalIntegral.integral_congr_ae_restrict
  rw [uIoc_of_le ht.1]
  have hs : Ioc 0 t ⊆ Icc 0 τ := fun _ h => ⟨h.1.le,h.2.trans ht.2⟩
  filter_upwards [ae_mono (Measure.restrict_mono hs le_rfl) h] with s he
  rw [← hu,he]

set_option maxHeartbeats 900000 in -- Compose the resolvent and the unitary convolution in both graph spaces.
/-- A primitive solution with graph-integrable forcing is strong up to the endpoints,
including for an orbital without an exchange symmetry. -/
theorem full_strong_of_primitive {v : Fn D} {a : ℝ} {R : X →L[ℂ] X}
    {U : ℝ → X ≃ₗᵢ[ℂ] X} (d : FullHamiltonianData v a R U) {τ : ℝ} (hτ : 0 ≤ τ)
    (x₀ : X) (hx₀ : MemHsN 2 x₀) (z₀ : X) (hz₀ : hamK v a x₀ = z₀)
    (x H F J : ℝ → X) (hc : ContinuousOn x (Icc 0 τ)) (hf : ContinuousOn F (Icc 0 τ))
    (hx : ∀ t ∈ Icc 0 τ, MemHsN 2 (x t) ∧ hamAct v 0 (x t) = H t)
    (hi : IntervalIntegrable H volume 0 τ) (hj : IntervalIntegrable J volume 0 τ)
    (hF : ∀ᵐ t ∂volume.restrict (Icc 0 τ), R (J t) = F t)
    (h : ∀ t ∈ Icc 0 τ, x t = x₀ - I • ∫ s in (0 : ℝ)..t, H s + F s) :
    (∀ t ∈ Icc 0 τ, x t = U t x₀ - I • ∫ s in (0 : ℝ)..t, U (t-s) (F s)) ∧
      ContHsN 2 (fun t => (x t : Wf N D)) τ ∧ ContinuousOn H (Icc 0 τ) ∧
      ∀ t ∈ Icc 0 τ, HasDerivWithinAt x (-I • (H t + F t)) (Icc 0 τ) t := by
  let rx := fun t => R (x t)
  let A := fun t => x t - (a : ℂ) • rx t
  let rf := fun t => R (F t)
  have hrc : ContinuousOn rx (Icc 0 τ) := R.continuous.comp_continuousOn hc
  have hAc : ContinuousOn A (Icc 0 τ) := hc.sub (hrc.const_smul (a : ℂ))
  have hrfc : ContinuousOn rf (Icc 0 τ) := R.continuous.comp_continuousOn hf
  have hH (t : ℝ) (ht : t ∈ Icc 0 τ) : R (H t) = A t := by
    have he : hamK v a (x t) = ((H t + (a : ℂ) • x t : X) : Wf N D) := by
      simp only [hamK,(hx t ht).2]; rfl
    have hr := d.unique _ _ (hx t ht).1 he
    rw [map_add, map_smul] at hr
    dsimp only [A,rx]; exact eq_sub_of_add_eq hr
  have h0 : x 0 = x₀ := by simpa using h 0 ⟨le_rfl,hτ⟩
  have hint (t : ℝ) (ht : t ∈ Icc 0 τ) :
      rx t = R x₀ - I • ∫ s in (0 : ℝ)..t, A s + rf s := by
    have sub : uIcc 0 t ⊆ Icc 0 τ := by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc le_rfl ht.2
    have hi' : IntervalIntegrable H volume 0 t := hi.mono_set (by simpa [uIcc_of_le hτ] using sub)
    have hiF : IntervalIntegrable F volume 0 t := (hf.mono sub).intervalIntegrable
    have hh := congrArg R (h t ht)
    rw [map_sub,map_smul,← R.intervalIntegral_comp_comm (hi'.add hiF)] at hh
    apply hh.trans
    congr 2
    exact intervalIntegral.integral_congr fun s hs => by rw [map_add,hH s (sub hs)]
  have hde (t : ℝ) (ht : t ∈ Icc 0 τ) : HasDerivWithinAt rx (-I • (A t + rf t)) (Icc 0 τ) t := by
    have hp := primitive_within hτ (hAc.add hrfc) ht
    have hg := (hp.const_smul I).const_sub (R x₀)
    apply (hg.congr (fun r hr => hint r hr) (hint t ht)).congr_deriv
    simp [add_comm]
  have hrm := (ForMathlib.unitary_duhamel_iff U d.zero d.add d.continuous hτ (R x₀) rx A rf hrfc
    (fun t _ r => d.generator (x t) r)).1 ⟨congrArg R h0,hde⟩
  have hinj : Function.Injective R := by
    intro q z he
    apply lp.ext
    exact (d.inverse q).2.2.symm.trans ((congrArg (fun y : X => hamK v a y) he).trans (d.inverse z).2.2)
  have hm (t : ℝ) (ht : t ∈ Icc 0 τ) :
      x t = U t x₀ - I • ∫ s in (0 : ℝ)..t, U (t-s) (F s) := by
    apply hinj
    rw [map_sub,map_smul,←d.commute]
    have hiF : IntervalIntegrable F volume 0 τ := hf.intervalIntegrable_of_Icc hτ
    rw [movable_integral R d.continuous d.commute t ht hiF (Eventually.of_forall fun _ => rfl)]
    exact hrm t ht
  let z := fun t => U t z₀ - I • ∫ s in (0 : ℝ)..t, U (t-s) (J s)
  have hcz : ContinuousOn z (Icc 0 τ) :=
    (d.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn.sub
      ((convolution_continuous U d.add d.continuous hτ J hj).const_smul I)
  have hR (t : ℝ) (ht : t ∈ Icc 0 τ) : R (z t) = x t := by
    dsimp only [z]
    rw [map_sub,map_smul,←d.commute,d.unique x₀ z₀ hx₀ hz₀,
      movable_integral R d.continuous d.commute t ht hj hF,hm t ht]
  have hcont : ContHsN 2 (fun t => (x t : Wf N D)) τ := by
    refine ⟨fun t ht => (hx t ht).1,fun t ht => ?_⟩
    have hh := ((tendsto_iff_norm_sub_tendsto_zero.mp (hcz t ht)).pow 2).const_mul 4
    simp only [zero_pow two_ne_zero,mul_zero] at hh
    refine squeeze_zero' (Eventually.of_forall fun _ => ne_normHsSqN_nonneg _ _) ?_ hh
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hb := (d.inverse (z s - z t)).2.1
    rw [map_sub,hR s hs,hR t ht] at hb
    exact hb
  have hid (t : ℝ) (ht : t ∈ Icc 0 τ) : z t - (a : ℂ) • x t = H t := by
    have he := (d.inverse (z t)).2.2
    rw [hR t ht,hamK,(hx t ht).2] at he
    apply sub_eq_of_eq_add
    apply lp.ext
    exact he.symm
  have hcH : ContinuousOn H (Icc 0 τ) :=
    (hcz.sub (hc.const_smul (a : ℂ))).congr (fun t ht => (hid t ht).symm)
  have hgen (t : ℝ) (ht : t ∈ Icc 0 τ) (r : ℝ) :
      HasDerivAt (fun s => U s (x t)) (-I • U r (H t)) r := by
    have hg := d.generator (z t) r
    rwa [hR t ht,hid t ht] at hg
  exact ⟨hm,hcont,hcH,((ForMathlib.unitary_duhamel_iff U d.zero d.add d.continuous hτ
    x₀ x H F hf hgen).2 hm).2⟩

end DFT.Continuum.Torus.TDDFT
