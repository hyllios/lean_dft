/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Duhamel formula for a strongly continuous group of complex linear isometries

## Main results

* `ForMathlib.unitary_duhamel_iff` identifies solutions of the inhomogeneous differential
  equation with its Bochner integral formula. The statement is (statement pending approval).
-/

namespace ForMathlib

open Complex Set Filter Topology MeasureTheory

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

omit [CompleteSpace X] in
private theorem apply_group_deriv (U : ℝ → X ≃ₗᵢ[ℂ] X)
    (hc : Continuous (fun p : ℝ × X => U p.1 p.2)) {f : ℝ → X} {d v : X}
    {s : Set ℝ} {t : ℝ} (hd : HasDerivWithinAt f d s t)
    (hv : HasDerivWithinAt (fun u => U u (f t)) v s t) :
    HasDerivWithinAt (fun u => U u (f u)) (U t d + v) s t := by
  rw [hasDerivWithinAt_iff_tendsto_slope] at hd hv ⊢
  have ht : Tendsto id (𝓝[s \ {t}] t) (𝓝 t) := nhdsWithin_le_nhds
  have h := (hc.tendsto (t, d)).comp (ht.prodMk_nhds hd)
  refine (h.add hv).congr fun u => ?_
  change U u (slope f t u) + slope (fun r => U r (f t)) t u = _
  simp only [slope_def_module]
  have hlin (r : ℝ) (x : X) : U u (r • x) = r • U u x :=
    ((U u).toLinearEquiv.toLinearMap.restrictScalars ℝ).map_smul r x
  rw [hlin, map_sub, ← smul_add]
  congr 1
  abel

private theorem primitive_within {T : ℝ} (hT : 0 ≤ T) {g : ℝ → X}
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

/-- Variation of constants on a closed interval. The generator is specified on the states
of the curve by the derivative of their group orbits. Endpoints have one-sided derivatives. -/
theorem unitary_duhamel_iff (U : ℝ → X ≃ₗᵢ[ℂ] X)
    (hzero : ∀ x, U 0 x = x) (hadd : ∀ s t x, U (s+t) x = U s (U t x))
    (hc : Continuous (fun p : ℝ × X => U p.1 p.2)) {T : ℝ} (hT : 0 ≤ T)
    (x₀ : X) (ψ H F : ℝ → X) (hF : ContinuousOn F (Icc 0 T))
    (hgen : ∀ t ∈ Icc 0 T, ∀ r, HasDerivAt (fun s => U s (ψ t)) (-I • U r (H t)) r) :
    (ψ 0 = x₀ ∧ ∀ t ∈ Icc 0 T, HasDerivWithinAt ψ (-I • (H t + F t)) (Icc 0 T) t) ↔
      ∀ t ∈ Icc 0 T, ψ t = U t x₀ - I • ∫ s in (0 : ℝ)..t, U (t-s) (F s) := by
  let g (s : ℝ) := U (-s) (F s)
  let a (t : ℝ) := x₀ - I • ∫ s in (0 : ℝ)..t, g s
  have hg : ContinuousOn g (Icc 0 T) :=
    hc.comp_continuousOn (continuous_neg.continuousOn.prodMk hF)
  have ha (t : ℝ) : U t (a t) = U t x₀ - I • ∫ s in (0 : ℝ)..t, U (t-s) (F s) := by
    have he : (∫ s in (0 : ℝ)..t, U t (g s)) = U t (∫ s in (0 : ℝ)..t, g s) :=
      (U t).toLinearIsometry.intervalIntegral_comp_comm g
    rw [show U t (a t) = U t x₀ - I • U t (∫ s in (0 : ℝ)..t, g s) by simp [a], ← he]
    simp only [g, ← hadd, sub_eq_add_neg]
  constructor
  · rintro ⟨h0, hd⟩
    let χ (s : ℝ) := U (-s) (ψ s)
    have hneg : Continuous (fun p : ℝ × X => U (-p.1) p.2) :=
      hc.comp (continuous_fst.neg.prodMk continuous_snd)
    have hχ t (ht : t ∈ Icc 0 T) : HasDerivWithinAt χ (-I • g t) (Icc 0 T) t := by
      have hfixed := (hgen t ht (0-t)).comp_const_sub 0 t
      simp only [zero_sub] at hfixed
      have h := apply_group_deriv (fun r => U (-r)) hneg (hd t ht) hfixed.hasDerivWithinAt
      have hlin (z : ℂ) (v : X) : U (-t) (z • v) = z • U (-t) v :=
        (U (-t)).toLinearEquiv.toLinearMap.map_smul z v
      have hcancel : U (-t) (-I • (H t + F t)) + -(-I • U (-t) (H t)) = -I • g t := by
        rw [hlin, map_add, smul_add]
        dsimp only [g]
        abel
      rw [hcancel] at h
      exact h
    intro t ht
    have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
    have hχc : ContinuousOn χ (Icc 0 t) := fun s hs =>
      ((hχ s (hsub hs)).continuousWithinAt).mono hsub
    have hint : IntervalIntegrable (fun s => -I • g s) volume 0 t :=
      ((continuousOn_const.smul hg).mono (by rw [uIcc_of_le ht.1]; exact hsub)).intervalIntegrable
    have he := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1 hχc (fun u hu =>
      ((hχ u (hsub (Ioo_subset_Icc_self hu))).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem (show u ∈ Ico 0 T from ⟨hu.1.le, hu.2.trans_le ht.2⟩))).mono
          Ioi_subset_Ici_self) hint
    rw [intervalIntegral.integral_smul] at he
    have hχ0 : χ 0 = x₀ := by simp [χ, hzero, h0]
    rw [hχ0] at he
    have heq : χ t = a t := by
      calc χ t = (χ t - x₀) + x₀ := by abel
        _ = a t := by rw [← he, neg_smul]; dsimp [a]; abel
    rw [← ha, ← heq]
    simp only [χ, ← hadd, add_neg_cancel, hzero]
  · intro hm
    have hψ t (ht : t ∈ Icc 0 T) : ψ t = U t (a t) := (hm t ht).trans (ha t).symm
    refine ⟨by simpa [hzero] using hm 0 ⟨le_rfl, hT⟩, ?_⟩
    intro t ht
    have hc₀ : a t = U (-t) (ψ t) := by rw [hψ t ht, ← hadd, neg_add_cancel, hzero]
    have hfixed : HasDerivAt (fun s => U s (a t)) (-I • H t) t := by
      have h := (hgen t ht (t-t)).comp_sub_const t t
      simp only [sub_self, hzero] at h
      simpa only [hc₀, ← hadd, sub_eq_add_neg] using h
    have hprim := ((primitive_within hT hg ht).const_smul I).const_sub x₀
    have h := apply_group_deriv U hc hprim hfixed.hasDerivWithinAt
    have hex : U t (-(I • g t)) + -I • H t = -I • (H t + F t) := by
      simp only [g, map_neg, LinearIsometryEquiv.map_smul, ← hadd, add_neg_cancel, hzero,
        smul_add, neg_smul]
      abel
    rw [hex] at h
    exact h.congr hψ (hψ t ht)

end ForMathlib
