/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import ForMathlib.Analysis.ODE.Linear
import ForMathlib.Analysis.ODE.UnitaryDuhamel

/-!
# Bounded perturbations of strongly continuous isometric evolution

## Main results

A globally Lipschitz perturbation admits a continuous mild solution on a prescribed
compact interval in a complex Banach space. The statement is (statement pending approval).
-/

namespace ForMathlib

open Complex Set Filter Topology MeasureTheory
open scoped NNReal
open Metric

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

private theorem perturbation_local {T a b : ℝ} {K : ℝ≥0} {F : ℝ → X → X}
    (hc : ∀ x, ContinuousOn (fun t => F t x) (Icc 0 T))
    (hLip : ∀ t ∈ Icc 0 T, LipschitzWith K (F t)) (hzero : ∀ t ∈ Icc 0 T, F t 0 = 0)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) (hlen : 2 * K * (b - a) ≤ 1) (x : X) :
    ∃ y : ℝ → X, y a = x ∧ ∀ t ∈ Icc a b, HasDerivWithinAt y (F t (y t)) (Icc a b) t := by
  let r : ℝ≥0 := ‖x‖₊ + 1
  have hs : Icc a b ⊆ Icc 0 T := Icc_subset_Icc ha hb
  have hp : IsPicardLindelof F (⟨a, le_rfl, hab⟩ : Icc a b) x r 0 (2*K*r) K := by
    refine ⟨fun t ht => (hLip t (hs ht)).lipschitzOnWith, fun y _ => (hc y).mono hs, ?_, ?_⟩
    · intro t ht y hy
      have h := (hLip t (hs ht)).dist_le_mul y 0
      simp only [hzero t (hs ht), dist_zero_right] at h
      have hr := norm_le_of_mem_closedBall hy
      have hx : ‖x‖ ≤ (r : ℝ) := by simp [r]
      push_cast
      exact h.trans (by nlinarith [mul_le_mul_of_nonneg_left hr K.coe_nonneg,
        mul_le_mul_of_nonneg_left hx K.coe_nonneg])
    · simp only [sub_self, max_eq_left (sub_nonneg.2 hab), NNReal.coe_zero, sub_zero,
        NNReal.coe_mul, NNReal.coe_ofNat]
      nlinarith [mul_le_mul_of_nonneg_right hlen r.coe_nonneg]
  exact hp.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

private theorem perturbation_global {T : ℝ} (hT : 0 ≤ T) {K : ℝ≥0} {F : ℝ → X → X}
    (hc : ∀ x, ContinuousOn (fun t => F t x) (Icc 0 T))
    (hLip : ∀ t ∈ Icc 0 T, LipschitzWith K (F t)) (hzero : ∀ t ∈ Icc 0 T, F t 0 = 0) (x : X) :
    ∃ y : ℝ → X, y 0 = x ∧ ∀ t ∈ Icc 0 T, HasDerivWithinAt y (F t (y t)) (Icc 0 T) t := by
  let h : ℝ := 1 / (2*K+1)
  have hh : 0 < h := by dsimp [h]; positivity
  have hsmall : 2 * K * h ≤ 1 := by
    rw [show 2 * K * h = (2*K) / (2*K+1) by simp [h, div_eq_mul_inv]]
    exact (div_le_one (by positivity)).2 (by linarith)
  let stop (n : ℕ) : ℝ := min T (n*h)
  have hstep (n : ℕ) : ∃ y : ℝ → X, y 0 = x ∧ ∀ t ∈ Icc 0 (stop n),
      HasDerivWithinAt y (F t (y t)) (Icc 0 (stop n)) t := by
    induction n with
    | zero =>
      refine ⟨fun _ => x, rfl, ?_⟩
      simp only [stop, Nat.cast_zero, zero_mul, min_eq_right hT, Icc_self, mem_singleton_iff]
      rintro t rfl
      rw [hasDerivWithinAt_iff_isLittleO, nhdsWithin_singleton, Asymptotics.isLittleO_pure]
      simp
    | succ n ih =>
      obtain ⟨y, hy0, hy⟩ := ih
      have ha : 0 ≤ stop n := le_min hT (by positivity)
      have hab : stop n ≤ stop (n+1) := min_le_min_left T (by push_cast; nlinarith)
      have hlen : stop (n+1) - stop n ≤ h := by
        dsimp [stop]
        push_cast
        rcases le_total T (n*h) with ht | ht
        · rw [min_eq_left ht]
          linarith [min_le_left T (((n : ℝ)+1)*h)]
        · rw [min_eq_right ht]
          nlinarith [min_le_right T (((n : ℝ)+1)*h)]
      obtain ⟨u, hu0, hu⟩ := perturbation_local hc hLip hzero ha hab (min_le_left _ _)
        ((mul_le_mul_of_nonneg_left hlen (by positivity)).trans hsmall) (y (stop n))
      refine ⟨fun t => if t ≤ stop n then y t else u t, by simp [ha, hy0], fun t ht => ?_⟩
      have hg := hasDerivWithinAt_glue (f' := fun t => F t (y t)) (g' := fun t => F t (u t))
        hy hu hu0.symm (by rw [hu0]) ha hab t ht
      convert hg using 1
      split_ifs with htb <;> simp [htb]
  obtain ⟨n, hn⟩ := exists_nat_ge (T / h)
  have he : stop n = T := min_eq_left ((div_le_iff₀ hh).mp hn)
  simpa only [he] using hstep n

set_option maxHeartbeats 800000 in -- Elaborate real derivatives and complex isometry actions.
/-- A uniformly Lipschitz time-dependent perturbation has a global mild evolution on [0,T]. -/
theorem exists_interaction_evolution (U : ℝ → X ≃ₗᵢ[ℂ] X)
    (hzero : ∀ x, U 0 x = x) (hadd : ∀ s t x, U (s + t) x = U s (U t x))
    (hc : Continuous (fun p : ℝ × X => U p.1 p.2)) {T : ℝ} (hT : 0 ≤ T)
    (B : ℝ → X → X) (hB : ContinuousOn (fun p : ℝ × X => B p.1 p.2) (Icc 0 T ×ˢ univ))
    {K : ℝ≥0} (hLip : ∀ t ∈ Icc 0 T, LipschitzWith K (B t))
    (hB0 : ∀ t ∈ Icc 0 T, B t 0 = 0) (z₀ : X) :
    ∃ z : ℝ → X, z 0 = z₀ ∧ ContinuousOn z (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, z t = U t z₀ - I • ∫ s in (0 : ℝ)..t, U (t - s) (B s (z s)) := by
  let G (t : ℝ) (x : X) := U (-t) (B t (U t x))
  let F (t : ℝ) (x : X) := -I • G t x
  have hG : ContinuousOn (fun p : ℝ × X => G p.1 p.2) (Icc 0 T ×ˢ univ) := by
    apply hc.comp_continuousOn (f := fun p : ℝ × X => (-p.1, B p.1 (U p.1 p.2)))
    refine continuous_fst.neg.continuousOn.prodMk
      (hB.comp (f := fun p : ℝ × X => (p.1, U p.1 p.2)) ?_ ?_)
    · exact (continuous_fst.prodMk hc).continuousOn
    · exact fun p hp => ⟨hp.1, mem_univ _⟩
  have hfixed (x : X) : ContinuousOn (fun t => F t x) (Icc 0 T) := by
    apply continuousOn_const.smul
    exact hG.comp (continuous_id.prodMk continuous_const).continuousOn (fun t ht => ⟨ht, trivial⟩)
  have hlip t (ht : t ∈ Icc 0 T) : LipschitzWith K (F t) := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    have h := (hLip t ht).dist_le_mul (U t u) (U t v)
    rw [dist_eq_norm, dist_eq_norm] at h ⊢
    change ‖-I • G t u - -I • G t v‖ ≤ _
    rw [← smul_sub, norm_smul, norm_neg, Complex.norm_I, one_mul]
    simpa only [G, ← map_sub, LinearIsometryEquiv.norm_map] using h
  have hF0 t (ht : t ∈ Icc 0 T) : F t 0 = 0 := by simp [F, G, hB0 t ht]
  obtain ⟨y, hy, hd⟩ := perturbation_global hT hfixed hlip hF0 z₀
  have hyc : ContinuousOn y (Icc 0 T) := fun t ht => (hd t ht).continuousWithinAt
  let g (s : ℝ) := G s (y s)
  have hgc : ContinuousOn g (Icc 0 T) :=
    hG.comp (continuousOn_id.prodMk hyc) (fun t ht => ⟨ht, trivial⟩)
  let V (_ : ℝ) := LinearIsometryEquiv.refl ℂ X
  have hm := (unitary_duhamel_iff V (fun _ => rfl) (fun _ _ _ => rfl) continuous_snd
    hT z₀ y (fun _ => 0) g hgc (fun t _ r => by simpa [V] using hasDerivAt_const r (y t))).1
    ⟨hy, fun t ht => by simpa [F, g] using hd t ht⟩
  refine ⟨fun t => U t (y t), by simp [hy, hzero], hc.comp_continuousOn
    (continuousOn_id.prodMk hyc), fun t ht => ?_⟩
  have h := congrArg (U t) (hm t ht)
  change U t (y t) = U t (z₀ - I • ∫ s in (0 : ℝ)..t, g s) at h
  have he : (∫ s in (0 : ℝ)..t, U t (g s)) = U t (∫ s in (0 : ℝ)..t, g s) :=
    (U t).toLinearIsometry.intervalIntegral_comp_comm g
  dsimp only
  rw [h, map_sub, LinearIsometryEquiv.map_smul, ← he]
  simp only [g, G, ← hadd, sub_eq_add_neg]

end ForMathlib
