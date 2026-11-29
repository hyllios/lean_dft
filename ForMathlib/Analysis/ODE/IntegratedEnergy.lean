/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import ForMathlib.Analysis.ODE.EnergyBounds

/-!
# Integrated energy and logarithmic growth estimates

## Main results

* `ForMathlib.integrated_energy_bounds` gives a common existence interval for the bounds of
  a family satisfying the same scalar inequalities. The statement is (statement pending approval).
-/

namespace ForMathlib

open Set MeasureTheory Filter Topology

/-- A Riccati bound with dissipation controls the integrated forcing and a second quantity
whose logarithmic derivative is bounded by that forcing. All constants precede the curves. -/
theorem integrated_energy_bounds {T C z : ℝ} (hT : 0 < T) (hC : 1 ≤ C) (hz : 0 ≤ z) :
    ∃ τ ∈ Ioc 0 T, ∃ B ≥ 0, ∀ E E' G J U : ℝ → ℝ,
      E 0 ≤ z → G 0 ≤ z →
      (∀ t ∈ Icc 0 T, 0 ≤ E t ∧ 0 ≤ G t ∧ 0 ≤ J t ∧ 0 ≤ U t) →
      (∀ t ∈ Icc 0 T, HasDerivWithinAt E (E' t) (Icc 0 T) t ∧
        E' t + J t / 2 ≤ C * (1 + E t) ^ 2 ∧ U t ≤ C * ((1 + E t) ^ 2 + J t) ∧
        ∃ d, HasDerivWithinAt (fun u => Real.log (1 + G u)) d (Icc 0 T) t ∧
          d ≤ C * (1 + U t)) →
      IntervalIntegrable J volume 0 T → IntervalIntegrable U volume 0 T →
      (∀ t ∈ Icc 0 τ, E t ≤ B ∧ G t ≤ B) ∧
        (∫ t in (0 : ℝ)..τ, J t) ≤ B ∧ (∫ t in (0 : ℝ)..τ, U t) ≤ B := by
  let τ := min T (riccatiTime (2 * C) (2 * C) z)
  have hCp : 0 < C := by linarith
  have hτ : 0 < τ := lt_min hT (riccatiTime_pos (by positivity) (by positivity) _)
  let P := 2 * max z 1
  let H := C * (1 + P) ^ 2
  let Jb := 2 * (z + H * T)
  let Ub := C * (T * (1 + P) ^ 2 + Jb)
  let Gb := Real.exp (z + C * (T + Ub))
  have hP : 0 ≤ P := by have := le_max_right z 1; dsimp [P]; linarith
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hJb : 0 ≤ Jb := by dsimp [Jb]; positivity
  have hUb : 0 ≤ Ub := by dsimp [Ub]; positivity
  have hGb : 0 ≤ Gb := (Real.exp_pos _).le
  refine ⟨τ, ⟨hτ, min_le_left _ _⟩, P + Gb + Jb + Ub, by positivity, ?_⟩
  intro E E' G J U hE0 hG0 hn hd hJ hU
  have hEc : ContinuousOn E (Icc 0 T) := fun t ht => (hd t ht).1.continuousWithinAt
  have hright {f : ℝ → ℝ} {d t : ℝ} (ht : t ∈ Ico 0 T)
      (h : HasDerivWithinAt f d (Icc 0 T) t) : HasDerivWithinAt f d (Ici t) t :=
    h.mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1))
  have hric := riccati_bound (a := 2*C) (k := 2*C) (by positivity) (by positivity) hEc
    (fun t ht => hright ht (hd t (Ico_subset_Icc_self ht)).1)
    (fun t ht => by
      have h := Ico_subset_Icc_self ht
      have htJ := (hn t h).2.2.1
      nlinarith [(hd t h).2.1, mul_nonneg hCp.le (sq_nonneg (E t - 1))]) hE0
  have hsub : Icc 0 τ ⊆ Icc 0 T := Icc_subset_Icc le_rfl (min_le_left _ _)
  have hEP (t : ℝ) (ht : t ∈ Icc 0 τ) : E t ≤ P :=
    hric t (hsub ht) (ht.2.trans (min_le_right _ _))
  have hR (t : ℝ) (ht : t ∈ Icc 0 τ) : (1+E t)^2 ≤ (1+P)^2 :=
    pow_le_pow_left₀ (by linarith [(hn t (hsub ht)).1]) (by linarith [hEP t ht]) 2
  have bounds (s : ℝ) (hs : s ∈ Icc 0 τ) :
      (∫ t in (0 : ℝ)..s, J t) ≤ Jb ∧ (∫ t in (0 : ℝ)..s, U t) ≤ Ub ∧ G s ≤ Gb := by
    have hst := (hsub hs).2
    have hsτ : Icc 0 s ⊆ Icc 0 τ := Icc_subset_Icc le_rfl hs.2
    have hst' := hsτ.trans hsub
    have hI : uIcc 0 s ⊆ uIcc 0 T := by rwa [uIcc_of_le hs.1, uIcc_of_le hT.le]
    have hj := hJ.mono_set hI
    have hu := hU.mono_set hI
    have hhead {t : ℝ} (ht : t ∈ Ioo 0 s) : t ∈ Ico 0 T := ⟨ht.1.le, ht.2.trans_le hst⟩
    have hφ := (intervalIntegrable_const (a := 0) (b := s) (c := H) (μ := volume)).sub
      (hj.const_mul (1/2))
    have h1 := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hs.1 (hEc.mono hst')
      (fun t ht => (hright (hhead ht) (hd t (hst' (Ioo_subset_Icc_self ht))).1).mono
        Ioi_subset_Ici_self)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mp hφ)
      (fun t ht => by
        have h := (hd t (hst' (Ioo_subset_Icc_self ht))).2.1
        dsimp [H]
        linarith [mul_le_mul_of_nonneg_left (hR t (hsτ (Ioo_subset_Icc_self ht))) hCp.le])
    change E s - E 0 ≤ ∫ t in (0 : ℝ)..s, H - (1/2) * J t at h1
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hj.const_mul _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul] at h1
    simp only [sub_zero, smul_eq_mul] at h1
    have hjb : (∫ t in (0 : ℝ)..s, J t) ≤ Jb := by
      dsimp [Jb]
      linarith [(hn s (hsub hs)).1, mul_le_mul_of_nonneg_right hst hH]
    have hi := ((intervalIntegrable_const (a := 0) (b := s) (c := (1+P)^2)
      (μ := volume)).add hj).const_mul C
    have hb := intervalIntegral.integral_mono_on hs.1 hu hi (fun t ht => by
      exact (hd t (hst' ht)).2.2.1.trans
        (mul_le_mul_of_nonneg_left (add_le_add (hR t (hsτ ht)) le_rfl) hCp.le))
    change _ ≤ ∫ t in (0 : ℝ)..s, C * ((1+P)^2 + J t) at hb
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      intervalIntegrable_const hj, intervalIntegral.integral_const] at hb
    simp only [sub_zero, smul_eq_mul] at hb
    have hub : (∫ t in (0 : ℝ)..s, U t) ≤ Ub :=
      hb.trans (mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_right hst (sq_nonneg _)) hjb) hCp.le)
    refine ⟨hjb, hub, ?_⟩
    let f := fun t => Real.log (1+G t)
    have hg (t : ℝ) (ht : t ∈ Icc 0 T) := (hd t ht).2.2.2
    let d (t : ℝ) := if h : t ∈ Icc 0 T then (hg t h).choose else 0
    have hds (t : ℝ) (ht : t ∈ Icc 0 T) :
        HasDerivWithinAt f (d t) (Icc 0 T) t ∧ d t ≤ C*(1+U t) := by
      simpa only [d, dite_eq_left ht, f] using (hg t ht).choose_spec
    have hfc : ContinuousOn f (Icc 0 T) := fun t ht => (hds t ht).1.continuousWithinAt
    have hint := ((intervalIntegrable_const (a := 0) (b := s) (c := 1) (μ := volume)).add hu)
      |>.const_mul C
    have h3 := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hs.1 (hfc.mono hst')
      (fun t ht => (hright (hhead ht) (hds t (hst' (Ioo_subset_Icc_self ht))).1).mono
        Ioi_subset_Ici_self)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mp hint)
      (fun t ht => (hds t (hst' (Ioo_subset_Icc_self ht))).2)
    change f s - f 0 ≤ ∫ t in (0 : ℝ)..s, C * (1 + U t) at h3
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      intervalIntegrable_const hu, intervalIntegral.integral_const] at h3
    simp only [sub_zero, smul_eq_mul, mul_one] at h3
    have h0 := Real.log_le_sub_one_of_pos (by linarith [(hn 0 ⟨le_rfl,hT.le⟩).2.1] :
      0 < 1 + G 0)
    have hsc := mul_le_mul_of_nonneg_left (add_le_add hst hub) hCp.le
    have hlog : Real.log (1+G s) ≤ z + C * (T + Ub) := by dsimp [f] at h3; linarith
    linarith [show 1 + G s ≤ Gb from Real.le_exp_of_log_le hlog]
  obtain ⟨hjb, hub, _⟩ := bounds τ ⟨hτ.le, le_rfl⟩
  refine ⟨fun t ht => ?_, by linarith, by linarith⟩
  exact ⟨by linarith [hEP t ht], by linarith [(bounds t ht).2.2]⟩

end ForMathlib
