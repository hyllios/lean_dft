/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import DFT.Continuum.Line.GroundState.Box.Picone

/-!
# The equality case of the Picone inequality

If `ψ'' = W ψ`, `ψ > 0` on `(0, 1)`, `ψ` vanishes at the walls with nonzero slopes, and
`∫ (φ'² + W φ²) = 0` for some `φ` in the form domain, then `φ` is a multiple of `ψ` on `(0, 1)`.

On `[a, b] ⊂ (0, 1)`, `∫_a^b (φ'² + W φ²) = F(b) - F(a) + ∫_a^b R` with `F = φ² ψ'/ψ` and
`R = (φ' ψ - φ ψ')² / ψ² ≥ 0`. Along `[a, 1 - a]` the left side minus the boundary terms tends to
`∫₀¹ (φ'² + W φ²) = 0`, so `∫_a^b R = 0` on every interior interval, `R = 0` on `(0, 1)`, and
`(φ/ψ)' = 0` there. The identity and the limit (`picone_interior_eq`, `picone_tendsto`) are in
`DFT.Continuum.Line.GroundState.Box.Picone`.

* `picone_eq`: the equality case.
-/

open DFT.Continuum.General

open QM.Finite

namespace DFT.Continuum.Line.GroundState.Box

open MeasureTheory Set Filter Topology SturmLiouville

/-- **Equality case of the Picone inequality.** If `∫ (φ'² + W φ²) = 0`, then `φ = c ψ` on
`(0, 1)`. -/
theorem picone_eq {W : ℝ → ℝ} (hW : Continuous W) {ψ ψ' : ℝ → ℝ}
    (hψd : ∀ t ∈ Ioo (-1 : ℝ) 2, HasDerivAt ψ (ψ' t) t)
    (hψ'd : ∀ t ∈ Ioo (-1 : ℝ) 2, HasDerivAt ψ' (W t * ψ t) t)
    (hpos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < ψ t) (h0 : ψ 0 = 0) (h1 : ψ 1 = 0)
    (hd0 : 0 < ψ' 0) (hd1 : ψ' 1 < 0) {φ : ℝ → ℝ} (hφ : φ ∈ Dom)
    (heq : ∫ x, (deriv φ x ^ 2 + W x * φ x ^ 2) ∂vol01 = 0) :
    ∃ c : ℝ, ∀ x ∈ Ioo (0 : ℝ) 1, φ x = c * ψ x := by
  have hφd := diff_of_mem hφ
  have hφc := cont_deriv_of_mem hφ
  set R : ℝ → ℝ := fun x => (deriv φ x * ψ x - φ x * ψ' x) ^ 2 / ψ x ^ 2
  have hI2 : ∀ x ∈ Ioo (0 : ℝ) 1, x ∈ Ioo (-1 : ℝ) 2 := fun x hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hRc : ContinuousOn R (Ioo 0 1) := by
    have hψc : ContinuousOn ψ (Ioo 0 1) := fun x hx =>
      (hψd x (hI2 x hx)).continuousAt.continuousWithinAt
    have hψ'c : ContinuousOn ψ' (Ioo 0 1) := fun x hx =>
      (hψ'd x (hI2 x hx)).continuousAt.continuousWithinAt
    refine ContinuousOn.div ?_ (hψc.pow 2) fun x hx => pow_ne_zero 2 (hpos x hx).ne'
    exact ((hφc.continuousOn.mul hψc).sub (hφ.1.continuous.continuousOn.mul hψ'c)).pow 2
  have hR0 : ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ R x := fun x _ => by positivity
  have hT := picone_tendsto hW hψd hψ'd h0 h1 hd0 hd1 hφ
  rw [heq] at hT
  -- `∫_a^b R = 0` on every interior interval
  have hzero : ∀ a b, 0 < a → a ≤ b → b < 1 → ∫ x in a..b, R x = 0 := by
    intro a b ha hab hb
    refine le_antisymm ?_ (intervalIntegral.integral_nonneg hab fun x hx =>
      hR0 x ⟨lt_of_lt_of_le ha hx.1, lt_of_le_of_lt hx.2 hb⟩)
    refine ge_of_tendsto hT ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < min a (1 - b) from lt_min ha (by linarith))]
      with e he
    have he1 : e < a := lt_of_lt_of_le he.2 (min_le_left _ _)
    have he2 : e < 1 - b := lt_of_lt_of_le he.2 (min_le_right _ _)
    have hle : e ≤ 1 - e := by linarith
    have hlt : 1 - e < 1 := by linarith [he.1]
    rw [← picone_interior_eq (a := e) (b := 1 - e) hW hψd hψ'd hpos hφ he.1 hle hlt]
    refine intervalIntegral.integral_mono_interval he1.le hab (by linarith) ?_ ?_
    · refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun x hx => ?_)
      exact hR0 x ⟨lt_trans he.1 hx.1, by linarith [hx.2, he.1]⟩
    · refine ContinuousOn.intervalIntegrable (hRc.mono ?_)
      rw [uIcc_of_le (by linarith)]
      intro x hx; exact ⟨lt_of_lt_of_le he.1 hx.1, by linarith [hx.2, he.1]⟩
  -- so `R = 0` on `(0, 1)`
  have hRz : ∀ x ∈ Ioo (0 : ℝ) 1, R x = 0 := by
    intro x hx
    by_contra hne
    have hRx : 0 < R x := lt_of_le_of_ne (hR0 x hx) (Ne.symm hne)
    have hev : ∀ᶠ y in 𝓝 x, 0 < R y :=
      (hRc.continuousAt (Ioo_mem_nhds hx.1 hx.2)).eventually (lt_mem_nhds hRx)
    have hev2 := hev.and (Ioo_mem_nhds hx.1 hx.2)
    obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.mp hev2
    have hin : ∀ y ∈ Icc (x - η / 2) (x + η / 2), 0 < R y ∧ y ∈ Ioo (0 : ℝ) 1 := fun y hy =>
      hball (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2])
    have ha : 0 < x - η / 2 := (hin _ ⟨le_rfl, by linarith⟩).2.1
    have hb : x + η / 2 < 1 := (hin _ ⟨by linarith, le_rfl⟩).2.2
    have hpos' := intervalIntegral.intervalIntegral_pos_of_pos_on
      (f := R) (a := x - η / 2) (b := x + η / 2)
      (ContinuousOn.intervalIntegrable (hRc.mono (by
        rw [uIcc_of_le (by linarith)]; exact fun y hy => (hin y hy).2)))
      (fun y hy => (hin y (Ioo_subset_Icc_self hy)).1) (by linarith)
    rw [hzero _ _ ha (by linarith) hb] at hpos'
    exact lt_irrefl _ hpos'
  -- hence `(φ/ψ)' = 0` on `(0, 1)`
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun y => φ y / ψ y) ((deriv φ x * ψ x - φ x * ψ' x) / ψ x ^ 2) x :=
    fun x hx => ((hφd x).hasDerivAt.div (hψd x (hI2 x hx)) (hpos x hx).ne')
  have hnum : ∀ x ∈ Ioo (0 : ℝ) 1, deriv φ x * ψ x - φ x * ψ' x = 0 := by
    intro x hx
    have h := hRz x hx
    have hψ2 : ψ x ^ 2 ≠ 0 := pow_ne_zero 2 (hpos x hx).ne'
    simp only [R, div_eq_zero_iff, hψ2, or_false] at h
    exact pow_eq_zero_iff (two_ne_zero) |>.mp h
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨φ (1 / 2) / ψ (1 / 2), fun x hx => ?_⟩
  have := isOpen_Ioo.is_const_of_deriv_eq_zero (𝕜 := ℝ) (f := fun y => φ y / ψ y)
    isPreconnected_Ioo (fun y hy => (hderiv y hy).differentiableAt.differentiableWithinAt)
    (fun y hy => by rw [(hderiv y hy).deriv, hnum y hy, zero_div]; rfl) hx hhalf
  change φ x / ψ x = φ (1 / 2) / ψ (1 / 2) at this
  rw [← this]
  field_simp [(hpos x hx).ne']

end DFT.Continuum.Line.GroundState.Box
