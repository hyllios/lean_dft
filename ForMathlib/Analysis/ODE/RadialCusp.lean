/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp

/-!
# The radial cusp condition

Kato's cusp condition in its one-dimensional form. Let `u` be continuous at `0` and `C²` on
`(0, a)`, and suppose that `r² u'(r) → 0` and that
`g(r) = u''(r) + (2/r) u'(r) - (2 μ q / r) u(r)` is bounded on `(0, a)`. Then `u'(r) → μ q u(0)` as
`r → 0⁺`, and `u` has right derivative `μ q u(0)` at `0`.

This covers every solution of `-(1/2μ)(u'' + 2u'/r) + (q/r) u + w u = E u` with `w` bounded. The
nuclear cusp is `μ = 1`, `q = -Z`; the electron–electron cusp is `μ = 1/2`, `q = 1`. The hypothesis
`r² u' → 0` excludes the irregular solution, which behaves like `1/r`.

The proof avoids integrals. With `L = μ q u(0)` and `k(r) = r² u'(r) - r² L`, one has
`k'(r) = r² g(r) + 2 r μ q (u(r) - u(0))`, which is `o(r)`. The mean value inequality on `[s, r]`
and `k(s) → 0` give `‖k(r)‖ ≤ 2 ε r²`.

## Main results

* `ForMathlib.radial_cusp_tendsto_deriv`: `u'(r) → μ q u(0)` as `r → 0⁺`.
* `ForMathlib.radial_cusp`: the right derivative of `u` at `0` is `μ q u(0)` (blueprint
  `thm:radial-cusp`).
-/

namespace ForMathlib

open Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Radial cusp, derivative form**: under the hypotheses of `radial_cusp`, `u'(r) → μ q u(0)`
as `r → 0⁺`. -/
theorem radial_cusp_tendsto_deriv {a μ q : ℝ} (ha : 0 < a) {u : ℝ → E}
    (hu0 : ContinuousWithinAt u (Ici 0) 0) (hu : ContDiffOn ℝ 2 u (Ioo 0 a))
    (h1 : Tendsto (fun r : ℝ => r ^ 2 • deriv u r) (𝓝[>] 0) (𝓝 0))
    (h2 : ∃ C, ∀ r ∈ Ioo 0 a,
      ‖deriv (deriv u) r + (2 / r) • deriv u r - (2 * μ * q / r) • u r‖ ≤ C) :
    Tendsto (deriv u) (𝓝[>] 0) (𝓝 ((μ * q) • u 0)) := by
  obtain ⟨C, hC⟩ := h2
  set L := (μ * q) • u 0
  set g : ℝ → E := fun r => deriv (deriv u) r + (2 / r) • deriv u r - (2 * μ * q / r) • u r
  -- Derivatives on `(0, a)`.
  have hdu : ∀ x ∈ Ioo 0 a, HasDerivAt u (deriv u x) x := fun x hx =>
    ((hu.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioo.mem_nhds hx)).hasDerivAt
  have hdu' : ∀ x ∈ Ioo 0 a, HasDerivAt (deriv u) (deriv (deriv u) x) x := by
    have h := hu.deriv_of_isOpen isOpen_Ioo (m := 1) (by norm_num)
    exact fun x hx =>
      ((h.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioo.mem_nhds hx)).hasDerivAt
  set k : ℝ → E := fun x => x ^ 2 • deriv u x - x ^ 2 • L
  have hk : ∀ x ∈ Ioo 0 a, HasDerivAt k
      (x ^ 2 • g x + (2 * x) • ((μ * q) • u x - L)) x := by
    intro x hx
    have hx0 : x ≠ 0 := hx.1.ne'
    have h := (((hasDerivAt_pow 2 x).smul (hdu' x hx))).sub ((hasDerivAt_pow 2 x).smul_const L)
    convert h using 1
    simp only [g, L, Nat.cast_ofNat]
    match_scalars <;> field_simp <;> ring
  -- `k(s) → 0` as `s → 0⁺`.
  have hk0 : Tendsto k (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun x : ℝ => x ^ 2 • L) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun x : ℝ => x ^ 2) (𝓝[>] 0) (𝓝 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds (by simpa using (continuous_pow 2).tendsto (0 : ℝ))
      simpa using this.smul_const L
    simpa [k] using h1.sub this
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  set η := ε / 4
  have hη : 0 < η := by positivity
  set C' := max C 0
  set m := |μ * q| + 1
  have hm : 0 < m := by positivity
  -- Continuity of `u` at `0` from the right.
  obtain ⟨δ₁, hδ₁, hδ₁u⟩ := Metric.continuousWithinAt_iff.mp hu0 (η / (2 * m)) (by positivity)
  set δ := min (min a δ₁) (η / (C' + 1))
  have hδ : 0 < δ := by positivity
  refine ⟨δ, hδ, fun {r} hr hrd => ?_⟩
  have hr0 : 0 < r := hr
  rw [Real.dist_eq, sub_zero, abs_of_pos hr0] at hrd
  have hra : r < a := hrd.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hrδ₁ : r < δ₁ := hrd.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hrC : r * (C' + 1) < η := by
    have := hrd.trans_le (min_le_right _ _)
    rwa [lt_div_iff₀ (by positivity)] at this
  -- Bound on `k'` on `(0, r]`.
  have hbound : ∀ x ∈ Ioc 0 r, ‖x ^ 2 • g x + (2 * x) • ((μ * q) • u x - L)‖ ≤ 2 * r * η := by
    intro x hx
    have hxa : x ∈ Ioo 0 a := ⟨hx.1, hx.2.trans_lt hra⟩
    have hgx : ‖g x‖ ≤ C' := (hC x hxa).trans (le_max_left _ _)
    have hux : ‖u x - u 0‖ < η / (2 * m) := by
      have := hδ₁u (x := x) (le_of_lt hx.1) (by
        rw [dist_eq_norm, sub_zero, Real.norm_eq_abs, abs_of_pos hx.1]; exact hx.2.trans_lt hrδ₁)
      rwa [dist_eq_norm] at this
    have e1 : ‖x ^ 2 • g x‖ ≤ x * (r * C') := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      calc x ^ 2 * ‖g x‖ ≤ x ^ 2 * C' := by gcongr
        _ = x * (x * C') := by ring
        _ ≤ x * (r * C') :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx.2 (le_max_right _ _)) hx.1.le
    have e2 : ‖(2 * x) • ((μ * q) • u x - L)‖ ≤ 2 * x * (η / 2) := by
      rw [show (μ * q) • u x - L = (μ * q) • (u x - u 0) by simp [L, smul_sub], norm_smul,
        norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith [hx.1])]
      have : |μ * q| * ‖u x - u 0‖ ≤ η / 2 := by
        calc |μ * q| * ‖u x - u 0‖ ≤ m * ‖u x - u 0‖ := by gcongr; simp [m]
          _ ≤ m * (η / (2 * m)) := by gcongr
          _ = η / 2 := by field_simp
      nlinarith [hx.1]
    have hC'r : r * C' ≤ η := by nlinarith [le_max_right C 0]
    calc _ ≤ ‖x ^ 2 • g x‖ + ‖(2 * x) • ((μ * q) • u x - L)‖ := norm_add_le _ _
      _ ≤ x * (r * C') + 2 * x * (η / 2) := add_le_add e1 e2
      _ ≤ x * η + x * η := by nlinarith [hx.1]
      _ ≤ 2 * r * η := by nlinarith [hx.2]
  -- `‖k r - k s‖ ≤ 2 r η (r - s) ≤ 2 r² η` for `0 < s < r`, then `s → 0⁺`.
  have hks : ∀ s ∈ Ioo 0 r, ‖k r - k s‖ ≤ 2 * r * η * r := by
    intro s hs
    have := norm_image_sub_le_of_norm_deriv_le_segment' (f := k) (a := s) (b := r)
      (f' := fun x => x ^ 2 • g x + (2 * x) • ((μ * q) • u x - L))
      (fun x hx => (hk x ⟨hs.1.trans_le hx.1, hx.2.trans_lt hra⟩).hasDerivWithinAt)
      (fun x hx => hbound x ⟨hs.1.trans_le hx.1, hx.2.le⟩) r ⟨hs.2.le, le_rfl⟩
    calc _ ≤ 2 * r * η * (r - s) := this
      _ ≤ 2 * r * η * r := by gcongr; linarith [hs.1]
  have hkr : ‖k r‖ ≤ 2 * r * η * r := by
    have hlim : Tendsto (fun s => ‖k r - k s‖) (𝓝[>] 0) (𝓝 ‖k r - 0‖) :=
      (tendsto_const_nhds.sub hk0).norm
    rw [sub_zero] at hlim
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT hr0] with s hs using hks s hs
  -- Conclude.
  have hkr' : k r = r ^ 2 • (deriv u r - L) := by simp [k, smul_sub]
  rw [hkr', norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)] at hkr
  rw [dist_eq_norm]
  have : ‖deriv u r - L‖ ≤ 2 * η := by
    have h2 : r ^ 2 * ‖deriv u r - L‖ ≤ r ^ 2 * (2 * η) := by nlinarith
    exact le_of_mul_le_mul_left h2 (by positivity)
  have hηε : η = ε / 4 := rfl
  linarith

/-- **Radial cusp condition** (blueprint `thm:radial-cusp`). Let `u` be continuous at `0` from the
right and `C²` on `(0, a)`. If `r² u'(r) → 0` as `r → 0⁺` and
`u'' + (2/r) u' - (2 μ q / r) u` is bounded on `(0, a)`, then `u` has right derivative `μ q u(0)`
at `0`. -/
theorem radial_cusp {a μ q : ℝ} (ha : 0 < a) {u : ℝ → E}
    (hu0 : ContinuousWithinAt u (Ici 0) 0) (hu : ContDiffOn ℝ 2 u (Ioo 0 a))
    (h1 : Tendsto (fun r : ℝ => r ^ 2 • deriv u r) (𝓝[>] 0) (𝓝 0))
    (h2 : ∃ C, ∀ r ∈ Ioo 0 a,
      ‖deriv (deriv u) r + (2 / r) • deriv u r - (2 * μ * q / r) • u r‖ ≤ C) :
    HasDerivWithinAt u ((μ * q) • u 0) (Ici 0) 0 := by
  have hdiff : DifferentiableOn ℝ u (Ioo 0 a) := hu.differentiableOn (by norm_num)
  refine hasDerivWithinAt_Ici_of_tendsto_deriv hdiff ?_ (Ioo_mem_nhdsGT ha)
    (radial_cusp_tendsto_deriv ha hu0 hu h1 h2)
  exact hu0.mono (Ioo_subset_Ioi_self.trans Ioi_subset_Ici_self)

end ForMathlib
