/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.TDDFT.Geometric.Circle

/-!
# Geometric branches of the spin-singlet Hubbard dimer

The Bloch coordinates are those of Cancès and Duez, arXiv:2610.33837,
Eq. (2.15). Site occupations are 1+z and 1-z. The result is for classical
trajectories on the open components where both occupations are positive.

## Main results

* `construct` lifts an arbitrary circle datum to a geometric branch.
* `classify` reconstructs a branch and its field from its direction at one time.
* `pole_limit` gives the same limiting state for every branch at a pole.
-/

namespace DFT.Lattice.TDDFT.Geometric

namespace Bloch

open Set Filter Topology

noncomputable section

/-- Kinematics inside a connected component of positive occupations. -/
structure Profile (I : Set ℝ) (r z : ℝ → ℝ) : Prop where
  positive : ∀ t ∈ I, 0 < r t
  sphere : ∀ t ∈ I, r t ^ 2 + z t ^ 2 = 1
  radial : ∀ t ∈ I, DifferentiableAt ℝ r t
  vertical : ∀ t ∈ I, DifferentiableAt ℝ z t

/-- Geometric singlet dynamics, in the convention of Eq. (2.15). -/
def Branch (I : Set ℝ) (τ : ℝ) (x y z w : ℝ → ℝ) : Prop :=
  ∀ t ∈ I, x t ^ 2 + y t ^ 2 + z t ^ 2 = 1 ∧
    HasDerivAt x (2 * w t * z t * x t) t ∧
    HasDerivAt y (2 * τ * z t + 2 * w t * z t * y t) t ∧
    HasDerivAt z (-2 * τ * y t - 2 * w t * (1 - z t ^ 2)) t

def coeff (τ : ℝ) (r z : ℝ → ℝ) (t : ℝ) := 2 * τ * z t / r t

def field (τ : ℝ) (r z y : ℝ → ℝ) (t : ℝ) :=
  -(deriv z t + 2 * τ * y t) / (2 * r t ^ 2)

variable {I : Set ℝ} {τ s t : ℝ} {r z x y w : ℝ → ℝ}

lemma Profile.continuous (hp : Profile I r z) (τ : ℝ) :
    ContinuousOn (coeff τ r z) I :=
  (continuousOn_const.mul (fun t ht => (hp.vertical t ht).continuousAt.continuousWithinAt)).div
    (fun t ht => (hp.radial t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hp.positive t ht).ne')

lemma Profile.tangent (hp : Profile I r z) (ho : IsOpen I) (ht : t ∈ I) :
    r t * deriv r t + z t * deriv z t = 0 := by
  have hd := ((hp.radial t ht).hasDerivAt.pow 2).add ((hp.vertical t ht).hasDerivAt.pow 2)
  have he : (fun _ : ℝ => (1 : ℝ)) =ᶠ[𝓝 t] r ^ 2 + z ^ 2 :=
    Filter.eventually_of_mem (ho.mem_nhds ht) fun u hu => (hp.sphere u hu).symm
  have hz := (hd.congr_of_eventuallyEq he).unique (hasDerivAt_const t 1)
  norm_num at hz
  linarith

lemma recover (hp : Profile I r z) (h : Branch I τ x y z w) (ht : t ∈ I) :
    w t = field τ r z y t := by
  have hr := hp.positive t ht
  unfold field
  rw [(h t ht).2.2.2.deriv, show 1 - z t ^ 2 = r t ^ 2 by linarith [hp.sphere t ht]]
  field_simp
  ring

lemma direction (hp : Profile I r z) (ho : IsOpen I) (h : Branch I τ x y z w) :
    Circle.Solves I (coeff τ r z) (fun u => x u / r u) (fun u => y u / r u) := by
  intro t ht
  have hr := hp.positive t ht
  have hs := hp.sphere t ht
  obtain ⟨hb, hx, hy, hz⟩ := h t ht
  have he : deriv r t = 2 * w t * z t * r t + 2 * τ * z t * y t / r t := by
    have H := hp.tangent ho ht
    rw [hz.deriv, show 1 - z t ^ 2 = r t ^ 2 by linarith] at H
    field_simp
    linarith
  have hd := (hp.radial t ht).hasDerivAt
  rw [he] at hd
  refine ⟨?_, (hx.div hd hr.ne').congr_deriv ?_, (hy.div hd hr.ne').congr_deriv ?_⟩
  · rw [div_pow, div_pow, ← add_div, div_eq_iff (by positivity)]
    linarith
  · unfold coeff
    field_simp
    ring
  · unfold coeff
    field_simp
    ring

lemma lift (hp : Profile I r z) (ho : IsOpen I) {u v : ℝ → ℝ}
    (h : Circle.Solves I (coeff τ r z) u v) :
    Branch I τ (r * u) (r * v) z (field τ r z (r * v)) := by
  intro t ht
  obtain ⟨hunit, hu, hv⟩ := h t ht
  have hr := hp.positive t ht
  have hs := hp.sphere t ht
  have hrad := (hp.radial t ht).hasDerivAt
  have he : deriv r t = -(z t * deriv z t) / r t := by
    rw [eq_div_iff hr.ne']
    linarith [hp.tangent ho ht]
  rw [he] at hrad
  refine ⟨?_, (hrad.mul hu).congr_deriv ?_, (hrad.mul hv).congr_deriv ?_,
    (hp.vertical t ht).hasDerivAt.congr_deriv ?_⟩
  · simp only [Pi.mul_apply]
    linear_combination r t ^ 2 * hunit + hs
  · simp only [Pi.mul_apply, field, coeff]
    field_simp
    ring
  · simp only [Pi.mul_apply, field, coeff]
    field_simp
    ring
  · rw [show 1 - z t ^ 2 = r t ^ 2 by linarith]
    unfold field
    field_simp
    ring

/-- Propagate from an arbitrary direction at s. -/
theorem construct (hp : Profile I r z) (ho : IsOpen I) (hc : IsPreconnected I)
    (hs : s ∈ I) (τ : ℝ) {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    let F := Circle.factor (coeff τ r z) s
    let X := fun t => r t * Circle.first (F t) a b
    let Y := fun t => r t * Circle.second (F t) b
    Branch I τ X Y z (field τ r z Y) ∧ X s = r s * a ∧ Y s = r s * b := by
  exact ⟨lift hp ho (Circle.solution ho hc (hp.continuous τ) hs hab), by simp, by simp⟩

/-- Every solution is given by the circle formula, without a chart exception. -/
theorem classify (hp : Profile I r z) (ho : IsOpen I) (hc : IsPreconnected I)
    (hs : s ∈ I) (h : Branch I τ x y z w) (ht : t ∈ I) :
    let F := Circle.factor (coeff τ r z) s t
    x t = r t * Circle.first F (x s / r s) (y s / r s) ∧
    y t = r t * Circle.second F (y s / r s) ∧ w t = field τ r z y t := by
  obtain ⟨hx, hy⟩ := Circle.classify ho hc (hp.continuous τ) hs (direction hp ho h) ht
  exact ⟨by rw [← hx, mul_div_cancel₀ _ (hp.positive t ht).ne'],
    by rw [← hy, mul_div_cancel₀ _ (hp.positive t ht).ne'], recover hp h ht⟩

theorem pole_limit (h : Branch I τ x y z w) {t₀ p : ℝ} (hp : p ^ 2 = 1)
    (hz : Tendsto z (𝓝[I] t₀) (𝓝 p)) :
    Tendsto x (𝓝[I] t₀) (𝓝 0) ∧ Tendsto y (𝓝[I] t₀) (𝓝 0) := by
  have hlim : Tendsto (fun t => Real.sqrt (1 - z t ^ 2)) (𝓝[I] t₀) (𝓝 0) := by
    simpa only [hp, sub_self, Real.sqrt_zero] using
      (tendsto_const_nhds (x := (1 : ℝ)) |>.sub (hz.pow 2)).sqrt
  have bound (g : ℝ → ℝ) (hg : ∀ t ∈ I, g t ^ 2 ≤ 1 - z t ^ 2) :
      Tendsto g (𝓝[I] t₀) (𝓝 0) := by
    apply squeeze_zero_norm' _ hlim
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (hg t ht)
  exact ⟨bound x (fun t ht => by nlinarith [(h t ht).1, sq_nonneg (y t)]),
    bound y (fun t ht => by nlinarith [(h t ht).1, sq_nonneg (x t)])⟩

end

end Bloch

end DFT.Lattice.TDDFT.Geometric
