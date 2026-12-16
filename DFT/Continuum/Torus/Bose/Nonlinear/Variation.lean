/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.Bose.Nonlinear.Space
import DFT.Continuum.Torus.Bose.Nonlinear.JointDensity

/-!
# An auxiliary potential for two arbitrary Fourier directions

## Main results

* `control_exists` constructs one real comparison field in the admissible
  region using two directions and their normalized difference.
-/

noncomputable section

namespace DFT.Continuum.Torus.Bose.Box

open ForMathlib QM.ManyBody.BoseMode Filter Topology Real

variable {D : ℕ} {β c g : ℝ}

variable {V U : Fn D} {s : ℝ}

/-- Reserve a third of the original radius for each of the two directions
and a third for their normalized difference. -/
def radius (D : ℕ) (c g : ℝ) := min c g / 4 / √(embed D) / 3

lemma radius_pos (hD : D ≤ 3) (hc : 0 < c) (hg : 0 < g) : 0 < radius D c g := by
  have := embed_pos hD
  unfold radius
  positivity

lemma small_of_radius (hD : D ≤ 3) (hv : MemL2 V) (hs : l2 V ≤ 3 * radius D c g) :
    Small c g V := by
  have he := embed_pos hD
  rw [radius, mul_div_cancel₀ _ (by norm_num : (3 : ℝ) ≠ 0)] at hs
  have h := pow_le_pow_left₀ (l2_nonneg V) hs 2
  rw [l2_sq, div_pow, Real.sq_sqrt he.le, le_div_iff₀ he] at h
  exact ⟨hv,h⟩

lemma small_of_le (hD : D ≤ 3) (hv : MemL2 V) (hs : l2 V ≤ radius D c g) :
    Small c g V := small_of_radius hD hv (by linarith [l2_nonneg V])

private def envelope (V U : Fn D) (d : ℝ) (p : Mom D) :=
  ‖V p‖ + ‖U p‖ + d⁻¹ * ‖V p - U p‖

private lemma envelope_bound {d : ℝ} (hd : 0 < d) (V U : Fn D) (p : Mom D) :
    PairBound d (V p) (U p) (envelope V U d p) := by
  refine ⟨‖V p‖ + ‖U p‖,d⁻¹ * ‖V p - U p‖, by positivity, by positivity, le_rfl,
    le_add_of_nonneg_right (norm_nonneg _), le_add_of_nonneg_left (norm_nonneg _), ?_⟩
  rw [mul_inv_cancel_left₀ hd.ne']

private lemma envelope_real (hr : IsReal V) (hu : IsReal U) (d : ℝ) :
    IsReal (negative (envelope V U d)) := by
  intro p
  simp [negative, envelope, hr p, hu p, ← map_sub]

private lemma envelope_size (hv : MemL2 V) (hu : MemL2 U) {d : ℝ} (hd : 0 < d) :
    MemL2 (negative (envelope V U d)) ∧
    l2 (negative (envelope V U d)) ≤ l2 V + l2 U + d⁻¹ * l2 (V-U) := by
  have he : negative (envelope V U d) =
      attractive V + attractive U + along (attractive (V-U)) (↑(d⁻¹ : ℝ)) := by
    funext p
    simp only [envelope, negative, along, Pi.add_apply, attractive, Pi.sub_apply]
    push_cast
    ring
  have h1 := attractive_mem hv
  have h2' := attractive_mem hu
  have h3 := attractive_mem (qb_memL2_sub hv hu)
  have h4 := along_mem h3 (↑(d⁻¹ : ℝ))
  rw [he]
  refine ⟨qb_memL2_add (qb_memL2_add h1 h2') h4, ?_⟩
  refine (l2_add (qb_memL2_add h1 h2') h4).trans ?_
  rw [along_l2 h3 (inv_pos.mpr hd).le, attractive_l2]
  exact add_le_add_left (by simpa only [attractive_l2] using l2_add h1 h2') _

lemma control_exists (hD : D ≤ 3) (hc : 0 < c) (hg : 0 < g)
    (hv : MemL2 V) (hu : MemL2 U) (hr : IsReal V) (hw : IsReal U)
    (hV : l2 V ≤ radius D c g) (hU : l2 U ≤ radius D c g) (hne : V ≠ U) :
    ∃ m, Control c g (l2 (V-U) / radius D c g) V U m := by
  have hr' := radius_pos hD hc hg
  have hd := l2_pos (qb_memL2_sub hv hu) (sub_ne_zero.mpr hne)
  have hp := div_pos hd hr'
  obtain ⟨hm,hk⟩ := envelope_size hv hu hp
  rw [inv_div, div_mul_cancel₀ _ hd.ne'] at hk
  exact ⟨_, hp.le, envelope_bound hp V U, small_of_le hD hv hV, small_of_le hD hu hU,
    small_of_radius hD hm (by linarith),hr,hw,envelope_real hr hw _⟩


/-- Explicit coefficient in the two-potential estimate. -/
def variationConstant (D : ℕ) (β c g : ℝ) :=
  √(densityConstant D β c g) / radius D c g ^ 2

lemma variation_pos (hD : D ≤ 3) (hb : 0 < β) (hc : 0 < c) (hg : 0 < g) :
    0 < variationConstant D β c g := by
  have := radius_pos hD hc hg
  have := embed_pos hD
  have := lt_min hc hg
  unfold variationConstant densityConstant traceFactor
  positivity

lemma error_mem (hD : D ≤ 3) (hb : 0 < β) (hc : 0 < c) (hg : 0 < g)
    (hv : MemL2 V) (hr : IsReal V) (hle : l2 V ≤ radius D c g) : MemHsB 2 (error β c g V) := by
  have h := (along_expansion hD hb hc hg (small_of_le hD hv hle) hr zero_le_one le_rfl).1
  simpa only [Complex.ofReal_one, show along V 1 = V by ext; simp [along]] using h

/-- On the ball of radius s the Lipschitz constant is bounded by a fixed
multiple of s. -/
theorem error_lipschitz (hD : D ≤ 3) (hb : 0 < β) (hc : 0 < c) (hg : 0 < g)
    (hs : 0 < s) (hle : s ≤ radius D c g) (hv : MemL2 V) (hu : MemL2 U)
    (hr : IsReal V) (hw : IsReal U) (hV : l2 V ≤ s) (hU : l2 U ≤ s) :
    h2 (error β c g V - error β c g U) ≤ variationConstant D β c g * s * l2 (V-U) := by
  by_cases h : V = U
  · subst U
    simp [h2, l2, normHsBSq, normL2Sq]
  let r := radius D c g
  let t := s / r
  have hp : 0 < r := radius_pos hD hc hg
  have ht : 0 < t := div_pos hs hp
  have ht' : t ≤ 1 := (div_le_one hp).mpr hle
  let B := fun W : Fn D ↦ along W (↑(t⁻¹ : ℝ))
  have hv' : MemL2 (B V) := along_mem hv _
  have hu' : MemL2 (B U) := along_mem hu _
  have hnorm (W : Fn D) (hm : MemL2 W) : l2 (B W) = t⁻¹ * l2 W :=
    along_l2 hm (inv_pos.mpr ht).le
  have hsize (W : Fn D) (hm : MemL2 W) (hk : l2 W ≤ s) : l2 (B W) ≤ r := by
    rw [hnorm W hm, inv_mul_le_iff₀ ht, show t * r = s from div_mul_cancel₀ _ hp.ne']
    exact hk
  have he (W : Fn D) : along (B W) t = W := by
    funext q
    simp only [B, along, Complex.ofReal_inv, ← mul_assoc,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr ht.ne'), one_mul]
  have hne : B V ≠ B U := by
    intro heq
    exact h ((he V).symm.trans ((congrArg (fun f ↦ along f t) heq).trans (he U)))
  obtain ⟨m, hm⟩ := control_exists hD hc hg hv' hu' (along_real hr _) (along_real hw _)
    (hsize V hv hV) (hsize U hu hU) hne
  have hk := (hm.error_bound hD hb hc hg ht ht').2
  have hsub : B V - B U = B (V-U) := by ext; simp [B, along, mul_sub]
  rw [he, he, hsub, hnorm _ (qb_memL2_sub hv hu)] at hk
  have hd := l2_nonneg (V-U)
  have hc' := variation_pos hD hb hc hg
  refine (Real.sqrt_le_iff.mpr ⟨by positivity, hk.trans ?_⟩)
  have hd' : 0 ≤ densityConstant D β c g := by
    unfold densityConstant
    have := embed_pos hD
    positivity
  unfold variationConstant
  rw [mul_pow (√_ / _ * _), mul_pow (√_ / _), div_pow (√_), Real.sq_sqrt hd']
  change (t ^ 2 * (t⁻¹ * l2 (V - U) / r)) ^ 2 * _ ≤ _ / (r ^ 2) ^ 2 * _ * _
  unfold t
  field_simp
  exact le_rfl

end DFT.Continuum.Torus.Bose.Box
