/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.KohnSham.StaticResponse
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Local inversion of static density response

The zero-sum subspace uses the inherited maximum norm. We keep Euclidean
lengths explicit in the coercivity hypothesis and in the inverse bound.

## Main results

* `response_coercivity` gives a uniform positive lower bound and invertibility.
* `local_inverse_bound` recovers the field with constant 2/μ near the reference.
-/

namespace DFT.Lattice.KohnSham

open Filter Topology
noncomputable section

variable {M : ℕ}
local notation "V" => (zeroSumFields M)

/-- Euclidean coordinates of a zero-sum field or density change. -/
def siteVector : V →L[ℝ] EuclideanSpace ℝ (Fin M) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin M => ℝ)).symm.toContinuousLinearMap.comp
    (zeroSumFields M).subtypeL

private lemma max_le_site (w : V) : ‖w‖ ≤ ‖siteVector w‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => PiLp.norm_apply_le (siteVector w) i

/-- Pair a potential with a density change. -/
def sitePair (w z : V) := inner ℝ (siteVector w) (siteVector z)

lemma sitePair_eq_sum (w z : V) : sitePair w z = ∑ i, w.val i * z.val i := by
  rw [sitePair, real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rfl

/-- Strict negativity on nonzero fields implies a uniform lower bound on
the negative quadratic form and supplies an invertible response. -/
theorem response_coercivity (χ : V →L[ℝ] V)
    (h : ∀ w : V, w ≠ 0 → sitePair w (χ w) < 0) :
    (∃ e : V ≃L[ℝ] V, (e : V →L[ℝ] V) = χ) ∧
    ∃ μ > (0 : ℝ), ∀ w : V, μ * ‖siteVector w‖ ^ 2 ≤ -sitePair w (χ w) := by
  constructor
  · have hi : Function.Injective χ.toLinearMap := by
      apply LinearMap.ker_eq_bot.mp
      apply LinearMap.ker_eq_bot'.mpr
      intro w hw
      change χ w = 0 at hw
      by_contra hn
      simpa [sitePair, hw] using h w hn
    exact ⟨(LinearEquiv.ofBijective χ.toLinearMap
      ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩).toContinuousLinearEquiv, rfl⟩
  have he : ∀ᶠ c : ℝ in 𝓝 0, ∀ w ∈ Metric.sphere (0 : V) 1,
      c * ‖siteVector w‖ ^ 2 < -sitePair w (χ w) := by
    apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
    intro w hw
    have hn : w ≠ 0 := by intro hw'; simp [hw'] at hw
    have hc : Continuous (fun p : ℝ × V => -sitePair p.2 (χ p.2) - p.1 * ‖siteVector p.2‖ ^ 2) := by
      unfold sitePair
      fun_prop
    have hp : (0 : ℝ) < -sitePair w (χ w) - 0 * ‖siteVector w‖ ^ 2 := by simpa using h w hn
    exact ((hc.tendsto (0, w)).eventually (lt_mem_nhds hp)).mono fun _ hz => sub_pos.mp hz
  obtain ⟨μ, hμ, hμ'⟩ := ((he.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))).and
    self_mem_nhdsWithin).exists
  refine ⟨μ, hμ', fun w => ?_⟩
  by_cases hw : w = 0
  · simp [hw, sitePair]
  have hs : ‖w‖⁻¹ • w ∈ Metric.sphere (0 : V) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg
      (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
  have ht := hμ _ hs
  simp only [sitePair, map_smul, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg w)), inner_smul_left, inner_smul_right,
    starRingEnd_apply, star_trivial] at ht
  have hn := norm_pos_iff.mpr hw
  field_simp at ht
  unfold sitePair
  linarith

/-- A strict derivative controls all pairs in one ball. The sharp linear
bound loses a factor of two to the nonlinear remainder. -/
theorem local_inverse_bound {n : V → V} {χ : V →L[ℝ] V} {v : V} {μ : ℝ}
    (hn : HasStrictFDerivAt n χ v) (hp : 0 < μ)
    (hc : ∀ w : V, μ * ‖siteVector w‖ ^ 2 ≤ -sitePair w (χ w)) :
    ∃ r > (0 : ℝ), ∀ u ∈ Metric.ball v r, ∀ z ∈ Metric.ball v r,
      ‖siteVector (u - z)‖ ≤ 2 / μ * ‖siteVector (n u - n z)‖ := by
  have low (w : V) : μ * ‖siteVector w‖ ≤ ‖siteVector (χ w)‖ := by
    have h := norm_inner_le_norm (𝕜 := ℝ) (siteVector w) (siteVector (χ w))
    rw [Real.norm_eq_abs] at h
    have hle := (hc w).trans ((neg_le_abs _).trans h)
    rcases (norm_nonneg (siteVector w)).eq_or_lt with he | he
    · rw [← he, mul_zero]; exact norm_nonneg _
    apply le_of_mul_le_mul_left _ he
    linarith
  have h := (siteVector.comp_hasStrictFDerivAt hn).isLittleO.def (half_pos hp)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨r, hr, fun u hu z hz => ?_⟩
  have he : ‖siteVector (n u) - siteVector (n z) - siteVector (χ (u - z))‖ ≤ μ / 2 * ‖u - z‖ :=
    hball (a := (u, z)) (by rw [Metric.mem_ball, Prod.dist_eq]; exact max_lt hu hz)
  rw [← map_sub, norm_sub_rev] at he
  have ht := norm_le_norm_sub_add (siteVector (χ (u - z))) (siteVector (n u - n z))
  rw [div_mul_eq_mul_div, le_div_iff₀ hp]
  linarith [low (u - z), mul_le_mul_of_nonneg_left (max_le_site (u - z)) hp.le]

end
end DFT.Lattice.KohnSham
