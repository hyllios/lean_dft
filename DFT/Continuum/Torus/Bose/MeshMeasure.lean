/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Lattice.Bridge.BoseLattice.MeshBalance
import DFT.Continuum.Torus.Bose.MeshResponse

/-!
# Compactness of the local balance measures in periodic H⁻¹

## Main results

* `balance_limit` upgrades weak-star convergence of the local balances
  to convergence in the dual norm.
* `quadrature_limit` gives norm convergence of the grid measures.
-/

noncomputable section

namespace DFT.Continuum.Torus.Bose

open MeasureTheory Set ForMathlib SturmLiouville DFT.Continuum.Line.GroundState
open DFT.Continuum.Torus.GroundState DFT.Lattice.Bridge.BoseLattice QM.ManyBody.Torus.Ring

variable {M : ℕ} [NeZero M] {β : ℝ}

open Filter Topology

private lemma measure_limit {u : ℕ → RingDual} {v : RingDual} {C : ℝ} (hC : 0 < C)
    (bound : ∀ j (g : periodicSpace), |u j g| ≤ C * ‖bcfE g.val‖)
    (lim : ∀ g, Tendsto (fun j ↦ u j g) atTop (𝓝 (v g))) :
    Tendsto u atTop (𝓝 v) := by
  let T := bcfE.comp periodicSpace.subtypeL
  have hc : IsCompactOperator T := isCompactOperator_bcfE.comp_clm periodicSpace.subtypeL
  have tb := (hc.isCompact_closure_image_closedBall 1).totallyBounded.subset subset_closure
  have h (j) (g : periodicSpace) : |(u j - v) g| ≤ 2 * C * ‖T g‖ := by
    have hv := le_of_tendsto ((lim g).abs) (Eventually.of_forall fun j ↦ bound j g)
    rw [sub_apply]
    exact (abs_sub _ _).trans ((add_le_add (bound j g) hv).trans_eq (by
      change C * ‖T g‖ + C * ‖T g‖ = _
      ring))
  refine (Metric.tendsto_nhds (α := RingDual)).mpr fun ε hε ↦ ?_
  let δ := ε / 8 / C
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨s, hs, fin, cov⟩ := Metric.finite_approx_of_totallyBounded tb δ hδ
  have net : ∀ᶠ j in atTop, ∀ z ∈ s, ∃ g, T g = z ∧ |(u j - v) g| < ε / 4 := by
    refine (eventually_all_finite fin).mpr fun z hz ↦ ?_
    obtain ⟨g, _, rfl⟩ := hs hz
    filter_upwards [Metric.tendsto_nhds.mp (lim g) (ε / 4) (by positivity)] with j hj
    exact ⟨g, rfl, by rwa [Real.dist_eq] at hj⟩
  filter_upwards [net] with j hj
  rw [dist_eq_norm (u j) v]
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro g hg
  have mem := cov (mem_image_of_mem T (show g ∈ Metric.closedBall 0 1 by
    rw [Metric.mem_closedBall, dist_zero_right, hg]))
  obtain ⟨z, hz, near⟩ := mem_iUnion₂.mp mem
  obtain ⟨f, rfl, small⟩ := hj z hz
  rw [Metric.mem_ball, dist_eq_norm (T g) (T f), ← map_sub] at near
  have b := (h j (g - f)).trans (mul_le_mul_of_nonneg_left near.le (by positivity))
  rw [map_sub, show 2 * C * δ = ε / 4 by unfold δ; field_simp; norm_num] at b
  rw [Real.norm_eq_abs]
  linarith [(abs_sub_abs_le_abs_sub _ _).trans b]

/-- The factor two makes this field the discrete kinetic term plus twice vd. -/
def meshBalance (v : Fin M → ℝ) (d : periodicSpace) : RingDual :=
  atomic (action (fun i ↦ 2 * v i) d)

lemma meshBalance_apply (v : Fin M → ℝ) (d g : periodicSpace) :
    meshBalance v d g = (M : ℝ) * (∑ i, (sample M d (i + 1) - sample M d i) *
      (sample M g (i + 1) - sample M g i)) + 2 * atomic v (periodicProduct d g) := by
  rw [meshBalance, weak_action, atomic_apply, atomic_apply, pairing, pairing,
    ← mul_div_assoc, Finset.mul_sum]
  simp only [mul_assoc, Finset.mul_sum]

private lemma balance_test (v : Fin M → ℝ) (d g : periodicSpace) :
    |meshBalance v d g| ≤ 2 * (∑ i, |balance v (sample M d) i|) * ‖bcfE g.val‖ := by
  have hm : 0 < (M : ℝ) := by exact_mod_cast NeZero.pos M
  have eq : meshBalance v d g = ∑ i, 2 * balance v (sample M d) i * sample M g i := by
    rw [meshBalance, atomic_apply, pairing, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    unfold action balance
    field_simp
    ring
  rw [eq, Finset.mul_sum, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h := (bcfE g.val).norm_coe_le_norm ⟨site i, site_mem i⟩
  rw [bcfE_apply, Real.norm_eq_abs] at h
  exact h

variable {m : ℕ → ℕ} [∀ j, NeZero (m j)] {d : periodicSpace} {φ : Amplitude}
  {p : ∀ j, (Fin (m j) → ℝ) × (Fin (m j) → ℂ)} {v : RingDual}

theorem balance_limit (hb : 0 < β) (hd : ∀ t ∈ Icc (0 : ℝ) 1, 0 < fnE d.val t)
    (fit : ∀ j, MeshFit β d φ (p j)) (hm : Tendsto m atTop atTop)
    (lim : ∀ g, Tendsto (fun j ↦ atomic (p j).1 g) atTop (𝓝 (v g))) :
    Tendsto (fun j ↦ meshBalance (p j).1 d) atTop (𝓝 (orbitalForm ((2 : ℝ) • v) d)) := by
  obtain ⟨x, hx, low⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one)
    (continuousOn_fnE d.val)
  obtain ⟨y, hy, high⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one)
    (continuousOn_fnE d.val)
  let r := fnE d.val x
  let R := fnE d.val y
  have hr : 0 < r := hd x hx
  have hR : 0 < R := hd y hy
  let C := 2 * (R + 8 / β ^ 2 + ‖d‖ ^ 2 / r) + ‖d‖ ^ 2 / r
  refine measure_limit (show 0 < 2 * C by unfold C; positivity) (fun j g ↦ ?_) (fun g ↦ ?_)
  · have l (i : Fin (m j)) : r ≤ sample (m j) d i := low (site_mem i)
    have u (i : Fin (m j)) : sample (m j) d i ≤ R := high (site_mem i)
    have b := grid_balance_bound hb (fit j) hr l u (sample_variation (m j) d)
    exact (balance_test _ _ _).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left b (by norm_num)) (norm_nonneg _))
  · rw [orbitalForm_apply, smul_apply, smul_eq_mul]
    exact ((bilinear_limit hm d g).add ((lim (periodicProduct d g)).const_mul 2)).congr
      (fun j ↦ (meshBalance_apply _ _ _).symm)

theorem quadrature_limit (hm : Tendsto m atTop atTop) :
    Tendsto (fun j ↦ atomic (fun _ : Fin (m j) ↦ 1)) atTop (𝓝 ringIntegral) := by
  refine measure_limit zero_lt_one (fun j g ↦ ?_) (fun g ↦ ?_)
  · have hn : 0 < (m j : ℝ) := by exact_mod_cast NeZero.pos (m j)
    simp only [atomic_apply, pairing, one_mul, abs_div, abs_of_pos hn, div_le_iff₀ hn]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h (i : Fin (m j)) : |sample (m j) g i| ≤ ‖bcfE g.val‖ := by
      simpa only [sample, bcfE_apply, Real.norm_eq_abs] using
        (bcfE g.val).norm_coe_le_norm ⟨site i, site_mem i⟩
    refine (Finset.sum_le_sum fun i _ ↦ h i).trans_eq ?_
    simp [mul_comm]
  · let f (t : ℝ) := circleField g (t : UnitAddCircle)
    have hc : Continuous f := (circleField g).continuous.comp (AddCircle.continuous_mk' 1)
    have h := (grid_mean_tendsto hc).comp hm
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at h
    rw [ringIntegral_apply, show (∫ t, fnE g.val t ∂vol01) = ∫ t in Ioo (0 : ℝ) 1, f t by
      exact setIntegral_congr_fun measurableSet_Ioo fun t ht ↦
        (circleField_eval g (Ioo_subset_Icc_self ht)).symm]
    refine h.congr fun j ↦ ?_
    simp only [Function.comp_apply, atomic_apply, pairing, one_mul]
    exact congrArg (· / (m j : ℝ)) (Finset.sum_congr rfl fun i _ ↦ circleField_eval g (site_mem i))

end DFT.Continuum.Torus.Bose
