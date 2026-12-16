/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Lattice.Bridge.BoseLattice.DualBound
import DFT.Continuum.Torus.GroundState.PositiveDensity
import QM.ManyBody.Torus.Ring.GridComparison

/-!
# Sampling periodic Sobolev profiles and embedding the fitted potentials

## Main results

* `sample_variation` controls the discrete gradient by the continuum gradient.
* `mesh_potential_bound` bounds all fitted atomic potentials in the ring dual.
-/

noncomputable section

namespace DFT.Continuum.Torus.Bose

open MeasureTheory Set ForMathlib SturmLiouville DFT.Continuum.Line.GroundState
open DFT.Continuum.Torus.GroundState DFT.Lattice.Bridge.BoseLattice QM.ManyBody.Torus.Ring

variable {M : ℕ} [NeZero M] {β : ℝ}

lemma site_mem (i : Fin M) : site i ∈ Icc (0 : ℝ) 1 := by
  have hm : 0 < (M : ℝ) := by exact_mod_cast NeZero.pos M
  exact ⟨by unfold site; positivity, (div_le_one hm).mpr (by exact_mod_cast i.isLt.le)⟩

def sample (M : ℕ) (g : periodicSpace) (i : Fin M) := fnE g.val (site i)

lemma next_sample (g : periodicSpace) (i : Fin M) :
    sample M g (i + 1) = fnE g.val ((i.val + 1 : ℝ) / M) := by
  have hm : 0 < (M : ℝ) := by exact_mod_cast NeZero.pos M
  unfold sample site
  by_cases h : i.val + 1 < M
  · rw [Fin.val_add_one_of_lt' h]
    push_cast
    rfl
  have he : i.val + 1 = M := by omega
  have hz : (i + 1).val = 0 := by
    rw [show (1 : Fin M) = Fin.ofNat M 1 from rfl, Fin.add_ofNat, he]
    simp
  rw [hz, Nat.cast_zero, zero_div, ← Nat.cast_one (R := ℝ), ← Nat.cast_add, he, div_self hm.ne']
  exact ((periodic_iff g.val).mp g.prop).symm

lemma sample_variation_gradient (M : ℕ) [NeZero M] (g : periodicSpace) :
    variation (sample M g) ≤ ‖g.val.snd‖ ^ 2 := by
  have hm : 0 < (M : ℝ) := by exact_mod_cast NeZero.pos M
  let a (n : ℕ) := (n : ℝ) / M
  let f := fnE g.val
  have hf := h1N_fnE g.val
  have inc (k : ℕ) : a k ≤ a (k + 1) :=
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hm.le
  have low (k : ℕ) : 0 ≤ a k := by unfold a; positivity
  have up (k : ℕ) (hk : k < M) : a (k + 1) ≤ 1 :=
    (div_le_one hm).mpr (by exact_mod_cast hk)
  have hi (k : ℕ) (hk : k < M) :
      IntervalIntegrable (fun t ↦ deriv f t ^ 2) volume (a k) (a (k + 1)) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (inc k)).mpr
      (IntegrableOn.mono_set hf.int_dsq (Ioo_subset_Ioo (low k) (up k hk)))
  have step (i : Fin M) : M * (sample M g (i + 1) - sample M g i) ^ 2 ≤
      ∫ t in a i.val..a (i.val + 1), deriv f t ^ 2 := by
    have hc : AbsolutelyContinuousOnInterval f (a i.val) (a (i.val + 1)) := hf.1.mono (by
      rw [uIcc01, uIcc_of_le (inc _)]
      exact Icc_subset_Icc (low _) (up _ i.isLt))
    have h := sq_le_interval (inc i.val) hc.intervalIntegrable_deriv (hi _ i.isLt)
    rw [hc.integral_deriv_eq_sub, show a (i.val + 1) - a i.val = 1 / M by
      unfold a; push_cast; ring] at h
    rw [next_sample, ← Nat.cast_one (R := ℝ), ← Nat.cast_add]
    exact (mul_le_mul_of_nonneg_left h hm.le).trans_eq (by field_simp)
  rw [variation, Finset.mul_sum]
  refine (Finset.sum_le_sum fun i _ ↦ step i).trans ?_
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ ∫ t in a k..a (k + 1), deriv f t ^ 2),
    intervalIntegral.sum_integral_adjacent_intervals hi, show a 0 = 0 by simp [a],
    show a M = 1 by simp [a, hm.ne'], intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]
  exact (kinM_fnE g.val).le

lemma sample_variation (M : ℕ) [NeZero M] (g : periodicSpace) :
    variation (sample M g) ≤ ‖g‖ ^ 2 :=
  (sample_variation_gradient M g).trans
    (pow_le_pow_left₀ (norm_nonneg _) (Line.GroundState.norm_snd_le _) _)

/-- Each lattice value carries the cell weight 1/M. -/
def atomic (v : Fin M → ℝ) : RingDual :=
  (M : ℝ)⁻¹ • ∑ i, v i • pointPotential ⟨site i, site_mem i⟩

lemma atomic_apply (v : Fin M → ℝ) (g : periodicSpace) :
    atomic v g = pairing v (sample M g) := by
  simp only [atomic, pairing, smul_apply, sum_apply, point_apply,
    smul_eq_mul, sample, inv_mul_eq_div]

private lemma tests (g : periodicSpace) (hg : ‖g‖ = 1) :
    ∃ h : periodicSpace, ‖h‖ ≤ 1 ∧ (∀ t ∈ Icc (0 : ℝ) 1, |fnE h.val t| ≤ 1) ∧
      g = (1 + ‖evE‖) • h := by
  let c := 1 + ‖evE‖
  have hc : 0 < c := by unfold c; positivity
  let h := c⁻¹ • g
  have hn : ‖h‖ = c⁻¹ := by simp [h, norm_smul, hg, abs_of_pos hc]
  have hc1 : 1 ≤ c := le_add_of_nonneg_right evE.opNorm_nonneg
  refine ⟨h, hn.le.trans (inv_le_one_of_one_le₀ hc1),
    fun t ht ↦ (abs_fnE_le _ ht).trans ?_, (smul_inv_smul₀ hc.ne' g).symm⟩
  change ‖evE‖ * ‖h‖ ≤ _
  rw [hn, ← div_eq_mul_inv, div_le_one hc]
  exact le_add_of_nonneg_left zero_le_one

theorem mesh_potential_bound (hb : 0 < β) (d : periodicSpace)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, 0 < fnE d.val t) :
    ∃ C > 0, ∀ (M : ℕ) [NeZero M] (φ : Fin M → ℂ) (p : (Fin M → ℝ) × (Fin M → ℂ)),
      Thermal (kinetic M) β (sampled (sample M d) φ) φ p → ‖atomic p.1‖ ≤ C := by
  obtain ⟨x, hx, low⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one)
    (continuousOn_fnE d.val)
  obtain ⟨y, hy, high⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one)
    (continuousOn_fnE d.val)
  let r := fnE d.val x / 2
  have hr : 0 < r := half_pos (hd x hx)
  let R := fnE d.val y
  have hR : 0 < R := hd y hy
  let B := (R + 2 / β ^ 2 + (2 * ‖d‖ ^ 2 + 2 * r ^ 2) / r) / r
  have hB : 0 < B := by unfold B; positivity
  refine ⟨(1 + ‖evE‖) * B, by positivity, ?_⟩
  intro M _ φ p fit
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro g hg
  obtain ⟨h, hn, hh, rfl⟩ := tests g hg
  have h₁ (i : Fin M) : 2 * r ≤ sample M d i :=
    (show 2 * r = fnE d.val x by unfold r; ring).le.trans (low (site_mem i))
  have h₂ (i : Fin M) : sample M d i ≤ R := high (site_mem i)
  have he : variation (sample M h) ≤ 1 :=
    (sample_variation M h).trans (pow_le_one₀ (norm_nonneg _) hn)
  have H := grid_dual_bound hb fit hr h₁ h₂ (sample_variation M d)
    (fun i ↦ hh (site i) (site_mem i)) he
  rw [map_smul, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 1 + ‖evE‖),
    atomic_apply]
  exact mul_le_mul_of_nonneg_left H (by positivity)

end DFT.Continuum.Torus.Bose
