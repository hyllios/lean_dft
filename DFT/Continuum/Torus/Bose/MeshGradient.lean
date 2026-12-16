/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.Bose.Mesh
import DFT.Continuum.Line.GroundState.Neumann.Orbitals.Spec

/-!
# Convergence of sampled Dirichlet forms on the ring

## Main results

* `gradient_limit` proves convergence of finite difference energies for H¹ samples.
* `bilinear_limit` identifies the kinetic contribution to the weak source.
-/

noncomputable section

namespace DFT.Continuum.Torus.Bose

open MeasureTheory Set ForMathlib SturmLiouville DFT.Continuum.Line.GroundState
open DFT.Continuum.Torus.GroundState DFT.Lattice.Bridge.BoseLattice QM.ManyBody.Torus.Ring

variable {M : ℕ} [NeZero M] {β : ℝ}

open Filter Topology Real

private lemma cell_error {f w : ℝ → ℝ} (hf : H1N f) {δ a b m : ℝ}
    (hm : 0 < m) (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) (hlen : b - a = 1 / m)
    (hi : IntervalIntegrable (fun x ↦ 2 * (deriv f x - w x) ^ 2 + 2 * δ ^ 2) volume a b)
    (close : ∀ t ∈ Icc a b, |w t - w a| ≤ δ) :
    (∫ t in a..b, deriv f t ^ 2) - m * (f b - f a) ^ 2 ≤
      ∫ t in a..b, 2 * (deriv f t - w t) ^ 2 + 2 * δ ^ 2 := by
  have hc : AbsolutelyContinuousOnInterval f a b := hf.1.mono (by
    rw [uIcc01, uIcc_of_le hab]; exact Icc_subset_Icc ha hb)
  have he : IntervalIntegrable (fun t ↦ deriv f t ^ 2) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr
      (IntegrableOn.mono_set hf.int_dsq (Ioo_subset_Ioo ha hb))
  have hl := hc.intervalIntegrable_deriv.const_mul (2 * w a)
  have H := intervalIntegral.integral_mono_on hab
    ((he.sub hl).add (intervalIntegrable_const (c := w a ^ 2))) hi (by
      intro t ht
      have hw := (sq_le_sq.mpr (le_trans (close t ht) (le_abs_self δ)))
      nlinarith [sq_nonneg (deriv f t - w t - (w t - w a))])
  rw [intervalIntegral.integral_add (he.sub hl) intervalIntegrable_const,
    intervalIntegral.integral_sub he hl, intervalIntegral.integral_const_mul,
    hc.integral_deriv_eq_sub, intervalIntegral.integral_const, smul_eq_mul, hlen] at H
  refine le_trans ?_ H
  have h := div_nonneg (sq_nonneg (m * (f b - f a) - w a)) hm.le
  field_simp
  field_simp at h
  nlinarith

private lemma approximation (g : periodicSpace) {δ : ℝ} (hδ : 0 < δ) :
    ∃ e : H1E, Integrable (fun x ↦ (deriv (fnE g.val) x - fnE e x) ^ 2) vol01 ∧
      (∫ x, (deriv (fnE g.val) x - fnE e x) ^ 2 ∂vol01) < δ ^ 2 := by
  obtain ⟨e, he⟩ := denseRange_JE.exists_dist_lt g.val.snd hδ
  rw [dist_eq_norm] at he
  let z := g.val.snd - JE e
  have eq : (fun x ↦ (z x) ^ 2) =ᵐ[vol01] fun x ↦ (deriv (fnE g.val) x - fnE e x) ^ 2 := by
    have H := dN_ae (h1N_fnE g.val)
    rw [dN_fnE] at H
    filter_upwards [H, JE_ae e, Lp.coeFn_sub g.val.snd (JE e)] with x hx hy hz
    simp only [z, hz, Pi.sub_apply, hx, hy]
  refine ⟨e, ((Lp.memLp z).integrable_sq).congr eq, ?_⟩
  rw [← integral_congr_ae eq]
  have h : ‖z‖ ^ 2 = ∫ x, z x ^ 2 ∂vol01 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp [sq]
  rw [← h]
  exact pow_lt_pow_left₀ he (norm_nonneg _) (by decide)

theorem gradient_limit {m : ℕ → ℕ} [∀ j, NeZero (m j)] (hm : Tendsto m atTop atTop)
    (g : periodicSpace) :
    Tendsto (fun j ↦ variation (sample (m j) g)) atTop (𝓝 (‖g.val.snd‖ ^ 2)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  let δ := √(ε / 4)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨e, hi, he⟩ := approximation g hδ
  let f := fnE g.val
  let w := fnE e
  let E (x) := 2 * (deriv f x - w x) ^ 2 + 2 * δ ^ 2
  have int : Integrable E vol01 := (hi.const_mul 2).add (integrable_const _)
  have small : (∫ x, E x ∂vol01) < ε := by
    unfold E
    rw [integral_add (hi.const_mul 2) (integrable_const _), integral_const_mul]
    have h : (∫ _ : ℝ, 2 * δ ^ 2 ∂vol01) = 2 * δ ^ 2 := by simp
    rw [h]
    change 2 * (∫ x, (deriv (fnE g.val) x - fnE e x) ^ 2 ∂vol01) + 2 * δ ^ 2 < ε
    linarith [show δ ^ 2 = ε / 4 from Real.sq_sqrt (by positivity)]
  obtain ⟨η, hη, cont⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (continuousOn_fnE e)) δ hδ
  filter_upwards [((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp hm).eventually
    (gt_mem_nhds hη)] with j hj
  let N := m j
  have hN : 0 < (N : ℝ) := by exact_mod_cast NeZero.pos (m j)
  let a (k : ℕ) := (k : ℝ) / N
  have inc (k : ℕ) : a k ≤ a (k + 1) :=
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hN.le
  have low (k : ℕ) : 0 ≤ a k := by unfold a; positivity
  have up (k : ℕ) (hk : k < N) : a (k + 1) ≤ 1 :=
    (div_le_one hN).mpr (by exact_mod_cast hk)
  have onCell {u : ℝ → ℝ} (hu : Integrable u vol01) (k) (hk : k < N) :
      IntervalIntegrable u volume (a k) (a (k + 1)) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (inc k)).mpr
      (IntegrableOn.mono_set hu (Ioo_subset_Ioo (low k) (up k hk)))
  have total {u : ℝ → ℝ} (hu : Integrable u vol01) :
      (∑ i : Fin N, ∫ t in a i.val..a (i.val + 1), u t) = ∫ t, u t ∂vol01 := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ ∫ t in a k..a (k + 1), u t),
      intervalIntegral.sum_integral_adjacent_intervals (onCell hu), show a 0 = 0 by simp [a],
      show a N = 1 by simp [a, hN.ne'], intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo]
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (sample_variation_gradient _ _)), neg_sub]
  refine lt_of_le_of_lt ?_ small
  rw [← kinM_fnE, kinM, ← total (h1N_fnE g.val).int_dsq, ← total int,
    variation, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have len : a (i.val + 1) - a i.val = 1 / N := by unfold a; push_cast; ring
  rw [next_sample, ← Nat.cast_one (R := ℝ), ← Nat.cast_add]
  apply cell_error (h1N_fnE g.val) hN (low _) (up _ i.isLt) (inc _) len (onCell int _ i.isLt)
  intro t ht
  have sub := Icc_subset_Icc (low i.val) (up _ i.isLt)
  have H := cont t (sub ht) (a i.val) (sub (left_mem_Icc.mpr (inc _))) (by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
    exact (sub_le_sub_right ht.2 _).trans_lt (len.trans_lt hj))
  rw [Real.dist_eq] at H
  exact H.le

theorem bilinear_limit {m : ℕ → ℕ} [∀ j, NeZero (m j)] (hm : Tendsto m atTop atTop)
    (f g : periodicSpace) :
    Tendsto (fun j ↦ (m j : ℝ) * (∑ i, (sample (m j) f (i + 1) - sample (m j) f i) *
      (sample (m j) g (i + 1) - sample (m j) g i))) atTop (𝓝 (inner ℝ f.val.snd g.val.snd)) := by
  have H := (((gradient_limit hm (f + g)).sub (gradient_limit hm f)).sub
    (gradient_limit hm g)).div_const 2
  rw [show (f + g).val.snd = f.val.snd + g.val.snd from rfl, norm_add_sq_real,
    show (‖f.val.snd‖ ^ 2 + 2 * inner ℝ f.val.snd g.val.snd + ‖g.val.snd‖ ^ 2 -
      ‖f.val.snd‖ ^ 2 - ‖g.val.snd‖ ^ 2) / 2 = inner ℝ f.val.snd g.val.snd by ring] at H
  refine H.congr fun j ↦ ?_
  have h (i : Fin (m j)) : sample (m j) (f + g) i =
      sample (m j) f i + sample (m j) g i := fnE_add _ _ (site_mem i)
  simp only [variation, h, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

end DFT.Continuum.Torus.Bose
