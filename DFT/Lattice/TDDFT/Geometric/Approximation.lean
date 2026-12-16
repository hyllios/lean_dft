/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.TDDFT.Geometric.Scaling
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Regular real Slater determinants are dense at fixed interior occupations

Perturb the orbital matrix towards a Vandermonde system. Each minor is
analytic and is nonzero at the far endpoint. Refit the density by a positive
diagonal scaling. The overlap estimate controls the refitted state without
assuming boundedness of the scaling potentials.

## Main results

* `cost_bound` controls the squared error after exponential scaling.
* `nearby_slater` produces full-support determinants arbitrarily close to
  the prescribed determinant with no change in density.
-/

namespace DFT.Lattice.TDDFT.Geometric

open QM.ManyBody DFT.Lattice.Fermions Filter Topology Set
open scoped ContDiff

noncomputable section

variable {M N : ℕ}

private lemma average (w : Fin M → ℝ) (x : Conf M N → ℝ) :
    ∑ s, x s ^ 2 * energy w s = ∑ i, w i * occupations x i := by
  simp only [energy, occupations, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- A bound on the overlap deficit independent of the size of the
multipliers. Only a one-sided comparison on the original support is required. -/
theorem overlap_bound {x q z : Conf M N → ℝ} {w : Fin M → ℝ} {η : ℝ} (he : η ≤ 1)
    (hx : ∑ s, x s ^ 2 = 1) (hq : ∑ s, q s ^ 2 ≤ 1 + η)
    (hc : ∀ s, (1 - η) * x s ^ 2 ≤ z s)
    (hy : ∑ s, scale w q s ^ 2 = 1) (hr : occupations (scale w q) = occupations x) :
    2 - 2 * ∑ s, z s * Real.exp (energy w s) ≤ 3 * η := by
  let y := scale w q
  have ht (s : Conf M N) : y s ^ 2 - 2 * (y s ^ 2 * energy w s) ≤ q s ^ 2 := by
    have hu := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(energy w s + energy w s)))
      (sq_nonneg (y s))
    have hv : y s ^ 2 * Real.exp (-(energy w s + energy w s)) = q s ^ 2 := by
      unfold y scale
      rw [mul_pow, sq (Real.exp _), ← Real.exp_add, mul_right_comm, ← Real.exp_add,
        add_neg_cancel, Real.exp_zero, one_mul]
    rw [hv] at hu
    linarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun s _ => ht s)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, average, show occupations y = _ from hr,
    ← average, show ∑ s, y s ^ 2 = 1 from hy] at hsum
  have hov (s : Conf M N) :
      (1 - η) * (x s ^ 2 * energy w s + x s ^ 2) ≤ z s * Real.exp (energy w s) := by
    calc
      _ = (1 - η) * x s ^ 2 * (energy w s + 1) := by ring
      _ ≤ (1 - η) * x s ^ 2 * Real.exp (energy w s) :=
        mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (mul_nonneg (sub_nonneg.mpr he)
          (sq_nonneg _))
      _ ≤ z s * Real.exp (energy w s) :=
        mul_le_mul_of_nonneg_right (hc s) (Real.exp_pos _).le
  have hb := Finset.sum_le_sum (s := Finset.univ) fun s _ => hov s
  rw [← Finset.mul_sum, Finset.sum_add_distrib, hx] at hb
  have hlow : -(η / 2) ≤ ∑ s, x s ^ 2 * energy w s := by linarith
  have hv := mul_le_mul_of_nonneg_left hlow (sub_nonneg.mpr he)
  nlinarith [sq_nonneg η]

/-- A bound on the actual change of amplitudes independent of the size of the
multipliers. Only a one-sided comparison on the original support is required. -/
theorem cost_bound {x q : Conf M N → ℝ} {w : Fin M → ℝ} {η : ℝ} (he : η ≤ 1)
    (hx : ∑ s, x s ^ 2 = 1) (hq : ∑ s, q s ^ 2 ≤ 1 + η)
    (hc : ∀ s, (1 - η) * x s ^ 2 ≤ x s * q s)
    (hy : ∑ s, scale w q s ^ 2 = 1) (hr : occupations (scale w q) = occupations x) :
    ∑ s, (scale w q s - x s) ^ 2 ≤ 3 * η := by
  simp_rw [show ∀ s, (scale w q s - x s) ^ 2 =
    scale w q s ^ 2 + x s ^ 2 - 2 * (x s * scale w q s) from fun s => by ring]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hx, hy]
  have h := overlap_bound (z := fun s => x s * q s) he hx hq hc hy hr
  rw [show (1 : ℝ) + 1 = 2 by norm_num]
  simpa only [scale, mul_assoc, mul_comm, mul_left_comm] using h

private def line (φ : Fin N → Fin M → ℝ) (t : ℝ) (j : Fin N) (i : Fin M) :=
  (1 - t) * φ j i + t * seed N M j i

private lemma minor (φ : Fin N → Fin M → ℝ) (s : Conf M N) :
    ContDiff ℝ ω (fun t => slaterC (line φ t) s) := by
  simp only [slaterC, slater, Matrix.det_apply, Matrix.of_apply, line]
  fun_prop

private lemma generic_line (φ : Fin N → Fin M → ℝ) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ s, slaterC (line φ t) s ≠ 0 := by
  refine eventually_all.mpr fun s => ?_
  by_contra h
  have ha : AnalyticOnNhd ℝ (fun t => slaterC (line φ t) s) univ :=
    (minor φ s).analyticOnNhd
  have hz := ha.eqOn_zero_of_preconnected_of_frequently_eq_zero
    isPreconnected_univ (mem_univ 0) h
  have he : line φ 1 = seed N M := by ext; simp [line]
  exact seed_ne s (by simpa only [he, Pi.zero_apply] using hz (mem_univ 1))

/-- Approximation in the physical squared norm at exactly fixed density. -/
theorem nearby_slater (hN : 0 < N) (hM : N < M) (φ : Fin N → Fin M → ℝ)
    (hx : ∑ s, slaterC φ s ^ 2 = 1)
    (hr : ∀ i, 0 < occupations (slaterC φ) i ∧ occupations (slaterC φ) i < 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : Fin N → Fin M → ℝ, (∀ s, slaterC ψ s ≠ 0) ∧ (∑ s, slaterC ψ s ^ 2) = 1 ∧
      tdens occF (slaterC ψ, 0) = tdens occF (slaterC φ, 0) ∧
      (gram occF (slaterC ψ, 0)).det ≠ 0 ∧ ∑ s, (slaterC ψ s - slaterC φ s) ^ 2 < ε := by
  let η := min (ε / 4) 1
  have he : 0 < η := by unfold η; positivity
  have hsmall : 3 * η < ε := by linarith [show η ≤ ε / 4 from min_le_left _ _]
  let x := slaterC φ
  let q (t : ℝ) := slaterC (line φ t)
  have hz : q 0 = x := congrArg slaterC (show line φ 0 = φ by ext; simp [line])
  have hc (s : Conf M N) : Continuous (fun t => q t s) := (minor φ s).continuous
  have hm : Continuous (fun t => ∑ s, q t s ^ 2) :=
    continuous_finsetSum _ fun s _ => (hc s).pow 2
  have hmass : ∀ᶠ t in 𝓝 (0 : ℝ), ∑ s, q t s ^ 2 < 1 + η :=
    hm.continuousAt.eventually (gt_mem_nhds (by
      change ∑ s, q 0 s ^ 2 < 1 + η
      rw [hz]
      exact hx.trans_lt (by linarith)))
  have hb : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ s, (1 - η) * x s ^ 2 ≤ x s * q t s := by
    refine eventually_all.mpr fun s => ?_
    by_cases h : x s = 0
    · simp [h]
    have hu : (1 - η) * x s ^ 2 < x s * q 0 s := by
      rw [hz]
      nlinarith [mul_pos he (sq_pos_of_ne_zero h)]
    exact ((continuous_const.mul (hc s)).continuousAt.eventually (lt_mem_nhds hu)).mono
      fun _ h' => h'.le
  obtain ⟨t, hq, ht, hbt⟩ :=
    ((generic_line φ).and ((hmass.and hb).filter_mono nhdsWithin_le_nhds)).exists
  have hs : ∑ i, occupations x i = N := by
    unfold occupations
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, sum_occF, ← Finset.sum_mul, show ∑ s, x s ^ 2 = 1 from hx, one_mul]
  obtain ⟨w, hw⟩ := fit hN hM hr hs hq
  have hy : ∑ s, scale w (q t) s ^ 2 = 1 :=
    normalized_of_occupations hN (hw ▸ hs)
  have hfull (s : Conf M N) : scale w (q t) s ≠ 0 :=
    mul_ne_zero (Real.exp_pos _).ne' (hq s)
  refine ⟨fun j i => Real.exp (w i) * line φ t j i, ?_⟩
  rw [scale_slater, tdens_real, tdens_real]
  exact ⟨hfull, hy, hw, regular_of_full hN hM hfull,
    (cost_bound (min_le_right _ _) hx ht.le hbt hy hw).trans_lt hsmall⟩

end

end DFT.Lattice.TDDFT.Geometric
