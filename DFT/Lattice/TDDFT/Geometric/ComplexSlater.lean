/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.TDDFT.Geometric.Approximation

/-!
# Complex determinants at fixed site occupations

A diagonal rescaling preserves the phase of each perturbed amplitude.
Control the real part of its overlap with the unperturbed amplitude before
rescaling, so no continuity of fitted potentials is required.

## Main results

* `complex_nearby` gives geometrically regular Slater approximants to every
  normalized complex determinant with strictly interior occupations.
-/

namespace DFT.Lattice.TDDFT.Geometric

open QM.ManyBody DFT.Lattice.Fermions Filter Topology Set Matrix
open scoped ContDiff

noncomputable section

variable {M N : ℕ}

/-- Complex ordered configuration minors. -/
def minors (φ : Fin N → Fin M → ℂ) (s : Conf M N) :=
  (Matrix.of fun k j => φ j (τs s k)).det

/-- Two real arrays for the wavefunction. -/
def components (x : Conf M N → ℂ) : State (Conf M N) :=
  (fun s => (x s).re, fun s => (x s).im)

private lemma density_components (x : Conf M N → ℂ) :
    tdens occF (components x) = occupations (fun s => ‖x s‖) := by
  funext i
  simp only [tdens, Qf, Nmat, components, dotProduct, mulVec_diagonal, occupations,
    ← Finset.sum_add_distrib, Complex.sq_norm, Complex.normSq_apply]
  exact Finset.sum_congr rfl fun s _ => by ring

private lemma regular_components {x : Conf M N → ℂ} (hN : 0 < N) (hM : N < M)
    (hx : ∀ s, x s ≠ 0) : (gram occF (components x)).det ≠ 0 := by
  have h := regular_of_full hN hM (x := fun s => ‖x s‖) (fun s => norm_ne_zero_iff.mpr (hx s))
  rw [regular_iff] at h ⊢
  intro w hw
  refine h w fun s _ => hw s ?_
  by_contra! hzero
  exact hx s (Complex.ext hzero.1 hzero.2)

private def path (φ : Fin N → Fin M → ℂ) (z : ℂ) (j : Fin N) (i : Fin M) :=
  (1 - z) * φ j i + z * (i.val : ℂ) ^ j.val

private lemma analytic_minor (φ : Fin N → Fin M → ℂ) (s : Conf M N) :
    ContDiff ℂ ω (fun z => minors (path φ z) s) := by
  simp only [minors, det_apply, Matrix.of_apply, path]
  fun_prop

private lemma generic_path (φ : Fin N → Fin M → ℂ) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ s, minors (path φ z) s ≠ 0 := by
  refine eventually_all.mpr fun s => ?_
  by_contra h
  have ha : AnalyticOnNhd ℂ (fun z => minors (path φ z) s) univ :=
    (analytic_minor φ s).analyticOnNhd
  have hz := ha.eqOn_zero_of_preconnected_of_frequently_eq_zero
    isPreconnected_univ (mem_univ 0) h
  have h1 : minors (path φ 1) s = 0 := hz (mem_univ 1)
  have he : path φ 1 = fun j i => (i.val : ℂ) ^ j.val := by ext; simp [path]
  rw [he] at h1
  change (vandermonde fun k => ((τs s k).val : ℂ)).det = 0 at h1
  exact det_vandermonde_ne_zero_iff.mpr
    (fun i j heq => τs_injective s (Fin.ext (Nat.cast_injective (R := ℂ) heq))) h1

private def tilted (w : Fin M → ℝ) (x : Conf M N → ℂ) (s : Conf M N) :=
  (Real.exp (energy w s) : ℂ) * x s

private lemma tilted_minors (w : Fin M → ℝ) (φ : Fin N → Fin M → ℂ) :
    minors (fun j i => (Real.exp (w i) : ℂ) * φ j i) = tilted w (minors φ) := by
  funext s
  unfold minors tilted
  rw [show energy w s = ∑ k, w (τs s k) from (sum_tau s w).symm, Real.exp_sum,
    Complex.ofReal_prod]
  exact det_mul_column (fun k => (Real.exp (w (τs s k)) : ℂ))
    (Matrix.of fun k j => φ j (τs s k))

private lemma tilted_norm (w : Fin M → ℝ) (x : Conf M N → ℂ) :
    (fun s => ‖tilted w x s‖) = scale w (fun s => ‖x s‖) := by
  funext s
  rw [tilted, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  rfl

private def overlap (a b : ℂ) : ℝ := a.re * b.re + a.im * b.im

private lemma overlap_diag (a : ℂ) : overlap a a = ‖a‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; rfl

private lemma compare {x q : Conf M N → ℂ} {w : Fin M → ℝ} {η : ℝ} (he : η ≤ 1)
    (hx : ∑ s, ‖x s‖ ^ 2 = 1) (hq : ∑ s, ‖q s‖ ^ 2 ≤ 1 + η)
    (hc : ∀ s, (1 - η) * ‖x s‖ ^ 2 ≤ overlap (x s) (q s))
    (hy : ∑ s, scale w (fun c => ‖q c‖) s ^ 2 = 1)
    (hr : occupations (scale w (fun c => ‖q c‖)) = occupations (fun c => ‖x c‖)) :
    ∑ s, ‖tilted w q s - x s‖ ^ 2 ≤ 3 * η := by
  have h := overlap_bound (z := fun s => overlap (x s) (q s)) he hx hq hc hy hr
  have heq (s : Conf M N) : ‖tilted w q s - x s‖ ^ 2 =
      ‖tilted w q s‖ ^ 2 + ‖x s‖ ^ 2 - 2 * (overlap (x s) (q s) * Real.exp (energy w s)) := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      tilted, overlap, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hn : ∑ s, ‖tilted w q s‖ ^ 2 = 1 := by
    simpa only [← tilted_norm] using hy
  simp_rw [heq]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hx, hn,
    show (1 : ℝ) + 1 = 2 by norm_num]
  exact h

/-- Approximation in the many-body norm while keeping the site occupations exact. -/
theorem complex_nearby (hN : 0 < N) (hM : N < M) (φ : Fin N → Fin M → ℂ)
    (hx : ∑ s, ‖minors φ s‖ ^ 2 = 1)
    (hr : ∀ i, 0 < tdens occF (components (minors φ)) i ∧
      tdens occF (components (minors φ)) i < 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : Fin N → Fin M → ℂ, (∀ s, minors ψ s ≠ 0) ∧ (∑ s, ‖minors ψ s‖ ^ 2) = 1 ∧
      tdens occF (components (minors ψ)) = tdens occF (components (minors φ)) ∧
      (gram occF (components (minors ψ))).det ≠ 0 ∧
      ∑ s, ‖minors ψ s - minors φ s‖ ^ 2 < ε := by
  let η := min (ε / 4) 1
  have he : 0 < η := by unfold η; positivity
  have hsmall : 3 * η < ε := by linarith [show η ≤ ε / 4 from min_le_left _ _]
  let x := minors φ
  let q (t : ℂ) := minors (path φ t)
  have hz : q 0 = x := congrArg minors (show path φ 0 = φ by ext; simp [path])
  have hc (s : Conf M N) : Continuous (fun t => q t s) := (analytic_minor φ s).continuous
  have hm : Continuous (fun t => ∑ s, ‖q t s‖ ^ 2) :=
    continuous_finsetSum _ fun s _ => (hc s).norm.pow 2
  have hmass : ∀ᶠ t in 𝓝 (0 : ℂ), ∑ s, ‖q t s‖ ^ 2 < 1 + η :=
    hm.continuousAt.eventually (gt_mem_nhds (by
      change ∑ s, ‖q 0 s‖ ^ 2 < 1 + η
      rw [hz]
      exact hx.trans_lt (by linarith)))
  have hb : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ s, (1 - η) * ‖x s‖ ^ 2 ≤ overlap (x s) (q t s) := by
    refine eventually_all.mpr fun s => ?_
    by_cases h : x s = 0
    · simp [h, overlap]
    have hu : (1 - η) * ‖x s‖ ^ 2 < overlap (x s) (q 0 s) := by
      rw [hz, overlap_diag]
      nlinarith [mul_pos he (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr h))]
    have hcont : Continuous (fun t => overlap (x s) (q t s)) := by
      unfold overlap
      exact (continuous_const.mul (Complex.continuous_re.comp (hc s))).add
        (continuous_const.mul (Complex.continuous_im.comp (hc s)))
    exact (hcont.continuousAt.eventually (lt_mem_nhds hu)).mono fun _ h' => h'.le
  obtain ⟨t, hq, ht, hbt⟩ :=
    ((generic_path φ).and ((hmass.and hb).filter_mono nhdsWithin_le_nhds)).exists
  have hs : ∑ i, occupations (fun s => ‖x s‖) i = N := by
    unfold occupations
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, sum_occF, ← Finset.sum_mul, show ∑ s, ‖x s‖ ^ 2 = 1 from hx,
      one_mul]
  simp only [density_components] at hr
  obtain ⟨w, hw⟩ := fit hN hM hr hs (x := fun s => ‖q t s‖)
    (fun s => norm_ne_zero_iff.mpr (hq s))
  have hy : ∑ s, scale w (fun s => ‖q t s‖) s ^ 2 = 1 :=
    normalized_of_occupations hN (hw ▸ hs)
  have hfull (s : Conf M N) : tilted w (q t) s ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne') (hq s)
  refine ⟨fun j i => (Real.exp (w i) : ℂ) * path φ t j i, ?_⟩
  rw [tilted_minors]
  refine ⟨hfull, ?_, ?_, regular_components hN hM hfull,
    (compare (min_le_right _ _) hx ht.le hbt hy hw).trans_lt hsmall⟩
  · simpa only [← tilted_norm] using hy
  · rw [density_components, density_components, tilted_norm]
    exact hw

end

end DFT.Lattice.TDDFT.Geometric
