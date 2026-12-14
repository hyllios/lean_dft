/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import QM.ManyBody.Torus.Ring.GridComparison
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import QM.ManyBody.Torus.Ring.GridConsistency

/-!
# Continuum limit of the one-particle ring ground state

## Main results

* `grid_ground_limit` proves existence on every mesh and convergence of both the
  minimum and the density, uniformly over sites and complex minimizers.
-/

public section

open Filter Topology MeasureTheory Set Function

namespace QM.ManyBody.Torus.Ring

variable {m : ℕ} {u V : ℝ → ℝ} {E : ℝ}

private theorem site_mem (j : Fin m) : site j ∈ Icc (0 : ℝ) 1 := by
  have hm := j.pos
  exact ⟨by unfold site; positivity, (div_le_one (by positivity : 0 < (m : ℝ))).mpr
    (by exact_mod_cast j.isLt.le)⟩

private theorem next_site (hp : Periodic u 1) (j : Fin m) :
    u (site (finRotate m j)) = u (site j + 1 / m) := by
  cases m with
  | zero => exact Fin.elim0 j
  | succ n =>
    by_cases h : j = Fin.last n
    · subst j
      rw [finRotate_last, show site (0 : Fin (n + 1)) = 0 by simp [site],
        show site (Fin.last n) + 1 / ((n + 1 : ℕ) : ℝ) = 0 + 1 by
          simp only [site, Fin.val_last, Nat.cast_add, Nat.cast_one, zero_add]; field_simp]
      exact (hp 0).symm
    · unfold site
      rw [coe_finRotate_of_ne_last h, Nat.cast_add, Nat.cast_one, add_div]

private theorem prev_site (hp : Periodic u 1) (j : Fin m) :
    u (site ((finRotate m).symm j)) = u (site j - 1 / m) := by
  have h : Periodic (fun x => u (x - 1 / m)) 1 := fun x => by
    dsimp only
    rw [add_sub_right_comm, hp]
  simpa only [Equiv.apply_symm_apply, add_sub_cancel_right] using
    (next_site h ((finRotate m).symm j)).symm

private theorem path_bound {n : ℕ} (z : Fin (n + 1) → ℂ) (i : Fin (n + 1)) :
    ‖z i - z 0‖ ≤ ∑ j, ‖z (finRotate _ j) - z j‖ := by
  let g (k : ℕ) := z (Fin.ofNat (n + 1) k)
  have hg : g i.val = z i := by
    simp [g]
  calc
    _ = ‖∑ k ∈ Finset.range i.val, (g (k + 1) - g k)‖ := by
      rw [Finset.sum_range_sub, hg, show g 0 = z 0 by simp [g]]
    _ ≤ ∑ k ∈ Finset.range i.val, ‖g (k + 1) - g k‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range (n + 1), ‖g (k + 1) - g k‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono i.isLt.le)
        (fun _ _ _ => norm_nonneg _)
    _ = _ := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [g, Fin.ofNat_val_eq_self, finRotate_apply, ← Fin.add_ofNat]
      rfl

private theorem oscillation (z : Fin m → ℂ) {a η : ℝ} (ha : 0 < a) (hη : 0 < η)
    (h : a ^ 2 * (m * ∑ i, ‖z (finRotate m i) - z i‖ ^ 2) ≤ 2 * (a ^ 2 * η ^ 2 / 8))
    (i j : Fin m) : ‖z i‖ - ‖z j‖ ≤ η := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ n =>
    let d (k) := ‖z (finRotate _ k) - z k‖
    have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin (n + 1) => (1 : ℝ)) d
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ,
      Fintype.card_fin] at hc
    have hb : (∑ k, d k) ^ 2 ≤ (η / 2) ^ 2 := by
      refine hc.trans ((mul_le_mul_iff_right₀ (sq_pos_of_pos ha)).mp ?_)
      linarith only [h]
    have hs : (∑ k, d k) ≤ η / 2 := by nlinarith
    have hi : ‖z i - z 0‖ ≤ η / 2 := (path_bound z i).trans hs
    have hj : ‖z j - z 0‖ ≤ η / 2 := (path_bound z j).trans hs
    linarith [(abs_le.mp ((abs_norm_sub_norm_le _ _).trans hi)).2,
      (abs_le.mp ((abs_norm_sub_norm_le _ _).trans hj)).1]

private theorem local_consistency (hu : ContDiff ℝ 2 u) (hp : Periodic u 1)
    (he : ∀ x, -deriv (deriv u) x + V x * u x = E * u x)
    {a : ℝ} (ha : 0 < a) (hl : ∀ x ∈ Icc (0 : ℝ) 1, a ≤ u x)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ j : Fin m, |localEnergy V (u ∘ site) j - E| ≤ ε := by
  filter_upwards [uniform_second_difference hu (mul_pos hε ha)] with m h j
  have hj := hl _ (site_mem j)
  have hj' := ha.trans_le hj
  let d := (m : ℝ) ^ 2 * (u (site j + 1 / m) - 2 * u (site j) + u (site j - 1 / m))
  have eq : localEnergy V (u ∘ site) j - E = (deriv (deriv u) (site j) - d) / u (site j) := by
    simp only [localEnergy, comp_apply, next_site hp, prev_site hp, d]
    field_simp
    linarith only [he (site j)]
  rw [eq, abs_div, abs_of_pos hj', div_le_iff₀ hj', abs_sub_comm]
  exact (h _ (site_mem j)).trans (mul_le_mul_of_nonneg_left hj hε.le)

private theorem ratio_near_one {w : Fin m → ℝ} (hw : ∀ i, 0 < w i)
    {f : Fin m → ℂ} (hf : GridGround V f) (hm : 0 < m)
    {η : ℝ} (hη : 0 < η)
    (hlo : (1 - η) ^ 2 * ((∑ i, w i ^ 2) / m) < 1)
    (hhi : 1 < (1 + η) ^ 2 * ((∑ i, w i ^ 2) / m))
    (hosc : ∀ i j, ‖ratio w f i‖ - ‖ratio w f j‖ ≤ η) (j : Fin m) :
    |‖ratio w f j‖ - 1| ≤ 2 * η := by
  let z := ratio w f
  have hm' : 0 < (m : ℝ) := by positivity
  have mass : (∑ i, ‖z i‖ ^ 2 * w i ^ 2) = (m : ℝ) := by
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hf.1
    rw [show z i = f i / (w i : ℂ) from rfl, norm_div, div_pow, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, div_mul_cancel₀ _ (pow_ne_zero _ (hw i).ne')]
  rw [← mul_div_assoc, div_lt_one hm', ← mass, Finset.mul_sum] at hlo
  rw [← mul_div_assoc, one_lt_div hm', ← mass, Finset.mul_sum] at hhi
  apply abs_le.mpr
  constructor
  · by_contra! h
    apply hlo.not_ge
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact pow_le_pow_left₀ (norm_nonneg _) (by unfold z; linarith [hosc i j]) _
  · by_contra! h
    apply hhi.not_ge
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact pow_le_pow_left₀ (by positivity) (by unfold z; linarith [hosc j i]) _

private theorem mesh_mass (hu : Continuous u) (hn : (∫ x in (0 : ℝ)..1, u x ^ 2) = 1)
    {η : ℝ} (hη : 0 < η) (hη' : η < 1) :
    ∀ᶠ m : ℕ in atTop,
      (1 - η) ^ 2 * ((∑ i : Fin m, u (site i) ^ 2) / m) < 1 ∧
      1 < (1 + η) ^ 2 * ((∑ i : Fin m, u (site i) ^ 2) / m) := by
  have ht := grid_mean_tendsto (g := fun x => u x ^ 2) (hu.pow 2)
  rw [hn] at ht
  have hl : (1 - η) ^ 2 * 1 < 1 := by nlinarith
  have hh : 1 < (1 + η) ^ 2 * 1 := by nlinarith
  exact ((ht.const_mul _).eventually (gt_mem_nhds hl)).and
    ((ht.const_mul _).eventually (lt_mem_nhds hh))

private theorem density_error {w : Fin m → ℝ} {f : Fin m → ℂ} {B ε : ℝ} (j : Fin m)
    (hj : 0 < w j) (hb : w j ≤ B)
    (h : |‖ratio w f j‖ ^ 2 - 1| < ε / B ^ 2) :
    |‖f j‖ ^ 2 - w j ^ 2| < ε := by
  have hB := hj.trans_le hb
  have eq : ‖f j‖ ^ 2 - w j ^ 2 = (‖ratio w f j‖ ^ 2 - 1) * w j ^ 2 := by
    rw [ratio, norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      sub_mul, div_mul_cancel₀ _ (pow_ne_zero _ hj.ne'), one_mul]
  rw [eq, abs_mul, abs_of_nonneg (sq_nonneg (w j))]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hj.le hb 2) (abs_nonneg _))
    ((lt_div_iff₀ (by positivity : 0 < B ^ 2)).mp h)

/-- For a positive periodic normalized classical orbital, the discrete minimum tends
to its energy and the densities of all grid minimizers converge uniformly at the sites. -/
theorem grid_ground_limit (_hV : Continuous V) (_hper : Periodic V 1)
    (hu : ContDiff ℝ 2 u) (hp : Periodic u 1) (hpos : ∀ x, 0 < u x)
    (hn : (∫ x in (0 : ℝ)..1, u x ^ 2) = 1)
    (he : ∀ x, -deriv (deriv u) x + V x * u x = E * u x) :
    (∀ m : ℕ, 0 < m → ∃ f : Fin m → ℂ, GridGround V f) ∧
      ∀ ε > (0 : ℝ), ∀ᶠ m : ℕ in atTop, ∀ f : Fin m → ℂ, GridGround V f →
        |gridEnergy V f - E| < ε ∧ ∀ j, |‖f j‖ ^ 2 - u (site j) ^ 2| < ε := by
  refine ⟨fun m _ => exists_gridGround V m, fun ε hε => ?_⟩
  have hI : (Icc (0 : ℝ) 1).Nonempty := nonempty_Icc.mpr zero_le_one
  obtain ⟨x, _, hx⟩ := isCompact_Icc.exists_isMinOn hI hu.continuous.continuousOn
  obtain ⟨y, _, hy⟩ := isCompact_Icc.exists_isMaxOn hI hu.continuous.continuousOn
  have ha := hpos x
  have hB := hpos y
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp
    (show ContinuousAt (fun t : ℝ => t ^ 2) 1 from (continuous_id.pow 2).continuousAt)
    (ε / u y ^ 2) (by positivity)
  let η := min (δ / 4) (1 / 2)
  have hη : 0 < η := by unfold η; positivity
  have hη' : η < 1 := (min_le_right _ _).trans_lt (by norm_num)
  let τ := min (ε / 2) (u x ^ 2 * η ^ 2 / 8)
  have hτ : 0 < τ := by unfold τ; positivity
  filter_upwards [eventually_gt_atTop 0, mesh_mass hu.continuous hn hη hη',
    local_consistency hu hp he ha (fun _ h => hx h) hτ] with m hm hmass herr f hf
  let w : Fin m → ℝ := u ∘ site
  obtain ⟨hE, hD⟩ := grid_comparison (u := w) ha (fun i => hx (site_mem i)) hf hm herr
  refine ⟨hE.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hε)), fun j => ?_⟩
  have ho := oscillation (ratio w f) ha hη
    (hD.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)))
  have hr := ratio_near_one (w := w) (fun i => hpos _) hf hm hη hmass.1 hmass.2 ho j
  apply density_error (w := w) j (hpos _) (show w j ≤ u y from hy (site_mem j))
  have hs : dist ‖ratio w f j‖ (1 : ℝ) < δ := by
    rw [Real.dist_eq]
    exact hr.trans_lt (by linarith [show η ≤ δ / 4 from min_le_left _ _])
  simpa only [Real.dist_eq, one_pow] using hd hs

end QM.ManyBody.Torus.Ring
