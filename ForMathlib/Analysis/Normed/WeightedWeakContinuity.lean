/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import ForMathlib.Analysis.Normed.WeightedL2
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Weak limits of bounded weighted square-summable coefficients

## Main results

* `weighted_tendsto_weak` tests bounded coordinatewise limits against all Hilbert vectors.
* `weighted_tendsto_strong_of_norm` combines weak convergence with convergence of norms.
-/

namespace ForMathlib

open Filter Topology
open scoped lp ENNReal

variable {ι α : Type*} {l : Filter α} {w : ι → ℝ}
local notation "X" => ℓ²(ι, ℂ)

/-- The isometric weighted coordinates in the ordinary Hilbert space, extended
by zero outside the weighted space. -/
noncomputable def weightedCoordinates (w : ι → ℝ) (f : ι → ℂ) : X := by
  classical
  let v i := (√(w i) : ℂ) * f i
  exact if h : Memℓp v 2 then ⟨v,h⟩ else 0

/-- On the weighted domain, the vector has its prescribed coordinates and squared norm. -/
theorem weightedCoordinates_spec (hw : ∀ i, 0 ≤ w i) {f : ι → ℂ}
    (h : Summable fun i => w i * ‖f i‖^2) :
    (∀ i, weightedCoordinates w f i = (√(w i) : ℂ)*f i) ∧
    ‖weightedCoordinates w f‖^2 = ∑' i, w i * ‖f i‖^2 := by
  have hm : Memℓp (fun i => (√(w i) : ℂ)*f i) 2 := by
    rw [memℓp_gen_iff (by norm_num)]
    simpa [norm_mul,mul_pow,abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (hw _)] using h
  have hc (i : ι) : weightedCoordinates w f i = (√(w i) : ℂ)*f i := by
    simp [weightedCoordinates,hm]
  refine ⟨hc,?_⟩
  simpa [hc,norm_mul,mul_pow,abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (hw _)] using
    lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (weightedCoordinates w f)

private theorem inner_of_modes {v : α → X} {v₀ : X} {B : ℝ}
    (hb : ∀ᶠ n in l, ‖v n‖ ≤ B) (hc : ∀ i, Tendsto (fun n => v n i) l (𝓝 (v₀ i)))
    (z : X) : Tendsto (fun n => inner ℂ (v n) z) l (𝓝 (inner ℂ v₀ z)) := by
  classical
  let M := |B| + ‖v₀‖ + 1
  have hM : 0 < M := by dsimp [M]; positivity
  rw [Metric.tendsto_nhds]
  intro ε hε
  have approx := (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) z)
  obtain ⟨s,hs⟩ := ((Metric.tendsto_nhds.1 approx) (ε/(2*M)) (by positivity)).exists
  let y := ∑ i ∈ s, lp.single 2 i (z i)
  have hy : ‖z-y‖ < ε/(2*M) := by simpa only [dist_eq_norm,norm_sub_rev,y] using hs
  have mid : Tendsto (fun n => inner ℂ (v n - v₀) y) l (𝓝 0) := by
    have each (i : ι) := ((hc i).sub_const (v₀ i)).inner (tendsto_const_nhds (x := z i)) (𝕜 := ℂ)
    simpa only [y,inner_sum,lp.inner_single_right,lp.coeFn_sub,Pi.sub_apply,sub_self,
      inner_zero_left,Finset.sum_const_zero] using tendsto_finsetSum s (fun i _ => each i)
  have m := Metric.tendsto_nhds.1 mid (ε/2) (by positivity)
  filter_upwards [hb,m] with n hn hm
  rw [dist_eq_norm, ← inner_sub_left]
  have hd : ‖v n-v₀‖ ≤ M := (norm_sub_le _ _).trans (by dsimp [M]; linarith [le_abs_self B])
  have eqn : inner ℂ (v n-v₀) z = inner ℂ (v n-v₀) (z-y) + inner ℂ (v n-v₀) y := by
    rw [inner_sub_right]; abel
  have ha := (norm_inner_le_norm (𝕜 := ℂ) (v n-v₀) (z-y)).trans
    (mul_le_mul_of_nonneg_right hd (norm_nonneg _))
  have hb' := (lt_div_iff₀ (by positivity : 0 < 2*M)).1 hy
  rw [dist_zero_right] at hm
  rw [eqn]
  exact (norm_add_le _ _).trans_lt (by nlinarith only [ha,hb',hm])

/-- Coordinate convergence and a uniform weighted bound imply weak convergence,
tested against every Hilbert vector. -/
theorem weighted_tendsto_weak (hw : ∀ i, 0 ≤ w i) {f : α → ι → ℂ} {g : ι → ℂ} {B : ℝ}
    (hf : ∀ᶠ n in l, Summable (fun i => w i * ‖f n i‖^2) ∧ ∑' i, w i * ‖f n i‖^2 ≤ B)
    (hg : Summable fun i => w i * ‖g i‖^2) (hc : ∀ i, Tendsto (fun n => f n i) l (𝓝 (g i)))
    (z : X) : Tendsto (fun n => inner ℂ (weightedCoordinates w (f n)) z) l
      (𝓝 (inner ℂ (weightedCoordinates w g) z)) := by
  apply inner_of_modes (B := √B)
  · filter_upwards [hf] with n hn
    exact Real.le_sqrt_of_sq_le ((weightedCoordinates_spec hw hn.1).2.trans_le hn.2)
  · intro i
    rw [(weightedCoordinates_spec hw hg).1]
    exact ((hc i).const_mul (√(w i) : ℂ)).congr'
      (hf.mono fun n hn => ((weightedCoordinates_spec hw hn.1).1 i).symm)

/-- Radon–Riesz in a weighted square-summable space, using the weak limit tested
against the limit vector itself. -/
theorem weighted_tendsto_strong_of_norm (hw : ∀ i, 0 ≤ w i) {f : α → ι → ℂ} {g : ι → ℂ} {B : ℝ}
    (hf : ∀ᶠ n in l, Summable (fun i => w i * ‖f n i‖^2) ∧ ∑' i, w i * ‖f n i‖^2 ≤ B)
    (hg : Summable fun i => w i * ‖g i‖^2) (hc : ∀ i, Tendsto (fun n => f n i) l (𝓝 (g i)))
    (hn : Tendsto (fun n => ∑' i, w i * ‖f n i‖^2) l (𝓝 (∑' i, w i * ‖g i‖^2))) :
    Tendsto (fun n => ∑' i, w i * ‖f n i-g i‖^2) l (𝓝 0) := by
  let v := weightedCoordinates w g
  let a n := weightedCoordinates w (f n)
  have h := weighted_tendsto_weak hw hf hg hc v
  have hnorm : Tendsto (fun n => ‖a n‖^2) l (𝓝 (‖v‖^2)) := by
    rw [(weightedCoordinates_spec hw hg).2]
    exact hn.congr' (hf.mono fun n hh => (weightedCoordinates_spec hw hh.1).2.symm)
  have hre := Complex.continuous_re.continuousAt.tendsto.comp h
  change Tendsto (fun n => (inner ℂ (a n) v).re) l (𝓝 (inner ℂ v v).re) at hre
  rw [show (inner ℂ v v).re = ‖v‖^2 from inner_self_eq_norm_sq (𝕜 := ℂ) v] at hre
  have hs := (hnorm.sub (hre.const_mul 2)).add_const (‖v‖^2)
  rw [show ‖v‖^2 - 2*‖v‖^2 + ‖v‖^2 = 0 by ring] at hs
  refine hs.congr' ?_
  filter_upwards [hf] with n hh
  change ‖a n‖^2 - 2 * RCLike.re (inner ℂ (a n) v) + ‖v‖^2 = _
  rw [← norm_sub_sq (𝕜 := ℂ) (a n) v]
  have eqn : a n-v = weightedCoordinates w (f n - g) := by
    ext i
    change weightedCoordinates w (f n) i - weightedCoordinates w g i = _
    rw [(weightedCoordinates_spec hw hh.1).1,(weightedCoordinates_spec hw hg).1,
      (weightedCoordinates_spec hw (DFT.Continuum.Torus.TDDFT.summable_weighted_sub hw hh.1 hg)).1]
    exact (mul_sub _ _ _).symm
  rw [eqn,(weightedCoordinates_spec hw (DFT.Continuum.Torus.TDDFT.summable_weighted_sub hw hh.1 hg)).2]
  rfl

end ForMathlib
