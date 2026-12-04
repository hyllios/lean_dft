/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis, Codex
-/
import ForMathlib.Analysis.Calculus.UniformDerivWithin
import DFT.Continuum.Torus.TimeDependent.Current.Ring.Galerkin.Compactness
import DFT.Continuum.Torus.TimeDependent.Current.Ring.Galerkin.StateStability

/-!
# Identification of the nonlinear ring fields in the limit

Uniform mixed convergence of the states and uniform convergence of both real
coordinates identify the projected scalar multipliers in L² and the circulating
drive as a real-valued function, uniformly up to both endpoints of the interval.
-/

open QM.ManyBody.Torus QM.ManyBody.Torus.Ring

namespace DFT.Continuum.Torus.TimeDependent.Current.Ring

open DFT.Continuum.Torus.TDDFT QM.ManyBody.Torus
open DFT.Continuum.Torus.TDDFT.RingCurrent QM.ManyBody.Torus.Ring
open DFT.Continuum.Torus.TimeDependent.Density

open Set Metric Filter Topology ForMathlib

variable {N : ℕ} [NeZero N] {fermionic : Bool} {ι : Type}
variable {b : HilbertBasis ι ℂ (exchangeSector N 1 fermionic)} {E : ι → ℝ}
variable {hf : ∀ L : ℝ, {i | E i ≤ L}.Finite} {w : Fn 1} {u : ℝ → Inputs}
variable {x₀ : exchangeSector N 1 fermionic} {a₀ τ C : ℝ}
variable {f : CutoffFamily b E hf w u x₀ a₀ τ C}

noncomputable def CutoffLimit.scalar (d : CutoffLimit f) (t : ℝ) : Fn 1 :=
  ((u t).translate (d.coord t).2).scalar w (d.coord t).1 (d.state t).val

noncomputable def CutoffLimit.rate (d : CutoffLimit f) (t : ℝ) : ℝ :=
  ((u t).translate (d.coord t).2).rate w (d.coord t).1 (d.state t).val

set_option maxHeartbeats 800000 in -- Compare the cutoff subtypes and the limiting sector state.
/-- The coupled feedback in the limit is the prescribed-data feedback evaluated on
the limit state, circulation and displacement. -/
theorem CutoffLimit.uniform_fields (d : CutoffLimit f) (hw : VeeAssumption w)
    (he : ∀ i, MemHsN 2 (b i).val ∧ hamAct w 0 (b i).val = (E i : ℂ) • (b i).val)
    {c B : ℝ} (hc : 0 < c) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hu : ∀ t ∈ Icc 0 τ, (u t).Regular c B) :
    ∀ ε > 0, ∀ᶠ m in atTop, ∀ t ∈ Icc 0 τ,
      let p := f.z (d.σ m) t
      let i := (u t).translate p.2.2
      (i.rate w p.2.1 p.1.val.val - d.rate t)^2 +
        normL2Sq (i.scalar w p.2.1 p.1.val.val - d.scalar t) < ε := by
  obtain ⟨D, hD, shift⟩ := inputs_shift_difference hB
  obtain ⟨K, hK, cmp⟩ := mixed_scalar_rate_difference (N := N) hw hc hB hC
  have dom m := (spectral_current_control b E hf (f.L m) he (by decide) hw).choose_spec.2
  have ac m t (ht : t ∈ Icc 0 τ) : (f.z m t).2.1^2 ≤ C := by
    have e := (f.norms m t ht).1
    linarith [normH12Sq_nonneg' (dom m (f.z m t).1).2.1]
  have al t (ht : t ∈ Icc 0 τ) : (d.coord t).1^2 ≤ C := by
    have h := ((continuous_fst.tendsto (d.coord t)).comp (d.coord_limit.tendsto_at ht)).pow 2
    exact le_of_tendsto h (Eventually.of_forall fun m => ac (d.σ m) t ht)
  intro ε hε
  let r := ε / ((K+1)*(D+1))
  have hr : 0 < r := by dsimp [r]; positivity
  have rle : r ≤ (D+1)*r := le_mul_of_one_le_left hr.le (by linarith)
  have eps : K*((D+1)*r) < ε := by
    have eqn : (K+1)*((D+1)*r) = ε := by
      dsimp [r]
      field_simp
    linarith [mul_pos (by linarith : 0 < D+1) hr]
  filter_upwards [d.uniform r hr, (Metric.tendstoUniformlyOn_iff.mp d.coord_limit)
    (Real.sqrt r) (Real.sqrt_pos.mpr hr)] with m wf coords t ht
  let p := f.z (d.σ m) t
  let v := d.coord t
  have ds : dist v p.2 < Real.sqrt r := coords t ht
  have dist2 : dist v p.2 ^ 2 ≤ r := (pow_le_pow_left₀ dist_nonneg ds.le 2).trans_eq
    (Real.sq_sqrt hr.le)
  have da : (p.2.1-v.1)^2 ≤ r := by
    have h : dist v.1 p.2.1 ≤ dist v p.2 := le_max_left _ _
    rw [dist_comm, Real.dist_eq] at h
    simpa only [sq_abs] using (pow_le_pow_left₀ (abs_nonneg _) h 2).trans dist2
  have dd : (p.2.2-v.2)^2 ≤ r := by
    have h : dist v.2 p.2.2 ≤ dist v p.2 := le_max_right _ _
    rw [dist_comm, Real.dist_eq] at h
    simpa only [sq_abs] using (pow_le_pow_left₀ (abs_nonneg _) h 2).trans dist2
  have normψ : normH12Sq p.1.val.val ≤ C := by
    have h := (f.norms (d.σ m) t ht).1
    change 1 + normH12Sq p.1.val.val + p.2.1^2 ≤ C at h
    linarith [sq_nonneg p.2.1]
  have de := (shift (hu t ht) p.2.2 v.2).mono
    ((mul_le_mul_of_nonneg_left dd hD).trans (by nlinarith only [hr.le] : D*r ≤ (D+1)*r))
  exact (cmp ((hu t ht).translate _) ((hu t ht).translate _) de (hr.le.trans rle)
    (ac (d.σ m) t ht) (al t ht) (da.trans rle) (dom (d.σ m) p.1).2.1 (d.mixed t ht).1
    (dom (d.σ m) p.1).1 (d.h2 t ht).1 normψ (d.mixed t ht).2 ((wf t ht).le.trans rle)).trans_lt eps

/-- The limiting circulation and coordinate shift satisfy the coupled equations
on the closed interval, including the initial time. -/
theorem CutoffLimit.coordinate_equations (d : CutoffLimit f) (hw : VeeAssumption w)
    (he : ∀ i, MemHsN 2 (b i).val ∧ hamAct w 0 (b i).val = (E i : ℂ) • (b i).val)
    {c B : ℝ} (hc : 0 < c) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hu : ∀ t ∈ Icc 0 τ, (u t).Regular c B) (t : ℝ) (ht : t ∈ Icc 0 τ) :
    HasDerivWithinAt d.coord (d.rate t, -2*(d.coord t).1) (Icc 0 τ) t := by
  let z m := f.z (d.σ m)
  let v m s := (((u s).translate (z m s).2.2).rate w (z m s).2.1 (z m s).1.val.val,
    -2*(z m s).2.1)
  have hd m s (hs : s ∈ Icc 0 τ) :
      HasDerivWithinAt (fun q => (z m q).2) (v m s) (Icc 0 τ) s :=
    ((f.flow (d.σ m)).circulation s hs).prodMk ((f.flow (d.σ m)).shift s hs)
  apply (convex_Icc 0 τ).hasDerivWithinAt_of_tendstoUniformlyOn hd
    (fun s hs => d.coord_limit.tendsto_at hs) _ ht
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [d.uniform_fields hw he hc hB hC hu (ε^2) (sq_pos_of_pos hε),
    (Metric.tendstoUniformlyOn_iff.mp d.coord_limit) (ε/2) (by positivity)] with m field coord s hs
  apply max_lt
  · have h := field s hs
    let p := z m s
    let i := (u s).translate p.2.2
    change (i.rate w p.2.1 p.1.val.val - d.rate s)^2 +
      normL2Sq (i.scalar w p.2.1 p.1.val.val - d.scalar s) < ε^2 at h
    change |d.rate s - i.rate w p.2.1 p.1.val.val| < ε
    rw [abs_sub_comm]
    have nonneg := nx_normL2Sq_nonneg (i.scalar w p.2.1 p.1.val.val - d.scalar s)
    exact abs_lt_of_sq_lt_sq (by linarith only [h, nonneg]) hε.le
  · have h : dist (d.coord s).1 (z m s).2.1 < ε/2 :=
      (le_max_left _ _).trans_lt (coord s hs)
    change |-2*(d.coord s).1 - -2*(z m s).2.1| < ε
    rw [← mul_sub, abs_mul]
    rw [Real.dist_eq] at h
    norm_num
    linarith

end DFT.Continuum.Torus.TimeDependent.Current.Ring
