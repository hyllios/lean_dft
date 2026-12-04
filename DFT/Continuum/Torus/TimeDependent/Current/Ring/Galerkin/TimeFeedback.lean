/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis, Codex
-/
import DFT.Continuum.Torus.TimeDependent.Current.Ring.Galerkin.StateStability

/-!
# Time continuity of the ring feedback along a moving trajectory

The arguments may all vary at once. Time translation of the laboratory data
is controlled in the given Sobolev norms, displacement by the spatial estimates,
and a change of state by its mixed H¹₁ distance.
-/

open QM.ManyBody.Torus QM.ManyBody.Torus.Ring

namespace DFT.Continuum.Torus.TimeDependent.Current.Ring

open DFT.Continuum.Torus.TDDFT QM.ManyBody.Torus
open DFT.Continuum.Torus.TDDFT.RingCurrent QM.ManyBody.Torus.Ring
open DFT.Continuum.Torus.TimeDependent.Density

open Set Filter Topology

variable {N : ℕ} [NeZero N]

/-- The penalized scalar and the circulation rate vary continuously along a
mixed-bounded path continuous in H¹₁ and with continuous real coordinates. -/
theorem feedback_time_continuous {w : Fn 1} (hw : VeeAssumption w) {c B M T : ℝ}
    (hc : 0 < c) (hB : 0 ≤ B) (hM : 0 ≤ M) {u : ℝ → Inputs}
    (hu : ∀ t ∈ Icc 0 T, (u t).Regular c B)
    (hn : ContHs 4 (fun t => (u t).n) T) (hj : ContHs 3 (fun t => (u t).J) T)
    (ht : ContHs 1 (fun t => (u t).Jt) T) {x : ℝ → Wf N 1} {a d : ℝ → ℝ}
    (ha : ContinuousOn a (Icc 0 T)) (hd : ContinuousOn d (Icc 0 T))
    (hb : ∀ t ∈ Icc 0 T, a t ^ 2 ≤ M ∧ MemH12 (x t) ∧ MemHsN 2 (x t) ∧ normH12Sq (x t) ≤ M)
    (hx : ∀ t ∈ Icc 0 T, Tendsto (fun s => normH11Sq (x s-x t)) (𝓝[Icc 0 T] t) (𝓝 0)) :
    let U := fun s => ((u s).translate (d s)).scalar w (a s) (x s)
    let A := fun s => ((u s).translate (d s)).rate w (a s) (x s)
    ∀ t ∈ Icc 0 T, Tendsto (fun s => (A s-A t)^2 + normL2Sq (U s-U t))
      (𝓝[Icc 0 T] t) (𝓝 0) := by
  obtain ⟨H, hH, data⟩ := inputs_time_difference
  obtain ⟨D, hD, shift⟩ := inputs_shift_difference hB
  obtain ⟨K, hK, cmp⟩ := mixed_scalar_rate_difference (N := N) hw hc hB hM
  intro U A t hti
  let τ s := H * (normHsSq 4 ((u s).n - (u t).n) + normHsSq 3 ((u s).J - (u t).J) +
    normHsSq 1 ((u s).Jt - (u t).Jt))
  let δ s := D * (d s - d t)^2 + (a s-a t)^2 + normH11Sq (x s-x t)
  have hτ : Tendsto τ (𝓝[Icc 0 T] t) (𝓝 0) := by
    simpa only [τ, add_zero, mul_zero] using
      (((hn.2 t hti).add (hj.2 t hti)).add (ht.2 t hti)).const_mul H
  have hδ : Tendsto δ (𝓝[Icc 0 T] t) (𝓝 0) := by
    have dd := (((hd t hti).tendsto.sub_const (d t)).pow 2).const_mul D
    have aa := ((ha t hti).tendsto.sub_const (a t)).pow 2
    simpa only [δ, sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] using
      (dd.add aa).add (hx t hti)
  apply squeeze_zero' (Eventually.of_forall fun s => add_nonneg (sq_nonneg _) (nx_normL2Sq_nonneg _)) _
    (by simpa using (hτ.add hδ).const_mul (2*K))
  filter_upwards [self_mem_nhdsWithin] with s hs
  obtain ⟨asq, xm, x2, xb⟩ := hb s hs
  obtain ⟨bsq, ym, y2, yb⟩ := hb t hti
  let v := (u t).translate (d s)
  have rv := (hu t hti).translate (d s)
  have τn : 0 ≤ τ s := mul_nonneg hH (add_nonneg (add_nonneg (nx_normHsSq_nonneg _ _)
    (nx_normHsSq_nonneg _ _)) (nx_normHsSq_nonneg _ _))
  have dd := mul_nonneg hD (sq_nonneg (d s-d t))
  have aa := sq_nonneg (a s-a t)
  have xx := normH11Sq_nonneg' (x s-x t)
  have dn : 0 ≤ δ s := add_nonneg (add_nonneg dd aa) xx
  have same : normH11Sq (x s-x s) ≤ τ s := by simpa [normH11Sq] using τn
  have e₁ := cmp ((hu s hs).translate (d s)) rv (data _ _ (hu s hs) (hu t hti) (d s))
    τn asq asq (by simpa using τn) xm xm x2 x2 xb xb same
  have e₂ := cmp rv ((hu t hti).translate (d t))
    ((shift (hu t hti) (d s) (d t)).mono (by dsimp [δ]; linarith only [aa,xx])) dn asq bsq
    (by dsimp [δ]; linarith only [dd,xx]) xm ym x2 y2 xb yb (by dsimp [δ]; linarith only [dd,aa])
  let V := v.scalar w (a s) (x s)
  let b := v.rate w (a s) (x s)
  have mV := rv.scalar_memL2 hw hc hB (a s) xm
  have triangle := nx_normL2Sq_sub_le
    (qb_memL2_sub (((hu s hs).translate (d s)).scalar_memL2 hw hc hB (a s) xm) mV)
    (qb_memL2_sub mV (((hu t hti).translate (d t)).scalar_memL2 hw hc hB (a t) ym))
  change normL2Sq (U s-U t) ≤ 2*normL2Sq (U s-V)+2*normL2Sq (V-U t) at triangle
  change (A s-b)^2 + normL2Sq (U s-V) ≤ K*τ s at e₁
  change (b-A t)^2 + normL2Sq (V-U t) ≤ K*δ s at e₂
  change (A s-A t)^2 + normL2Sq (U s-U t) ≤ (2*K)*(τ s+δ s)
  nlinarith only [e₁,e₂,triangle,sq_nonneg ((A s-b)-(b-A t))]

end DFT.Continuum.Torus.TimeDependent.Current.Ring
