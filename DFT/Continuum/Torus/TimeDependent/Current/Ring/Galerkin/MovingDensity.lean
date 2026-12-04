/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis, Codex
-/
import DFT.Continuum.Torus.TimeDependent.Current.Ring.Flow.InputDifference
import ForMathlib.Analysis.Fourier.TorusSobolevCurves
import DFT.Continuum.Torus.TimeDependent.Current.Ring.Galerkin.ScalarBridge

/-!
# The translated density belongs to the scalar density class

Laboratory current conservation gives the first time derivative of the translated
density. A second differentiation gives the acceleration in the scalar elliptic
equation. These derivatives are strong in H² and L², including at the endpoints.
-/

open QM.ManyBody.Torus QM.ManyBody.Torus.Ring

namespace DFT.Continuum.Torus.TimeDependent.Current.Ring

open DFT.Continuum.Torus.TDDFT QM.ManyBody.Torus
open DFT.Continuum.Torus.TDDFT.RingCurrent QM.ManyBody.Torus.Ring
open DFT.Continuum.Torus.TimeDependent.Density

open Complex Set Filter Topology UnitAddTorus ForMathlib

/-- Chain rule for a Fourier mode in a moving coordinate system. -/
theorem translated_mode_deriv {d : ℝ → ℝ} {f : ℝ → Fn 1} {t : ℝ} {s : Set ℝ}
    {v : ℂ} {β : ℝ} (k : Mom 1) (hd : HasDerivWithinAt d β s t)
    (hf : HasDerivWithinAt (fun r => f r k) v s t) :
    HasDerivWithinAt (fun r => translateField (d r) (f r) k)
      (translationPhase (d t) k * v + (β : ℂ)*dx (translateField (d t) (f t)) k) s t := by
  have phase := ((hd.mul_const (kComp k 0)).ofReal_comp.mul_const I).cexp
  apply (phase.mul hf).congr_deriv
  dsimp only [translateField, translationPhase, derivativeSymbol, kComp, dx]
  push_cast
  ring

/-- Negation preserves strong Sobolev continuity. -/
theorem contHs_neg {s : ℕ} {T : ℝ} {f : ℝ → Fn 1} (hf : ContHs s f T) :
    ContHs s (fun t => -f t) T := by
  simpa only [neg_one_smul] using contHs_smul_time (c := fun _ => (-1 : ℝ)) continuousOn_const hf

private theorem contHs_subtract {s : ℕ} {T : ℝ} {f g : ℝ → Fn 1} (hf : ContHs s f T)
    (hg : ContHs s g T) : ContHs s (fun t => f t - g t) T := by
  simpa only [sub_eq_add_neg] using contHs_add hf (contHs_neg hg)

variable {N : ℕ} [NeZero N] {fermionic : Bool} {ψ₀ : State N}
variable {J n n' n'' : ℝ → Field} {T c : ℝ}

/-- Regularity of the actual translated histories and the two explicit strong time derivatives. -/
theorem Data.moving_histories (hd : Data fermionic ψ₀ J n n' n'' T c)
    {Jt : ℝ → Field} (hjt : ContHs 1 (fun t => mFourierCoeff (Jt t)) T)
    (dj : HasDerivHs 1 (fun t => mFourierCoeff (J t)) (fun t => mFourierCoeff (Jt t)) T)
    {τ : ℝ} (hτ : τ ≤ T) {a d α : ℝ → ℝ} (ca : ContinuousOn α (Icc 0 τ))
    (da : ∀ t ∈ Icc 0 τ, HasDerivWithinAt a (α t) (Icc 0 τ) t)
    (dd : ∀ t ∈ Icc 0 τ, HasDerivWithinAt d (-2*a t) (Icc 0 τ) t) :
    let u := fun t => (Inputs.mk (mFourierCoeff (n t)) (mFourierCoeff (J t))
      (mFourierCoeff (Jt t))).translate (d t)
    InD (fun t => (u t).n) (fun t => (u t).movingDensityRate (a t))
      (fun t => -dx ((u t).movingCurrentRate (a t) (α t))) τ ∧
      ∀ k t, t ∈ Icc 0 τ → HasDerivWithinAt (fun s => (u s).J k + (2*a s : ℝ) • (u s).n k)
        ((u t).movingCurrentRate (a t) (α t) k) (Icc 0 τ) t := by
  intro u
  have sub : Icc 0 τ ⊆ Icc 0 T := Icc_subset_Icc_right hτ
  have cut {s : ℕ} {f : ℝ → Fn 1} (h : ContHs s f T) : ContHs s f τ :=
    ⟨fun t ht => h.1 t (sub ht), fun t ht => (h.2 t (sub ht)).mono_left (nhdsWithin_mono t sub)⟩
  have cdisp : ContinuousOn d (Icc 0 τ) := fun t ht => (dd t ht).continuousWithinAt
  have circ : ContinuousOn a (Icc 0 τ) := fun t ht => (da t ht).continuousWithinAt
  have cn : ContHs 4 (fun t => (u t).n) τ := translate_contHs (cut hd.density_reg.1) cdisp
  have cj : ContHs 3 (fun t => (u t).J) τ := translate_contHs (cut hd.current_cont) cdisp
  have ct : ContHs 1 (fun t => (u t).Jt) τ := translate_contHs (cut hjt) cdisp
  have c₁ : ContHs 2 (fun t => (u t).movingDensityRate (a t)) τ :=
    contHs_neg (contHs_add (contHs_dx cj) (contHs_smul_time (circ.const_mul 2)
      (contHs_lower (by decide : 2 ≤ 3) (contHs_dx cn))))
  have cr : ContHs 1 (fun t => (u t).movingCurrentRate (a t) (α t)) τ :=
    contHs_add (contHs_subtract (contHs_subtract ct
      (contHs_smul_time (circ.const_mul 4) (contHs_lower (by decide : 1 ≤ 2) (contHs_dx cj))))
      (contHs_smul_time ((circ.pow 2).const_mul 4) (contHs_lower (by decide : 1 ≤ 3) (contHs_dx cn))))
      (contHs_smul_time (ca.const_mul 2) (contHs_lower (by decide : 1 ≤ 4) cn))
  have c₂ := contHs_neg (contHs_dx (s := 0) cr)
  have dn k t (ht : t ∈ Icc 0 τ) :
      HasDerivWithinAt (fun r => (u r).n k) ((u t).movingDensityRate (a t) k) (Icc 0 τ) t := by
    have rate := (hasDerivWithinAt_coeff hd.density_reg.2.1
      (fun s hs => memHs_mono (by decide) (hd.density_reg.1.1 s hs)) k t (sub ht)).mono sub
    have eqn : mFourierCoeff (n' t) k = -(derivativeSymbol k * mFourierCoeff (J t) k) := by
      have h := (hasWeakDeriv_iff _ _ _).mp
        ((hasWeakDerivMulti_single _ _ _).mp (hd.continuity_eq t (sub ht))) k
      simp only [derivativeSymbol, ← torusBasis_repr, map_neg, lp.coeFn_neg, Pi.neg_apply] at *
      linear_combination -h
    apply (translated_mode_deriv k (dd t ht) rate).congr_deriv
    rw [eqn]
    simp only [u, Inputs.movingDensityRate, Inputs.translate, dx, translateField, Pi.neg_apply,
      Pi.add_apply, Pi.smul_apply, Complex.real_smul]
    push_cast
    ring
  have current k t (ht : t ∈ Icc 0 τ) :
      HasDerivWithinAt (fun s => (u s).J k + (2*a s : ℝ) • (u s).n k)
        ((u t).movingCurrentRate (a t) (α t) k) (Icc 0 τ) t := by
    have jlab := (hasDerivWithinAt_coeff dj (fun s hs => memHs_mono (by decide) (hd.current_cont.1 s hs))
      k t (sub ht)).mono sub
    have jmove := translated_mode_deriv k (dd t ht) jlab
    change HasDerivWithinAt (fun r => (u r).J k) ((u t).Jt k + ((-2*a t : ℝ) : ℂ) * dx (u t).J k)
      (Icc 0 τ) t at jmove
    have af := ((da t ht).const_mul 2).ofReal_comp
    apply (jmove.add (af.mul (dn k t ht))).congr_deriv
    simp only [Inputs.movingDensityRate, Inputs.movingCurrentRate, Pi.neg_apply, Pi.sub_apply,
      Pi.add_apply, Pi.smul_apply, Complex.real_smul]
    push_cast
    ring
  refine ⟨⟨cn, hasDerivHs_of_modes (contHs_lower (by decide : 2 ≤ 4) cn).1 c₁ dn,
    c₁, hasDerivHs_of_modes (contHs_lower (by decide : 0 ≤ 2) c₁).1 c₂ ?_, c₂⟩, current⟩
  intro k t ht
  have dm := ((current k t ht).const_mul (derivativeSymbol k)).neg
  apply dm.congr (fun r _ => ?_) ?_
  all_goals
    simp only [Inputs.movingDensityRate, dx, Pi.neg_apply, Pi.add_apply, Pi.smul_apply, Complex.real_smul]
    ring

end DFT.Continuum.Torus.TimeDependent.Current.Ring
