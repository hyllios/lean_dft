/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis, Codex
-/
import DFT.Continuum.Torus.TimeDependent.Current.Ring.InverseTranslation

/-!
# Conservation determines the density of every representing state

The continuity equation in moving coordinates gives the divergence of the
paramagnetic current. Translating the density back cancels the transport
term and gives the divergence of the laboratory physical current.
-/

open QM.ManyBody.Torus QM.ManyBody.Torus.Ring

namespace DFT.Continuum.Torus.TimeDependent.Current.Ring

open DFT.Continuum.Torus.TDDFT QM.ManyBody.Torus
open DFT.Continuum.Torus.TDDFT.RingCurrent QM.ManyBody.Torus.Ring
open DFT.Continuum.Torus.TimeDependent.Density

open Complex Set ForMathlib UnitAddTorus Filter

variable {N : ℕ} [NeZero N]

/-- The scalar solution in translated coordinates gives the laboratory continuity
equation for a state with a uniform vector potential. -/
theorem uniform_density_deriv {u : ℝ → Wf N 1} {a d θ : ℝ → ℝ} {J V : ℝ → Fn 1}
    {w : Fn 1} (hw : VeeAssumption w) {T : ℝ}
    (dd : ∀ t ∈ Icc 0 T, HasDerivWithinAt d (-2*a t) (Icc 0 T) t)
    (cur : ∀ t ∈ Icc 0 T, paramagnetic (u t) = J t + (2*a t) • density (u t))
    (pot : AdmissiblePot V T)
    (sol : let v t := labState (-d t) (-θ t) (u t)
      IsSolution w V (v 0) T v) (k : Mom 1) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun s => density (u s) k) (-derivativeSymbol k*J t k) (Icc 0 T) t := by
  let v s := labState (-d s) (-θ s) (u s)
  have obs s : density (v s) = translateField (d s) (density (u s)) ∧
      paramagnetic (v s) = translateField (d s) (paramagnetic (u s)) := by
    simpa only [v,neg_neg] using labState_observables (-d s) (-θ s) (u s)
  have undo s : translateField (-d s) (density (v s)) = density (u s) := by
    rw [(obs s).1,undo_displacement]
  have ce := continuity_equation (by decide : 1 ≤ 3) hw (fun s hs =>
    ⟨(pot.2 s hs).1,memHs_mono (Nat.zero_le _) (pot.1.1 s hs)⟩) sol k t ht
  change HasDerivWithinAt (fun s => density (v s) k) (-divCurrent (v t) k) _ _ at ce
  have der := translated_mode_deriv (f := fun s => density (v s)) k (dd t ht).neg ce
  apply (der.congr (fun s _ => congrFun (undo s).symm k) (congrFun (undo t).symm k)).congr_deriv
  rw [← derivative_paramagnetic (sol.1.1 t ht), (obs t).2,cur t ht]
  change _ + _ * (derivativeSymbol k * translateField (-d t) (density (v t)) k) = _
  rw [undo t]
  simp only [translateField,Pi.add_apply,Pi.smul_apply,Complex.real_smul,Pi.neg_apply]
  push_cast
  have cancel : translationPhase (-d t) k * translationPhase (d t) k = 1 := by
    simp [translationPhase,← exp_add]
  linear_combination (norm := ring) -(derivativeSymbol k*(J t k + (2*(a t : ℂ))*density (u t) k))*cancel

/-- A competing representative with the correct initial density must reproduce the
target density at every time. The current determines every Fourier mode by time integration. -/
theorem Data.uniform_density {fermionic : Bool} {ψ₀ : State N} {J n n' n'' : ℝ → Field} {T c : ℝ}
    (hd : Data fermionic ψ₀ J n n' n'' T c) {S : ℝ} (hS : S ∈ Ioc 0 T)
    {u : ℝ → Wf N 1} (init : density (u 0) = mFourierCoeff (n 0))
    (der : ∀ k t, t ∈ Icc 0 S → HasDerivWithinAt (fun s => density (u s) k)
      (-derivativeSymbol k*mFourierCoeff (J t) k) (Icc 0 S) t) :
    ∀ t ∈ Icc 0 S, density (u t) = mFourierCoeff (n t) := by
  have sub : Icc 0 S ⊆ Icc 0 T := Icc_subset_Icc_right hS.2
  intro t ht
  funext k
  let E s := density (u s) k - mFourierCoeff (n s) k
  have zero s (hs : s ∈ Icc 0 S) : HasDerivWithinAt E 0 (Icc 0 S) s := by
    have dn := (hasDerivWithinAt_coeff hd.density_reg.2.1 (fun v hv =>
      memHs_mono (by decide) (hd.density_reg.1.1 v hv)) k s (sub hs)).mono sub
    have law := (hasWeakDeriv_iff _ _ _).mp
      ((hasWeakDerivMulti_single _ _ _).mp (hd.continuity_eq s (sub hs))) k
    have eqn : mFourierCoeff (n' s) k = -derivativeSymbol k * mFourierCoeff (J s) k := by
      simp only [derivativeSymbol,← torusBasis_repr,map_neg,lp.coeFn_neg,Pi.neg_apply] at *
      linear_combination -law
    rw [eqn] at dn
    simpa only [E,Pi.sub_def,sub_self] using (der k s hs).sub dn
  have le := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) zero
    (fun _ _ => (norm_zero (E := ℂ)).le) (convex_Icc 0 S) (left_mem_Icc.mpr hS.1.le) ht
  have start : E 0 = 0 := sub_eq_zero.mpr (congrFun init k)
  rw [start,sub_zero,zero_mul] at le
  exact sub_eq_zero.mp (norm_le_zero_iff.mp le)

end DFT.Continuum.Torus.TimeDependent.Current.Ring
