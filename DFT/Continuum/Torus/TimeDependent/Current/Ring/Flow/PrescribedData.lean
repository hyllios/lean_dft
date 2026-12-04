/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis, Codex
-/
import DFT.Continuum.Torus.TimeDependent.Current.Ring.Flow.Data
import DFT.Continuum.Torus.TimeDependent.Current.Ring.Flow.Feedback

/-!
# The prescribed current data in translating coordinates

Simultaneous translation preserves Sobolev norms, reality and the positive density
floor. A single bound works for all times in the data interval and all displacement
parameters, including the displacement integrated along a Galerkin trajectory.
-/

open QM.ManyBody.Torus QM.ManyBody.Torus.Ring

namespace DFT.Continuum.Torus.TimeDependent.Current.Ring

open DFT.Continuum.Torus.TDDFT QM.ManyBody.Torus
open DFT.Continuum.Torus.TDDFT.RingCurrent QM.ManyBody.Torus.Ring
open DFT.Continuum.Torus.TimeDependent.Density

open Complex Set MeasureTheory ForMathlib UnitAddTorus
open scoped ComplexConjugate ComplexOrder

/-- Instantaneous laboratory inputs for the moving-frame equation. Jt is the
laboratory time derivative, evaluated at the translated coordinates. -/
structure Inputs where
  n : Fn 1
  J : Fn 1
  Jt : Fn 1

/-- The bounds needed for the Galerkin estimates. -/
structure Inputs.Regular (u : Inputs) (c B : ℝ) : Prop where
  n_hs : MemHs 4 u.n
  n_bound : normHsSq 4 u.n ≤ B
  j_hs : MemHs 3 u.J
  j_bound : normHsSq 3 u.J ≤ B
  jt_hs : MemHs 1 u.Jt
  jt_bound : normHsSq 1 u.Jt ≤ B
  n_real : IsReal u.n
  j_real : IsReal u.J
  jt_real : IsReal u.Jt
  floor : ∀ x, c ≤ (pointValue u.n x).re

noncomputable def Inputs.translate (u : Inputs) (b : ℝ) : Inputs :=
  ⟨translateField b u.n, translateField b u.J, translateField b u.Jt⟩

theorem Inputs.Regular.translate {u : Inputs} {c B : ℝ} (h : u.Regular c B) (b : ℝ) :
    (u.translate b).Regular c B := by
  have n := translateField_sobolev 4 b u.n
  have j := translateField_sobolev 3 b u.J
  have t := translateField_sobolev 1 b u.Jt
  exact ⟨n.1.mpr h.n_hs, n.2.trans_le h.n_bound, j.1.mpr h.j_hs, j.2.trans_le h.j_bound,
    t.1.mpr h.jt_hs, t.2.trans_le h.jt_bound, translateField_real _ h.n_real,
    translateField_real _ h.j_real, translateField_real _ h.jt_real,
    fun x => (pointValue_translate b u.n x).symm ▸ h.floor _⟩

variable {N : ℕ} [NeZero N] {fermionic : Bool} {ψ₀ : State N}
  {J n n' n'' : ℝ → Field} {T c : ℝ}

/-- All instantaneous force hypotheses follow from the original position-space data,
on a common bounded set that includes every translation of the target histories. -/
theorem Data.uniform_inputs (hd : Data fermionic ψ₀ J n n' n'' T c) :
    ∃ Jt : ℝ → Field, ContHs 1 (fun t => mFourierCoeff (Jt t)) T ∧
      HasDerivHs 1 (fun t => mFourierCoeff (J t)) (fun t => mFourierCoeff (Jt t)) T ∧
      ∃ B ≥ 0, ∀ t ∈ Icc 0 T, ∀ b : ℝ,
      Inputs.Regular
        (Inputs.translate ⟨mFourierCoeff (n t), mFourierCoeff (J t),
          mFourierCoeff (Jt t)⟩ b) c B := by
  obtain ⟨Jt, hJt, hdJ⟩ := hd.current_deriv
  obtain ⟨Bn, bn⟩ := hd.density_reg.1.bdd
  obtain ⟨Bj, bj⟩ := hd.current_cont.bdd
  obtain ⟨Bt, bt⟩ := hJt.bdd
  let B := max 0 Bn + max 0 Bj + max 0 Bt
  refine ⟨Jt, hJt, hdJ, B, by dsimp [B]; positivity, ?_⟩
  intro t ht b
  apply Inputs.Regular.translate
  have rn : IsReal (mFourierCoeff (n t)) := (forall_mFourierCoeff_neg_iff_ae_im (n t)).mpr
    ((hd.positivity t ht).mono fun y hy => ((Complex.le_def.mp hy).2).symm.trans (by simp))
  have rj s (hs : s ∈ Icc 0 T) := (forall_mFourierCoeff_neg_iff_ae_im (J s)).mpr
    (hd.real_current s hs)
  have hder := hasDerivWithinAt_coeff hdJ (fun s hs => memHs_mono (by decide)
    (hd.current_cont.1 s hs))
  have rt : IsReal (mFourierCoeff (Jt t)) := by
    intro k
    have q : HasDerivWithinAt (fun s => mFourierCoeff (J s) (-k))
        (star (mFourierCoeff (Jt t) k)) (Icc 0 T) t :=
      (hder k t ht).star.congr (fun s hs => rj s hs k) (rj t ht k)
    exact (uniqueDiffOn_Icc hd.T_pos t ht).eq_deriv _ (hder (-k) t ht) q
  have h4 := hd.density_reg.1.1 t ht
  have pos := (forall_le_pointValue_iff_ae _ (summable_of_memHs_two (by decide)
    (memHs_two_of_memHs_four h4)) (summable_sq_mFourierCoeff (n t)) c).mpr
  have bound (x y z : ℝ) : x ≤ max 0 x + max 0 y + max 0 z :=
    by linarith [le_max_right 0 x, le_max_left 0 y, le_max_left 0 z]
  refine ⟨h4, (bn t ht).2.trans (bound ..), (bj t ht).1, (bj t ht).2.trans ?_,
    (bt t ht).1, (bt t ht).2.trans ?_, rn, rj t ht, rt, pos ?_⟩
  · dsimp [B]
    linarith [le_max_left 0 Bn, le_max_right 0 Bj, le_max_left 0 Bt]
  · dsimp [B]
    linarith [le_max_left 0 Bn, le_max_left 0 Bj, le_max_right 0 Bt]
  · change ∀ᵐ y ∂torusMeasure (Fin 1), c ≤
      (fnToL2 (mFourierCoeff (n t)) (summable_sq_mFourierCoeff (n t)) y).re
    rw [fnToL2_mFourierCoeff (n t) (summable_sq_mFourierCoeff (n t))]
    exact (hd.positivity t ht).mono fun y hy => (Complex.le_def.mp hy).1

end DFT.Continuum.Torus.TimeDependent.Current.Ring
