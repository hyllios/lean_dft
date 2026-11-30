/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis, Codex
-/
import DFT.Continuum.Torus.TDDFT.RingFeedback
import DFT.Continuum.Torus.TDDFT.RingTranslation

/-!
# The prescribed current data in translating coordinates

Simultaneous translation preserves Sobolev norms, reality and the positive density
floor. A single bound works for all times in the data interval and all displacement
parameters, including the displacement integrated along a Galerkin trajectory.
-/

namespace DFT.Continuum.Torus.TDDFT.RingCurrent

open Complex Set MeasureTheory ForMathlib UnitAddTorus
open scoped ComplexConjugate ComplexOrder

theorem translateField_sobolev (s : ℕ) (b : ℝ) (f : Fn 1) :
    (MemHs s (translateField b f) ↔ MemHs s f) ∧
    normHsSq s (translateField b f) = normHsSq s f := by
  have unit (k : Mom 1) : ‖translationPhase b k‖ = 1 := norm_exp_ofReal_mul_I _
  simp [MemHs, normHsSq, translateField, unit]

private theorem phase_displacement (s t : ℝ) (k : Mom 1) :
    ‖translationPhase s k - translationPhase t k‖ ≤ |s-t| * |kComp k 0| := by
  have e : translationPhase s k = translationPhase t k *
      exp (I * (((s-t) * kComp k 0 : ℝ) : ℂ)) := by
    unfold translationPhase
    rw [← exp_add]
    congr 1
    push_cast
    ring
  rw [e, ← mul_sub_one, norm_mul, show ‖translationPhase t k‖ = 1 from norm_exp_ofReal_mul_I _,
    one_mul, ← abs_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

/-- A spatial displacement costs one derivative in the L² metric. This is the
estimate used for the translated laboratory current acceleration in the cutoff ODE. -/
theorem translateField_L2_displacement (s t : ℝ) {f : Fn 1} (hf : MemHs 1 f) :
    normL2Sq (translateField s f - translateField t f) ≤ (s-t)^2 * normHsSq 1 f := by
  have hs := ((translateField_sobolev 1 s f).1.mpr hf).memL2
  have ht := ((translateField_sobolev 1 t f).1.mpr hf).memL2
  have p (k : Mom 1) : ‖(translateField s f - translateField t f) k‖^2 ≤
      (s-t)^2 * ((1+kSq k^1) * ‖f k‖^2) := by
    simp only [Pi.sub_apply, translateField, ← sub_mul, norm_mul, mul_pow, pow_one]
    have h := pow_le_pow_left₀ (norm_nonneg _) (phase_displacement s t k) 2
    rw [mul_pow, sq_abs, sq_abs] at h
    have h' := h.trans (mul_le_mul_of_nonneg_left ((ke_kComp_sq_le k 0).trans
      (le_add_of_nonneg_left zero_le_one)) (sq_nonneg _))
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right h' (sq_nonneg ‖f k‖)
  simpa only [tsum_mul_left, normL2Sq, normHsSq] using
    (qb_memL2_sub hs ht).tsum_le_tsum p (hf.mul_left ((s-t)^2))

/-- The translated density also varies Lipschitz continuously in the Fourier ℓ¹
norm needed when comparing two quotient equations. -/
theorem translateField_l1_displacement (s t : ℝ) {n : Fn 1} (hn : MemHs 4 n) :
    (∑' k, ‖(translateField s n - translateField t n) k‖) ≤
      |s-t| * ∑' k, (1+kSq k) * ‖n k‖ := by
  obtain ⟨_, _, wt⟩ := ke_l1_le_H4 (D := 1) (by decide)
  have hw := (wt n hn).1.mul_left |s-t|
  have p (k : Mom 1) : ‖(translateField s n - translateField t n) k‖ ≤
      |s-t| * ((1+kSq k) * ‖n k‖) := by
    simp only [Pi.sub_apply, translateField, ← sub_mul, norm_mul]
    have h := (phase_displacement s t k).trans (mul_le_mul_of_nonneg_left
      (ke_abs_kComp_le k 0) (abs_nonneg _))
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right h (norm_nonneg (n k))
  simpa only [tsum_mul_left] using
    (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) p hw).tsum_le_tsum p hw

theorem translateField_real (b : ℝ) {f : Fn 1} (hf : IsReal f) : IsReal (translateField b f) := by
  intro k
  simp [translateField, translationPhase, kComp, hf k, ← Complex.exp_conj, mul_assoc, map_ofNat]

theorem pointValue_translate (b : ℝ) (n : Fn 1) (x : Fin 1 → ℝ) :
    pointValue (translateField b n) x = pointValue n (fun i => x i + b) := by
  unfold pointValue
  apply tsum_congr
  intro k
  simp only [translateField, translationPhase, Fin.sum_univ_one]
  rw [mul_comm (exp _ ) (n k), mul_assoc, ← exp_add]
  congr 2
  simp only [kComp]
  push_cast
  ring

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

end DFT.Continuum.Torus.TDDFT.RingCurrent
