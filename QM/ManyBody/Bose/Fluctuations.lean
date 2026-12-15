/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Bose.Order
import QM.Finite.Bogoliubov

/-!
# Phase fluctuations and depletion of the repulsive Bose mode

## Main results

* `real_amplitude` fixes the phase by stationarity under the number generator.
* `depletion_pos` gives strict positivity at finite volume.
* `fluctuation` bounds the response by the source and the total depletion.
-/

namespace QM.ManyBody.Bose.Repulsive
open Matrix QM.Finite Filter Topology
open scoped Matrix.Norms.L2Operator ComplexOrder
noncomputable section

def N (k : ℕ) : Op k := diagonal (fun i => (i.val : ℂ))
def Y (k : ℕ) : Op k := Complex.I • (A k - (A k)ᴴ)
def X (k : ℕ) : Op k := A k + (A k)ᴴ

def depletion (k : ℕ) (β μ h : ℝ) :=
  (k : ℝ) ^ 2 * (density k β μ h - amplitude k β μ h ^ 2)

private lemma hN (k : ℕ) : (N k).IsHermitian := by
  simp [IsHermitian, N]

private lemma hY (k : ℕ) : (Y k).IsHermitian := by
  rw [IsHermitian, Y, conjTranspose_smul, conjTranspose_sub,
    conjTranspose_conjTranspose, Complex.star_def, Complex.conj_I, neg_smul, ← smul_neg,
    neg_sub]

private lemma lower_comm (k : ℕ) : N k * A k - A k * N k = -A k := by
  ext i j
  rw [N, Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.neg_apply]
  unfold A
  split_ifs with h
  · rw [← h, Nat.cast_add, Nat.cast_one]
    ring
  simp

private lemma raise_comm (k : ℕ) : N k * (A k)ᴴ - (A k)ᴴ * N k = (A k)ᴴ := by
  have he := congrArg conjTranspose (lower_comm k)
  rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, (hN k).eq,
    conjTranspose_neg] at he
  rw [← neg_sub, he, neg_neg]

private lemma single (k : ℕ) (μ h : ℝ) :
    ⁅energy k μ h, N k⁆ = (h : ℂ) • ((A k)ᴴ - A k) := by
  have he : N k * D k = D k * N k := by simp [N, D, diagonal_mul_diagonal, mul_comm]
  have he' : N k * (D k * D k) = D k * D k * N k := by
    rw [← Matrix.mul_assoc, he, Matrix.mul_assoc, he, ← Matrix.mul_assoc]
  simp only [Ring.lie_def, energy, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.mul_add, Matrix.add_mul, he', he]
  rw [show N k * A k = -A k + A k * N k from sub_eq_iff_eq_add.mp (lower_comm k),
    show N k * (A k)ᴴ = (A k)ᴴ + (A k)ᴴ * N k from sub_eq_iff_eq_add.mp (raise_comm k)]
  module

private lemma difference (k : ℕ) :
    N k * (A k - (A k)ᴴ) - (A k - (A k)ᴴ) * N k = -X k := by
  rw [Matrix.mul_sub, Matrix.sub_mul, sub_sub_sub_comm, lower_comm, raise_comm, X]
  abel

private lemma phase (k : ℕ) : ⁅N k, Y k⁆ = (-Complex.I) • X k := by
  rw [Ring.lie_def, Y, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, difference,
    smul_neg, neg_smul]

private lemma double (k : ℕ) (μ h : ℝ) :
    ⁅N k, ⁅energy k μ h, N k⁆⁆ = (h : ℂ) • X k := by
  rw [single, Ring.lie_def, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub,
    ← neg_sub (A k), Matrix.mul_neg, Matrix.neg_mul, ← neg_sub', difference, neg_neg]

variable {k : ℕ} {β μ h : ℝ}

theorem real_amplitude (k : ℕ) (β μ : ℝ) (hh : 0 < h) :
    expect (ρ k β μ h) (A k) = (amplitude k β μ h : ℂ) := by
  let R := ρ k β μ h
  have hc : Commute R (energy k μ h) := commute_gibbs (hermitian k μ h) _
  have hr : R.IsHermitian := (gibbs_posDef (hermitian k μ h) _).isHermitian
  have he : (R * ⁅energy k μ h, N k⁆).trace = 0 := by
    rw [Ring.lie_def, Matrix.mul_sub, trace_sub, ← Matrix.mul_assoc, hc.eq, Matrix.mul_assoc,
      trace_mul_comm, Matrix.mul_assoc, sub_self]
  rw [single, Matrix.mul_smul, trace_smul, smul_eq_mul, mul_eq_zero] at he
  have hz := he.resolve_left (Complex.ofReal_ne_zero.mpr hh.ne')
  rw [Matrix.mul_sub, trace_sub, sub_eq_zero, trace_mul_comm R (A k)ᴴ, ← hr.eq,
    ← conjTranspose_mul, trace_conjTranspose, hr.eq] at hz
  change (R * A k).trace = ((R * A k).trace.re : ℂ)
  exact (Complex.conj_eq_iff_re.mp hz).symm

private lemma centered {R : Op k} (hr : R.PosSemidef) (ht : R.trace = 1)
    (B : Op k) (t : ℝ) :
    ((B - (t : ℂ) • 1) * R * (B - (t : ℂ) • 1)ᴴ).trace.re =
      (R * (Bᴴ * B)).trace.re - 2 * t * (R * B).trace.re + t ^ 2 := by
  rw [trace_mul_comm, ← Matrix.mul_assoc, trace_mul_comm _ R]
  simp only [conjTranspose_sub, conjTranspose_smul, conjTranspose_one, Complex.star_def,
    Complex.conj_ofReal, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.one_mul, trace_sub, trace_smul, ht, smul_eq_mul, mul_one, Complex.sub_re,
    Complex.re_ofReal_mul, Complex.ofReal_re, adjoint hr.isHermitian]
  ring

theorem depletion_pos (hk : 0 < k) (β μ h : ℝ) : 0 < depletion k β μ h := by
  let R := ρ k β μ h
  let B := A k - (amplitude k β μ h : ℂ) • (1 : Op k)
  have hr : R.PosDef := gibbs_posDef (hermitian k μ h) _
  have ht : R.trace = 1 := trace_gibbs (hermitian k μ h) _
  have hp := hr.posSemidef.mul_mul_conjTranspose_same B
  have he : 0 < (B * R * Bᴴ).trace := by
    refine Finset.sum_pos' (fun i _ => hp.diag_nonneg) ⟨0, Finset.mem_univ _, ?_⟩
    let u : Idx k → ℂ := fun i => Bᴴ i 0
    have hu : u ≠ 0 := by
      intro hh
      let j : Idx k := ⟨1, Nat.succ_lt_succ (by positivity)⟩
      have hj : (0 : Idx k) ≠ j := by intro e; have := congrArg Fin.val e; simp [j] at this
      have hh' := congrFun hh j
      have hn : 0 < Real.sqrt (occupation k 1) := by unfold occupation; positivity
      simp [u, B, A, Matrix.one_apply, hj, show j.val = 1 from rfl, hn.ne'] at hh'
    rw [Matrix.mul_assoc]
    have hz : star u = B 0 := by ext i; simp [u]
    have hd := hr.dotProduct_mulVec_pos hu
    rw [hz] at hd
    exact hd
  have hl := (Complex.pos_iff.mp he).1
  unfold B at hl
  rw [centered hr.posSemidef ht, number] at hl
  apply mul_pos (by positivity : 0 < (k : ℝ) ^ 2)
  change 0 < (R * D k).trace.re - (R * A k).trace.re ^ 2
  change 0 < (R * D k).trace.re - 2 * (R * A k).trace.re * _ + (R * A k).trace.re ^ 2 at hl
  linarith

private lemma raise_number (i j : Idx k) :
    (A k * (A k)ᴴ) i j =
      if i = j then if i.val + 1 < k ^ 4 + 1 then
        (occupation k (i.val + 1) : ℂ) else 0 else 0 := by
  rw [Matrix.mul_apply]
  by_cases e : i = j
  · subst j
    rw [ite_eq_left rfl]
    split_ifs with h
    · let n : Idx k := ⟨i.val + 1, h⟩
      rw [Finset.sum_eq_single n]
      · have hn : 0 ≤ occupation k (i.val + 1) := by unfold occupation; positivity
        simp [A, n, ← Complex.ofReal_mul, Real.mul_self_sqrt hn]
      · intro l _ hl
        have hh : i.val + 1 ≠ l.val := fun e => hl (Fin.ext e.symm)
        simp [A, hh]
      · simp
    apply Finset.sum_eq_zero
    intro l _
    have hh : i.val + 1 ≠ l.val := by omega
    simp [A, hh]
  rw [ite_eq_right e]
  apply Finset.sum_eq_zero
  intro l _
  by_cases hi : i.val + 1 = l.val
  · have hj : j.val + 1 ≠ l.val := fun hj => e (Fin.ext (Nat.succ.inj (hi.trans hj.symm)))
    simp [conjTranspose_apply, A, hj]
  simp [A, hi]

private lemma raise_bound {R : Op k} (hr : R.PosSemidef) (ht : R.trace = 1) :
    (R * (A k * (A k)ᴴ)).trace.re ≤ (R * D k).trace.re + 1 / (k : ℝ) ^ 2 := by
  let f (i : Idx k) := if i.val + 1 < k ^ 4 + 1 then occupation k (i.val + 1) else 0
  have he : A k * (A k)ᴴ = diagonal (fun i => (f i : ℂ)) := by
    ext i j
    rw [raise_number, diagonal_apply]
    simp [f, apply_ite Complex.ofReal]
  have hs : ∑ i, (R i i).re = 1 := by
    simpa [trace, Complex.re_sum] using congrArg Complex.re ht
  rw [he, ← one_mul (1 / (k : ℝ) ^ 2), ← hs, Finset.sum_mul]
  simp only [D, trace, diag_apply, mul_diagonal, Complex.re_sum, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (Complex.nonneg_iff.mp hr.diag_nonneg).1
  unfold f occupation
  split
  · push_cast
    rw [add_div, hs]
  positivity

private lemma phase_bound {R : Op k} (hr : R.PosSemidef) (ht : R.trace = 1) :
    (R * (Y k * Y k)).trace.re ≤
      4 * ((R * D k).trace.re - (R * A k).trace.re ^ 2) + 2 / (k : ℝ) ^ 2 := by
  have he : X k * X k + Y k * Y k = (2 : ℂ) • (D k + A k * (A k)ᴴ) := by
    rw [X, Y, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I, neg_one_smul,
      ← number, two_smul]
    noncomm_ring
  have hx : (X k)ᴴ = X k := by simp [X, add_comm]
  let z := 2 * (R * A k).trace.re
  have hp := (Complex.nonneg_iff.mp (hr.mul_mul_conjTranspose_same
    (X k - (z : ℂ) • 1)).trace_nonneg).1
  rw [centered hr ht, hx, X, Matrix.mul_add R, trace_add, Complex.add_re,
    adjoint hr.isHermitian] at hp
  have ht' := congrArg (fun M => (R * M).trace.re) he
  rw [two_smul] at ht'
  simp only [Matrix.mul_add R, trace_add, Complex.add_re, X] at ht'
  rw [show 2 / (k : ℝ) ^ 2 = 2 * (1 / (k : ℝ) ^ 2) by ring]
  unfold z at hp
  linarith [raise_bound hr ht]

theorem fluctuation (hk : 0 < k) (hb : 0 < β) (μ : ℝ) (hh : 0 < h) :
    amplitude k β μ h ≤ β * h * (2 * depletion k β μ h + 1) := by
  by_cases hu : amplitude k β μ h ≤ 0
  · have := depletion_pos hk β μ h
    exact hu.trans (by positivity)
  have hu' := lt_of_not_ge hu
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  let R := ρ k β μ h
  have hr : R.PosSemidef := (gibbs_posDef (hermitian k μ h) _).posSemidef
  have ht : R.trace = 1 := trace_gibbs (hermitian k μ h) _
  have hx : (R * X k).trace.re = 2 * amplitude k β μ h := by
    rw [X, Matrix.mul_add, trace_add, Complex.add_re, adjoint hr.isHermitian, two_mul]
    rfl
  have he := thermal_bogoliubov (hermitian k μ h) (hN k) (hY k)
    (show 0 < β * (k : ℝ) ^ 2 by positivity)
  rw [phase, double] at he
  change ‖(R * _).trace‖ ^ 2 ≤ (R * _).trace.re * (_ * (R * _).trace.re) at he
  rw [Matrix.mul_smul, trace_smul, smul_eq_mul, norm_mul, norm_neg, Complex.norm_I, one_mul,
    Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul, hx] at he
  have hl := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * amplitude k β μ h)
    (hx.symm.trans_le (Complex.re_le_norm _)) 2
  have hy : (R * (Y k * Y k)).trace.re ≤
      4 * (density k β μ h - amplitude k β μ h ^ 2) + 2 / (k : ℝ) ^ 2 := phase_bound hr ht
  have hf := (hl.trans he).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hy (by positivity)) (by positivity))
  apply le_of_mul_le_mul_left _ (show 0 < 4 * amplitude k β μ h by positivity)
  unfold depletion
  refine le_trans (le_of_eq (by ring)) (hf.trans_eq ?_)
  field_simp
  ring

end
end QM.ManyBody.Bose.Repulsive
