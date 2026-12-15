/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Finite.GibbsVariational

/-!
# A trial vector bound on the Gibbs energy

## Main results

* `gibbs_trial` bounds internal energy by a Rayleigh quotient and a dimension error.
-/

namespace QM.Finite
open Matrix
open scoped ComplexOrder

variable {d : Type*} [Fintype d] [Nonempty d] [DecidableEq d]

theorem gibbs_trial {H : Matrix d d ℂ} (hH : H.IsHermitian) {α : ℝ} (ha : 0 < α)
    {u : d → ℂ} {m : ℝ} (hm : 0 < m) (hu : star u ⬝ᵥ u = (m : ℂ)) :
    (gibbs H α * H).trace.re ≤
      (star u ⬝ᵥ (H *ᵥ u)).re / m + Real.log (Fintype.card d) / α := by
  let R := (m : ℂ)⁻¹ • vecMulVec u (star u)
  have hR : R.PosSemidef := (posSemidef_vecMulVec_self_star u).smul (by
    exact inv_nonneg.mpr (by exact_mod_cast hm.le) : (0 : ℂ) ≤ (m : ℂ)⁻¹)
  have hr : R.trace = 1 := by
    rw [show R = _ from rfl, trace_smul, trace_vecMulVec, dotProduct_comm, hu, smul_eq_mul,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hm.ne')]
  let τ : MState d := {
    M := ⟨_, hR.isHermitian.isSelfAdjoint⟩
    nonneg := HermitianMat.zero_le_iff.mpr hR
    tr := by
      refine (HermitianMat.trace_eq_re_trace
        (⟨_, hR.isHermitian.isSelfAdjoint⟩ : HermitianMat d ℂ)).trans ?_
      exact congrArg Complex.re hr }
  have he : (τ.M.mat * H).trace.re = (star u ⬝ᵥ (H *ᵥ u)).re / m := by
    change (R * H).trace.re = _
    rw [trace_mul_comm, show R = _ from rfl, Matrix.mul_smul, mul_vecMulVec,
      trace_smul, trace_vecMulVec, dotProduct_comm, smul_eq_mul, ← Complex.ofReal_inv,
      Complex.re_ofReal_mul, div_eq_inv_mul]
  have hf := freeEnergy_le hH ha τ
  rw [he] at hf
  have hg := freeEnergy_gibbsState hH ha
  rw [gibbsState_mat] at hg
  have hs := Sᵥₙ_le_log_d (gibbsState hH α)
  rw [Finset.card_univ] at hs
  rw [div_eq_inv_mul _ α]
  linarith [mul_le_mul_of_nonneg_left hs (inv_pos.mpr ha).le,
    mul_nonneg (inv_pos.mpr ha).le (Sᵥₙ_nonneg τ)]

end QM.Finite
