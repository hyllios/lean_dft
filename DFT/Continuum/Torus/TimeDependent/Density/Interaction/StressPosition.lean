/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Interaction.StressBound
import DFT.Continuum.Torus.TimeDependent.Density.Position.Momentum
import DFT.Continuum.Torus.TimeDependent.Density.Position.Stress
import DFT.Continuum.Torus.TimeDependent.Density.Interaction.SpectatorCancellation

/-!
# Physical interpretation of the asymmetric force estimate

## Main results

* `position_fullStress_bound` gives the regularized source as a position-space
  Sobolev function, with the weak spatial H¹ norms of the total momentum powers.
* `bracketPower_form_energy_bound` supplies the comparison to Definition 2.5.
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open ForMathlib UnitAddTorus

variable {D N : ℕ} [NeZero N]

/-- In position space the regularized full stress is an L² function. Its
real-order Sobolev norm is controlled by physical weak derivatives. -/
theorem position_fullStress_bound {w : UnitAddTorus (Fin D) → ℂ} (hw : PosVee w)
    {s s₁ s₂ : ℝ} (hs : 0 ≤ s) (h₁ : s ≤ s₁) (h₂ : s ≤ s₂) (hsum : s + D / 2 < s₁ + s₂) :
    ∃ C ≥ (0 : ℝ), ∀ ψ φ A B : TorusL2 (Fin N × Fin D),
      HasTotalMomMultiplier (fun q => (1 + kSq q) ^ (s₁ / 2)) ψ A →
      HasTotalMomMultiplier (fun q => (1 + kSq q) ^ (s₂ / 2)) φ B →
      MemWs 1 A → MemWs 1 B →
      ∃ f : TorusL2 (Fin D),
        (∀ m, (1 + kSq m : ℂ) * mFourierCoeff f m =
          qFullStress (mFourierCoeff w) (toWf ψ) (toWf φ) m) ∧
        MemHsR s (mFourierCoeff f) ∧
        √(normHsRSq s (mFourierCoeff f)) ≤ C * √(wsNormSq 1 A) * √(wsNormSq 1 B)
  := by
  obtain ⟨C, hC, h⟩ := qFullStress_bound (N := N) (posVee_veeAssumption hw) hs h₁ h₂ hsum
  obtain ⟨c, _, hc, _, hn⟩ := position_wsNormSq_comparable (N := N) (D := D)
  refine ⟨C * (√c)⁻¹ * (√c)⁻¹, by positivity, fun ψ φ A B hA hB ha hb => ?_⟩
  have hdom (x : TorusL2 (Fin N × Fin D)) (hx : MemWs 1 x) : MemHsN 1 (toWf x) :=
    (memHsN_iff_memWs _ _ (memL2N_toWf _)).mpr (by rwa [wfToL2_toWf])
  have hbound (x : TorusL2 (Fin N × Fin D)) (hx : MemWs 1 x) :
      √(normHsSqN 1 (toWf x)) ≤ (√c)⁻¹ * √(wsNormSq 1 x) := by
    rw [le_inv_mul_iff₀ (Real.sqrt_pos.mpr hc), ← Real.sqrt_mul hc.le]
    exact Real.sqrt_le_sqrt (hn x hx).1
  have hA' := (hasTotalMomMultiplier_iff _ _ _).mp hA
  have hB' := (hasTotalMomMultiplier_iff _ _ _).mp hB
  let g (m : Mom D) := ((1 + kSq m : ℝ) : ℂ)⁻¹ * qFullStress (mFourierCoeff w) (toWf ψ) (toWf φ) m
  obtain ⟨hg, hle⟩ := h (toWf ψ) (toWf φ) (hA' ▸ hdom A ha) (hB' ▸ hdom B hb)
  rw [← hA', ← hB'] at hle
  have hL : MemL2 g := Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun m =>
    le_mul_of_one_le_left (sq_nonneg _) (by linarith [Real.rpow_nonneg (kSq_nonneg m) s])) hg
  have hcG : mFourierCoeff (⇑(fnToL2 g hL)) = g := funext (mFourierCoeff_fnToL2 _ _)
  refine ⟨fnToL2 g hL, fun m => ?_, (by rw [hcG]; exact hg), ?_⟩
  · rw [hcG]
    dsimp only [g]
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, ← mul_assoc, mul_inv_cancel₀, one_mul]
    exact_mod_cast (bracket_pos m).ne'
  · rw [hcG]
    have := mul_le_mul (mul_le_mul_of_nonneg_left (hbound A ha) hC) (hbound B hb)
      (Real.sqrt_nonneg _) (by positivity)
    exact hle.trans (this.trans_eq (by ring))

/-- Under the paper's normalization of the Hamiltonian, the bracket-power H¹
norm is controlled by the single form at zero order and the two forms at
positive order. -/
theorem bracketPower_form_energy_bound {V : Fn D} (hV : VeeAssumption V)
    (hfloor : ∀ u : Wf N D, MemHsN 1 u → normL2SqN u ≤ rgQf V 0 u) (s : ℝ) (hs : 0 ≤ s) :
    ∃ C ≥ (0 : ℝ), ∀ a : Wf N D,
      let b := rgMul (fun q => (√(kSq q)) ^ s) a
      let A := rgMul (fun q => (1 + kSq q) ^ (s / 2)) a
      MemHsN 1 a → MemHsN 1 b → MemHsN 1 A ∧
        normHsSqN 1 A ≤ C * (if s = 0 then rgQf V 0 a else rgQf V 0 a + rgQf V 0 b)
  := by
  obtain ⟨K, hK, hco⟩ := rg_Qf_bounds (N := N) hV
  let M := 2 * (1 + K)
  have coef (a : Wf N D) (ha : MemHsN 1 a) : normHsSqN 1 a ≤ M * rgQf V 0 a := by
    have h := (hco K le_rfl a ha).1
    rw [rgQf_shift ha K 0, sub_zero] at h
    have := mul_le_mul_of_nonneg_left (hfloor _ ha) hK
    dsimp only [M]
    linarith
  refine ⟨2 ^ s * M, by dsimp [M]; positivity, fun a ha hb => ?_⟩
  by_cases hz : s = 0
  · subst s
    have hone : rgMul (fun _ => 1) a = a := by ext p; simp [rgMul]
    simpa only [zero_div, Real.rpow_zero, hone, ite_true, one_mul] using And.intro ha (coef a ha)
  let w (p : Fin N → Mom D) := 1 + kSqN p ^ 1
  let b := rgMul (fun q => (√(kSq q)) ^ s) a
  let A := rgMul (fun q => (1 + kSq q) ^ (s / 2)) a
  have hn (p : Fin N → Mom D) : ‖b p‖ ^ 2 = kSq (totalMom p) ^ s * ‖a p‖ ^ 2 := by
    simp only [b, rgMul, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [← Real.rpow_mul_natCast (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
      ← Real.rpow_mul (kSq_nonneg _)]
    congr 2
    ring
  have hn' (p : Fin N → Mom D) : ‖A p‖ ^ 2 = (1 + kSq (totalMom p)) ^ s * ‖a p‖ ^ 2 := by
    simp only [A, rgMul, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [← Real.rpow_mul_natCast (bracket_pos _).le]
    norm_num
  have hle p : w p * ‖A p‖ ^ 2 ≤ (2 ^ s) * (w p * ‖a p‖ ^ 2 + w p * ‖b p‖ ^ 2) := by
    rw [hn, hn']
    have he := mul_le_mul_of_nonneg_right (paper_aux_rpow_le (kSq_nonneg (totalMom p)) hs)
      (mul_nonneg (show 0 ≤ w p by dsimp only [w]; positivity [kSqN_nonneg p]) (sq_nonneg ‖a p‖))
    dsimp only [w] at *
    nlinarith only [he]
  have hA := Summable.of_nonneg_of_le (fun p => mul_nonneg
    (show 0 ≤ w p by dsimp only [w]; positivity [kSqN_nonneg p]) (sq_nonneg _))
    hle ((ha.add hb).mul_left (2 ^ s))
  refine ⟨hA, (hA.tsum_le_tsum hle ((ha.add hb).mul_left (2 ^ s))).trans ?_⟩
  rw [tsum_mul_left, ha.tsum_add hb, ite_eq_right_iff.mpr (fun h => (hz h).elim)]
  have hf := add_le_add (coef _ ha) (coef _ hb)
  rw [← mul_add] at hf
  exact (mul_le_mul_of_nonneg_left hf (Real.rpow_nonneg (by norm_num) s)).trans_eq
    (mul_assoc ..).symm

/-- Combining the kinetic marginal identity with spectator-pair cancellation
recovers the mixed force in (2.5) under the exchange symmetry of both states. -/
theorem qFullStress_eq_reduced {V : Fn D} (hV : VeeAssumption V)
    {a b : Wf N D} (ha : MemHsN 1 a) (hb : MemHsN 1 b) {fermionic : Bool}
    (hsa : IsSymm fermionic a) (hsb : IsSymm fermionic b) :
    qFullStress V a b = fun m =>
      -4 * (N : ℂ) * qKin a b m - 2 * (N : ℂ) * ((N : ℂ) - 1) * qVee V a b m
  := by
  classical
  have hd {x : Wf N D} (hx : MemHsN 1 x) (i : Fin D) :
      HasWeakDerivMulti (Pi.single (0, i) 1) (wfToL2 x (memL2N_of_memHsN hx))
        (wfToL2 (derivCoeff x i) (memL2N_derivCoeff hx i)) := by
    apply (hasWeakDerivMulti_iff _ _ _).mpr
    intro n
    rw [mFourierCoeff_wfToL2_apply, mFourierCoeff_wfToL2_apply,
      Fintype.prod_eq_single (0, i) (fun j hj => by simp [hj])]
    simp [derivCoeff]
  funext m
  have hk := qKin_eq_marginal_symbol ha hb _ _ (hd ha) (hd hb) m
  simp only [mFourierCoeff_rhoBilFn] at hk
  rw [qFullStress, qFullInteraction_eq_qVee hV ha hb hsa hsb, ← hk]
  ring

end DFT.Continuum.Torus.TimeDependent.Density
