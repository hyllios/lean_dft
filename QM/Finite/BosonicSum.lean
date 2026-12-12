/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Finite.BosonicCovariance

/-!
# Bosonic Matsubara inversion with static transitions

## Main results

* `tendsto_connectedBosonMode` recovers the symmetrized Gibbs covariance.
* `tendsto_density_modes` specializes to commuting density observables.
-/

namespace QM.Finite
open Matrix Complex Filter Topology ThermalSpectrum
noncomputable section

private def modeSum (β : ℝ) (N : ℕ) (f : ℝ → ℂ) :=
  (β : ℂ)⁻¹ * ∑ n ∈ Finset.Ico (-(N : ℤ)) N,
    ∫ t in (0 : ℝ)..β, Complex.exp (I * bosonFreq β n * t) * f t

private lemma static_limit {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun N => modeSum β N (fun _ => 1)) atTop (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop 0] with N hN
  unfold modeSum
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_Ico.mpr ⟨by omega,by omega⟩)]
  · simp [bosonFreq, hβ.ne']
  · intro n _ hn
    have hω : bosonFreq β n ≠ 0 := by
      unfold bosonFreq
      exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (Int.cast_ne_zero.mpr hn))
        Real.pi_ne_zero) hβ.ne'
    simp only [mul_one, integral_exp_mul_complex (mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr hω)),
      cexp_bosonFreq hβ.ne']
    simp

private lemma exp_limit {β : ℝ} (hβ : 0 < β) (e : ℝ) :
    Tendsto (fun N => modeSum β N (fun t => Complex.exp (e * (t : ℂ))))
      atTop (𝓝 ((1 + Complex.exp ((e : ℂ) * β)) / 2)) := by
  by_cases he : e = 0
  · subst e
    simpa [show (1 + 1 : ℂ) / 2 = 1 by norm_num] using static_limit hβ
  let x : ℂ := ↑(β * e / (2 * Real.pi)) * I
  have hx : x ∈ integerComplement := by
    rintro ⟨n, hn⟩
    have hi := congrArg Complex.im hn
    simp only [x, intCast_im, mul_I_im, ofReal_re] at hi
    exact (div_ne_zero (mul_ne_zero hβ.ne' he) (mul_ne_zero two_ne_zero Real.pi_ne_zero)) hi.symm
  have hp : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hb := ofReal_ne_zero.mpr hβ.ne'
  let c : ℂ := -(2 * Real.pi * I)
  let y := Complex.exp ((e : ℂ) * β)
  have hy : y ≠ 1 := by
    dsimp [y]
    rw [← ofReal_mul, ← ofReal_exp]
    exact_mod_cast (show Real.exp (e * β) ≠ 1 by simpa using mul_ne_zero he hβ.ne')
  have h := (tendsto_sum_Ico_inv_sub_int hx).const_mul ((y - 1) * c⁻¹)
  have ht (n : ℤ) : I * bosonFreq β n + e = c / β * (x - n) := by
    dsimp [bosonFreq, c, x]
    push_cast
    field_simp
    ring_nf
    simp [I_sq]
  have hs (N : ℕ) : modeSum β N (fun t => Complex.exp (e * (t : ℂ))) =
      (y - 1) * c⁻¹ * ∑ n ∈ Finset.Ico (-(N : ℤ)) N, (x - n)⁻¹ := by
    unfold modeSum
    simp only [Finset.mul_sum, ← Complex.exp_add, ← add_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hn : I * bosonFreq β n + e ≠ 0 := by
      intro hz
      exact he (by simpa using congrArg Complex.re hz)
    rw [integral_exp_mul_complex hn, add_mul, exp_add, cexp_bosonFreq hβ.ne',
      one_mul, ofReal_zero, mul_zero, Complex.exp_zero, ht]
    change (β : ℂ)⁻¹ * ((y - 1) / _) = _
    rw [div_eq_mul_inv, _root_.mul_inv_rev, inv_div]
    field_simp
  have hxexp : Complex.exp (2 * Real.pi * I * (-x)) = y := by
    unfold y
    congr 1
    dsimp [x]
    push_cast
    field_simp
    ring_nf
    simp [I_sq]
  simp_rw [hs]
  convert h using 2
  rw [show cot (Real.pi * x) = -cot (Real.pi * (-x)) by simp [cot_eq_cos_div_sin, div_neg_eq_neg_div],
    cot_pi_eq_exp_ratio, hxexp]
  change (1 + y) / 2 = _
  dsimp only [c]
  field_simp [sub_ne_zero.mpr (Ne.symm hy), hp, I_ne_zero]
  ring_nf
  simp [I_sq, add_comm]
private def Inverts (β : ℝ) (f : ℝ → ℂ) : Prop :=
  Continuous f ∧ Tendsto (fun N => modeSum β N f) atTop (𝓝 ((f 0 + f β) / 2))

private lemma inverts_term {β : ℝ} (hβ : 0 < β) (a : ℂ) (e : ℝ) :
    Inverts β (fun t => a * Complex.exp (e * (t : ℂ))) := by
  refine ⟨by fun_prop, ?_⟩
  have ht := (exp_limit hβ e).const_mul a
  simp only [ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  rw [show (a + a * Complex.exp (e * (β : ℂ))) / 2 =
    a * ((1 + Complex.exp (e * (β : ℂ))) / 2) by ring]
  apply ht.congr'
  filter_upwards with N
  simp only [modeSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [mul_left_comm a, ← intervalIntegral.integral_const_mul]
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  ring

private lemma inverts_sum {β : ℝ} {ι : Type*} [Fintype ι] {f : ι → ℝ → ℂ}
    (h : ∀ i, Inverts β (f i)) : Inverts β (fun t => ∑ i, f i t) := by
  refine ⟨continuous_finsetSum _ fun i _ => (h i).1, ?_⟩
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  apply (tendsto_finsetSum _ (fun i _ => (h i).2)).congr'
  filter_upwards with N
  have hi (n : ℤ) (i : ι) : Continuous (fun t : ℝ =>
      Complex.exp (I * bosonFreq β n * t) * f i t) :=
    Continuous.mul (by fun_prop) (h i).1
  simp only [modeSum, Finset.mul_sum, intervalIntegral.integral_finsetSum
    (fun i _ => (hi _ i).intervalIntegrable ..)]
  exact Finset.sum_comm

variable {d : Type*} [Fintype d] [DecidableEq d] {K : Matrix d d ℂ}

private lemma inverts_trace (hK : K.IsHermitian) {β : ℝ} (hβ : 0 < β)
    (A B : Matrix d d ℂ) (a : ℂ) :
    Inverts β (fun t => trace (gibbs K β * heisIm K t A * B) - a) := by
  let E := hK.eigenvalues
  let b := hK.eigenvectorBasis
  let f (k l : d) (t : ℝ) := (prob β E k * (elem b A k l * elem b B l k)) *
    Complex.exp (↑(E k - E l) * (t : ℂ))
  have hf : Inverts β (fun t => ∑ k, ∑ l, f k l t) :=
    inverts_sum (f := fun k t => ∑ l, f k l t) fun k =>
      inverts_sum (f := f k) fun l => inverts_term hβ _ _
  have ht (t : ℝ) : trace (gibbs K β * heisIm K t A * B) = ∑ k, ∑ l, f k l t := by
    rw [heisIm, trace_heisC b (mulVec_eigenvectorBasis' hK) hK]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [show I * -(I * (t : ℂ)) = (t : ℂ) by rw [mul_neg, ← mul_assoc, I_mul_I, neg_one_mul, neg_neg]]
    simp only [f, E, ofReal_sub]
    ring
  simp_rw [ht]
  let g (i : Bool) (t : ℝ) := if i then ∑ k, ∑ l, f k l t else -a
  have hg (i) : Inverts β (g i) := by
    cases i
    · simpa [g] using inverts_term hβ (-a) 0
    · exact hf
  simpa [g, sub_eq_add_neg, add_comm] using inverts_sum hg

/-- Symmetric Matsubara inversion gives the average of both one-sided limits.
Equal-energy matrix elements contribute through the zero frequency. -/
theorem tendsto_connectedBosonMode (hK : K.IsHermitian) {β : ℝ} (hβ : 0 < β)
    (A B : Matrix d d ℂ) :
    Tendsto (fun N : ℕ => (β : ℂ)⁻¹ * ∑ n ∈ Finset.Ico (-(N : ℤ)) N,
      connectedBosonMode K β A B n) atTop
      (𝓝 ((gibbsCovariance K β A B + gibbsCovariance K β B A) / 2)) := by
  have ht := (inverts_trace hK hβ A B
    (expect (gibbs K β) A * expect (gibbs K β) B)).2
  have he : trace (gibbs K β * heisIm K β A * B) = trace (gibbs K β * (B * A)) := by
    rw [heisIm, kms hK, neg_add_cancel, show heisC K 0 A = A by
      simpa [heisIm] using heisIm_zero K A, Matrix.mul_assoc]
  dsimp only at ht
  rw [heisIm_zero, Matrix.mul_assoc, he] at ht
  unfold gibbsCovariance
  rw [mul_comm (expect (gibbs K β) B) (expect (gibbs K β) A)]
  apply ht.congr'
  filter_upwards with N
  unfold modeSum connectedBosonMode
  congr 1
  refine Finset.sum_congr rfl fun n _ => intervalIntegral.integral_congr ?_
  intro t ht
  rw [Set.uIcc_of_le hβ.le] at ht
  simp [matsubaraGreen, ht.1]

/-- Commuting density observables have no ordering jump, even when neither
observable commutes with the Hamiltonian. -/
theorem tendsto_density_modes (hK : K.IsHermitian) {β : ℝ} (hβ : 0 < β)
    {A B : Matrix d d ℂ} (hAB : Commute A B) :
    Tendsto (fun N : ℕ => (β : ℂ)⁻¹ * ∑ n ∈ Finset.Ico (-(N : ℤ)) N,
      connectedBosonMode K β A B n) atTop (𝓝 (gibbsCovariance K β A B)) := by
  have he : gibbsCovariance K β B A = gibbsCovariance K β A B := by
    unfold gibbsCovariance
    rw [hAB.eq, mul_comm (expect (gibbs K β) B)]
  simpa only [he, add_self_div_two] using tendsto_connectedBosonMode hK hβ A B

end
end QM.Finite
