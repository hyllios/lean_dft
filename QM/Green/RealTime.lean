/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.Green.GibbsState

/-!
# Greater, lesser, advanced and time-ordered Green's functions

For a matrix `ρ` on the Fock space (a density matrix; `proj Ψ` for a pure state) and `t ∈ ℝ`:
* `G^>_ij(t) = -i Tr(ρ c_i(t) c_j†)`, `G^<_ij(t) = i Tr(ρ c_j† c_i(t))`;
* `G^A_ij(t) = i θ(-t) Tr(ρ {c_i(t), c_j†})`;
* `G^T_ij(t) = -i Tr(ρ 𝒯 c_i(t) c_j†)`, that is `G^>(t)` for `t > 0` and `G^<(t)` for `t ≤ 0`.

The retarded function `greenRetState` and its transform `greenState` are in
`QM.Green.GibbsState`.

## Main definitions

* `greenGtrState`, `greenLessState`, `greenAdvState`, `greenTOState`: the four functions above.
* `greenAdvZ H ρ z = ∫_{-∞}^0 e^{izt} G^A(t) dt` (for `Im z < 0`).

## Main results

* `greenRetState_eq`, `greenAdvState_eq`, `greenTOState_eq_ret_add_less`,
  `greenTOState_eq_adv_add_gtr`, `greenRetState_sub_greenAdvState`: the relations
  `G^R = θ(t)(G^> - G^<)`, `G^A = -θ(-t)(G^> - G^<)`, `G^T = G^R + G^< = G^A + G^>`.
* `greenLessState_zero`, `greenGtrState_zero_sub`: `G^<_ij(0) = i γ_ji` and
  `G^>(0) - G^<(0) = -i δ_ij Tr ρ`.
* `greenAdvState_eq_star`: `G^A_ij(t) = conj(G^R_ji(-t))` for a Hermitian `ρ` commuting with `H`.
* `greenGtr_eq_sum`, `greenLess_eq_sum`: the Lehmann form of `G^>`, `G^<` for an eigenstate.
* `greenAdvZ_eq_sum`, `greenAdvZ_eq_conjTranspose`: `G^A(z) = Σ_k W_k / (z - ω_k)` for
  `Im z < 0`, and `G^A(z) = G^R(z̄)†`.
* `greenTO_fourier_eq_sum`: the damped Fourier transform of the time-ordered function,
  `Σ_n W_n / (ω - ω_n + iη) + Σ_m W_m / (ω - ω_m - iη)`.
* `greenGtrState_eq_sum_ens`, …: for an ensemble of eigenstates each function is the weighted sum
  of the eigenstate functions.
-/

open QM.Finite

namespace QM.Green

open Matrix Complex QM.ManyBody MeasureTheory
open scoped ComplexOrder

variable {M : ℕ}

/-! ### Definitions -/

/-- The greater Green's function `G^>_ij(t) = -i Tr(ρ c_i(t) c_j†)`. -/
noncomputable def greenGtrState (H ρ : FockOp M) (i j : Fin M) (t : ℝ) : ℂ :=
  -I * trace (ρ * toFockCLM.symm (heis H t (annOp i) * creOp j))

/-- The lesser Green's function `G^<_ij(t) = i Tr(ρ c_j† c_i(t))`. -/
noncomputable def greenLessState (H ρ : FockOp M) (i j : Fin M) (t : ℝ) : ℂ :=
  I * trace (ρ * toFockCLM.symm (creOp j * heis H t (annOp i)))

/-- The advanced Green's function `G^A_ij(t) = i θ(-t) Tr(ρ {c_i(t), c_j†})`. -/
noncomputable def greenAdvState (H ρ : FockOp M) (i j : Fin M) (t : ℝ) : ℂ :=
  if t < 0 then
    I * trace (ρ * toFockCLM.symm (heis H t (annOp i) * creOp j + creOp j * heis H t (annOp i)))
  else 0

/-- The time-ordered Green's function `G^T_ij(t) = -i Tr(ρ 𝒯 c_i(t) c_j†)`: `G^>(t)` for `t > 0`
and `G^<(t)` for `t ≤ 0` (at equal times the creation operator is put to the left). -/
noncomputable def greenTOState (H ρ : FockOp M) (i j : Fin M) (t : ℝ) : ℂ :=
  if 0 < t then greenGtrState H ρ i j t else greenLessState H ρ i j t

/-- The transform `G^A_ij(z) = ∫_{-∞}^0 e^{izt} G^A_ij(t) dt` of the advanced function. -/
noncomputable def greenAdvZ (H ρ : FockOp M) (z : ℂ) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.of fun i j => ∫ t in Set.Iio (0 : ℝ), Complex.exp (I * z * t) * greenAdvState H ρ i j t

/-! ### Relations between the real-time functions -/

section Relations

variable (H ρ : FockOp M) (i j : Fin M)

/-- `Tr(ρ {c_i(t), c_j†}) = i (G^>(t) - G^<(t))`. -/
lemma trace_mul_anticomm (t : ℝ) :
    trace (ρ * toFockCLM.symm (heis H t (annOp i) * creOp j + creOp j * heis H t (annOp i))) =
      I * (greenGtrState H ρ i j t - greenLessState H ρ i j t) := by
  rw [map_add, Matrix.mul_add, trace_add, greenGtrState, greenLessState]
  set a := trace (ρ * toFockCLM.symm (heis H t (annOp i) * creOp j))
  set b := trace (ρ * toFockCLM.symm (creOp j * heis H t (annOp i)))
  linear_combination (a + b) * I_sq

/-- `G^R(t) = θ(t) (G^>(t) - G^<(t))`. -/
theorem greenRetState_eq (t : ℝ) :
    greenRetState H ρ i j t =
      if 0 < t then greenGtrState H ρ i j t - greenLessState H ρ i j t else 0 := by
  unfold greenRetState
  split_ifs
  · rw [trace_mul_anticomm, ← mul_assoc, neg_mul, I_mul_I, neg_neg, one_mul]
  · rfl

/-- `G^A(t) = -θ(-t) (G^>(t) - G^<(t))`. -/
theorem greenAdvState_eq (t : ℝ) :
    greenAdvState H ρ i j t =
      if t < 0 then -(greenGtrState H ρ i j t - greenLessState H ρ i j t) else 0 := by
  unfold greenAdvState
  split_ifs
  · rw [trace_mul_anticomm, ← mul_assoc, I_mul_I, neg_one_mul]
  · rfl

/-- `G^T = G^R + G^<` (for all `t`). -/
theorem greenTOState_eq_ret_add_less (t : ℝ) :
    greenTOState H ρ i j t = greenRetState H ρ i j t + greenLessState H ρ i j t := by
  rw [greenTOState, greenRetState_eq]
  split_ifs <;> ring

/-- `G^T = G^A + G^>` for `t ≠ 0`. -/
theorem greenTOState_eq_adv_add_gtr {t : ℝ} (ht : t ≠ 0) :
    greenTOState H ρ i j t = greenAdvState H ρ i j t + greenGtrState H ρ i j t := by
  rw [greenTOState, greenAdvState_eq]
  rcases lt_or_gt_of_ne ht with h | h
  · simp [h, not_lt.2 h.le]
  · simp [h, not_lt.2 h.le]

/-- `G^R - G^A = G^> - G^<` for `t ≠ 0`. -/
theorem greenRetState_sub_greenAdvState {t : ℝ} (ht : t ≠ 0) :
    greenRetState H ρ i j t - greenAdvState H ρ i j t =
      greenGtrState H ρ i j t - greenLessState H ρ i j t := by
  rw [greenRetState_eq, greenAdvState_eq]
  rcases lt_or_gt_of_ne ht with h | h
  · simp [h, not_lt.2 h.le]
  · simp [h, not_lt.2 h.le]

lemma heis_zero (A : Fock M →L[ℂ] Fock M) : heis H 0 A = A := by
  simp [heis, evol_zero]

/-- `G^<_ij(0) = i γ_ji` with the one-body density matrix `γ_ji = Tr(ρ c_j† c_i)`. -/
theorem greenLessState_zero : greenLessState H ρ i j 0 = I * trace (ρ * (cre j * ann i)) := by
  rw [greenLessState, heis_zero, creOp, annOp, ← map_mul, StarAlgEquiv.symm_apply_apply]

/-- `G^>_ij(0) - G^<_ij(0) = -i δ_ij Tr ρ` (the anticommutation relation). -/
theorem greenGtrState_zero_sub :
    greenGtrState H ρ i j 0 - greenLessState H ρ i j 0 =
      -I * (if i = j then trace ρ else 0) := by
  have h := trace_mul_anticomm H ρ i j 0
  rw [heis_zero, creOp, annOp, ← map_mul, ← map_mul, ← map_add, StarAlgEquiv.symm_apply_apply,
    ann_mul_cre_add, mul_ite, mul_one, mul_zero, apply_ite trace, trace_zero] at h
  set d := greenGtrState H ρ i j 0 - greenLessState H ρ i j 0
  linear_combination I * h + d * I_sq

end Relations

/-! ### Stationary states: `G^A` is the adjoint of `G^R` -/

section Stationary

variable {H ρ : FockOp M}

lemma evol_neg_mul (hH : H.IsHermitian) (s : ℝ) : evol H (-s) * evol H s = 1 := by
  apply ContinuousLinearMap.coe_injective
  refine (hH.eigenvectorBasis.toBasis).ext fun n => ?_
  simp only [OrthonormalBasis.coe_toBasis, ContinuousLinearMap.coe_coe, mul_apply_eq_comp,
    one_apply_eq_self]
  have hφ := toFockCLM_eigenvectorBasis hH n
  rw [evol_apply_of_eigen hφ, map_smul, evol_apply_of_eigen hφ, smul_smul, ← Complex.exp_add]
  have : -(s : ℂ) * I * (hH.eigenvalues n : ℂ) + -((-s : ℝ) : ℂ) * I * (hH.eigenvalues n : ℂ) =
      0 := by
    push_cast; ring
  rw [this, Complex.exp_zero, one_smul]

lemma evol_mul_neg (hH : H.IsHermitian) (s : ℝ) : evol H s * evol H (-s) = 1 := by
  simpa using evol_neg_mul hH (-s)

lemma heis_mul (hH : H.IsHermitian) (s : ℝ) (A B : Fock M →L[ℂ] Fock M) :
    heis H s (A * B) = heis H s A * heis H s B := by
  simp only [heis, mul_assoc]
  rw [← mul_assoc (evol H s) (evol H (-s)), evol_mul_neg hH, one_mul]

lemma heis_heis_neg (hH : H.IsHermitian) (s : ℝ) (A : Fock M →L[ℂ] Fock M) :
    heis H s (heis H (-s) A) = A := by
  simp only [heis, neg_neg, mul_assoc]
  rw [evol_neg_mul hH, mul_one, ← mul_assoc, evol_neg_mul hH, one_mul]

lemma star_add_clm (A B : Fock M →L[ℂ] Fock M) : star (A + B) = star A + star B := by
  simp only [ContinuousLinearMap.star_eq_adjoint, map_add]

lemma star_heis (hH : H.IsHermitian) (s : ℝ) (A : Fock M →L[ℂ] Fock M) :
    star (heis H s A) = heis H s (star A) := by
  rw [heis, heis, star_mul, star_mul, star_evol hH, star_evol hH, neg_neg]
  exact (mul_assoc _ _ _).symm

lemma star_annOp (i : Fin M) : star (annOp i) = creOp i := by
  rw [creOp_eq_adjoint, ContinuousLinearMap.star_eq_adjoint]

lemma star_creOp (i : Fin M) : star (creOp i) = annOp i := by
  rw [annOp_eq_adjoint, ContinuousLinearMap.star_eq_adjoint]

/-- A matrix commuting with `H` commutes with the time evolution. -/
lemma commute_evol (hc : Commute ρ H) (s : ℝ) : Commute (toFockCLM ρ) (evol H s) :=
  ((hc.map toFockCLM).smul_right _).exp_right

/-- For `ρ` commuting with `H`, `Tr(ρ X(s)) = Tr(ρ X)`. -/
lemma trace_mul_heis (hH : H.IsHermitian) (hc : Commute ρ H) (s : ℝ) (X : Fock M →L[ℂ] Fock M) :
    trace (ρ * toFockCLM.symm (heis H s X)) = trace (ρ * toFockCLM.symm X) := by
  have hV : Commute ρ (toFockCLM.symm (evol H (-s))) := by
    simpa using (commute_evol hc (-s)).map toFockCLM.symm
  have h1 : toFockCLM.symm (evol H s) * toFockCLM.symm (evol H (-s)) = 1 := by
    rw [← map_mul, evol_mul_neg hH, map_one]
  rw [heis, map_mul, map_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hV.eq, trace_mul_comm,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, Matrix.one_mul]

/-- For a Hermitian `ρ` commuting with `H` (an eigenstate, a Gibbs state):
`G^A_ij(t) = conj(G^R_ji(-t))`. -/
theorem greenAdvState_eq_star (hH : H.IsHermitian) (hρ : ρ.IsHermitian) (hc : Commute ρ H)
    (i j : Fin M) (t : ℝ) : greenAdvState H ρ i j t = star (greenRetState H ρ j i (-t)) := by
  unfold greenAdvState greenRetState
  by_cases ht : t < 0
  · rw [ite_eq_left ht, ite_eq_left (neg_pos.2 ht)]
    have hstar : star (heis H (-t) (annOp j) * creOp i + creOp i * heis H (-t) (annOp j)) =
        annOp i * heis H (-t) (creOp j) + heis H (-t) (creOp j) * annOp i := by
      rw [star_add_clm, star_mul, star_mul, star_heis hH, star_annOp, star_creOp]
    have hheis : heis H t (annOp i * heis H (-t) (creOp j) + heis H (-t) (creOp j) * annOp i) =
        heis H t (annOp i) * creOp j + creOp j * heis H t (annOp i) := by
      rw [heis_add, heis_mul hH, heis_mul hH, heis_heis_neg hH]
    rw [star_mul', ← trace_conjTranspose, conjTranspose_mul, hρ.eq, ← star_eq_conjTranspose,
      ← map_star, hstar, trace_mul_comm _ ρ, ← hheis, trace_mul_heis hH hc t]
    simp
  · rw [ite_eq_right ht, ite_eq_right (by linarith : ¬ (0 : ℝ) < -t)]
    simp

end Stationary

/-! ### Lehmann representations for an eigenstate -/

section Lehmann

variable {H : FockOp M} (hH : H.IsHermitian) {Ψ : Fock M} {E₀ : ℝ}
  (hΨ : toFockCLM H Ψ = (E₀ : ℂ) • Ψ)

/-- `Tr(|Ψ⟩⟨Ψ| X) = ⟨Ψ, X Ψ⟩`. -/
lemma trace_proj_mul_symm (Ψ : Fock M) (X : Fock M →L[ℂ] Fock M) :
    trace (proj Ψ * toFockCLM.symm X) = inner ℂ Ψ (X Ψ) := by
  simpa using trace_sum_proj_mul (fun _ : Unit => Ψ) (fun _ => 1) X

lemma greenRetState_proj (H : FockOp M) (Ψ : Fock M) (i j : Fin M) (t : ℝ) :
    greenRetState H (proj Ψ) i j t = greenRet H Ψ i j t := by
  simp only [greenRetState, greenRet, trace_proj_mul_symm]

include hH hΨ

/-- **Lehmann form of `G^>`**: `G^>_ij(t) = -i Σ_n W_n,ij e^{-iω_n t}` for all `t`. -/
theorem greenGtr_eq_sum (i j : Fin M) (t : ℝ) :
    greenGtrState H (proj Ψ) i j t = -I * ∑ n, lehmannWeight hH Ψ (.inl n) i j *
      Complex.exp (-I * (lehmannPole hH E₀ (.inl n) : ℂ) * t) := by
  rw [greenGtrState, trace_proj_mul_symm, inner_heis_mul_creOp_eq_sum hH hΨ]

/-- **Lehmann form of `G^<`**: `G^<_ij(t) = i Σ_m W_m,ij e^{-iω_m t}` for all `t`. -/
theorem greenLess_eq_sum (i j : Fin M) (t : ℝ) :
    greenLessState H (proj Ψ) i j t = I * ∑ m, lehmannWeight hH Ψ (.inr m) i j *
      Complex.exp (-I * (lehmannPole hH E₀ (.inr m) : ℂ) * t) := by
  rw [greenLessState, trace_proj_mul_symm, inner_creOp_mul_heis_eq_sum hH hΨ]

/-- `G^A_ij(t) = i Σ_k W_k,ij e^{-iω_k t}` for `t < 0`. -/
lemma greenAdv_eq_sum (i j : Fin M) {t : ℝ} (ht : t < 0) :
    greenAdvState H (proj Ψ) i j t = I * ∑ k, lehmannWeight hH Ψ k i j *
      Complex.exp (-I * (lehmannPole hH E₀ k : ℂ) * t) := by
  rw [greenAdvState_eq, ite_eq_left ht, greenGtr_eq_sum hH hΨ, greenLess_eq_sum hH hΨ,
    Fintype.sum_sum_type]
  ring

/-- **Lehmann form of the advanced function**: `G^A(z) = Σ_k W_k / (z - ω_k)` for `Im z < 0`. -/
theorem greenAdvZ_eq_sum {z : ℂ} (hz : z.im < 0) :
    greenAdvZ H (proj Ψ) z = ∑ k, (1 / (z - lehmannPole hH E₀ k)) • lehmannWeight hH Ψ k := by
  ext i j
  have hre : ∀ k, 0 < (I * (z - lehmannPole hH E₀ k)).re := by
    intro k; simp [Complex.mul_re]; linarith
  have hne : ∀ k, I * (z - lehmannPole hH E₀ k) ≠ 0 := by
    intro k h; have := hre k; rw [h] at this; simp at this
  have heq : Set.EqOn (fun t : ℝ => Complex.exp (I * z * t) * greenAdvState H (proj Ψ) i j t)
      (fun t : ℝ => ∑ k, (I * lehmannWeight hH Ψ k i j) *
        Complex.exp (I * (z - lehmannPole hH E₀ k) * t)) (Set.Iio 0) := by
    intro t ht
    simp only
    rw [greenAdv_eq_sum hH hΨ i j ht, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : Complex.exp (I * z * t) * Complex.exp (-I * (lehmannPole hH E₀ k : ℂ) * t) =
        Complex.exp (I * (z - lehmannPole hH E₀ k) * t) := by
      rw [← Complex.exp_add]; ring_nf
    rw [← this]; ring
  simp only [greenAdvZ, of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [setIntegral_congr_fun measurableSet_Iio heq, ← integral_Iic_eq_integral_Iio,
    integral_finsetSum]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul, integral_exp_mul_complex_Iic (hre k), Complex.ofReal_zero, mul_zero,
      Complex.exp_zero]
    have hz' : z - lehmannPole hH E₀ k ≠ 0 := fun h => hne k (by rw [h, mul_zero])
    field_simp
  · intro k _
    exact (integrableOn_exp_mul_complex_Iic (hre k) 0).const_mul _

/-- `G^A(z) = G^R(z̄)†` for `Im z < 0`. -/
theorem greenAdvZ_eq_conjTranspose {z : ℂ} (hz : z.im < 0) :
    greenAdvZ H (proj Ψ) z = (greenState H (proj Ψ) (star z))ᴴ := by
  have hz' : 0 < (star z).im := by rw [Complex.star_def, Complex.conj_im]; linarith
  rw [greenAdvZ_eq_sum hH hΨ hz]
  ext i j
  simp only [conjTranspose_apply, greenState, of_apply, greenRetState_proj, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul]
  rw [← greenZ, greenZ_eq_sum hH hΨ j i hz', star_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [star_div₀, (lehmannWeight_posSemidef hH Ψ k).isHermitian.apply, star_sub, star_star,
    Complex.star_def, Complex.conj_ofReal]
  ring

/-- **The time-ordered function in frequency**: for `η > 0` and real `ω`,
`∫ e^{iωt - η|t|} G^T(t) dt = Σ_n W_n / (ω - ω_n + iη) + Σ_m W_m / (ω - ω_m - iη)`. -/
theorem greenTO_fourier_eq_sum (i j : Fin M) {η : ℝ} (hη : 0 < η) (ω : ℝ) :
    ∫ t : ℝ, Complex.exp (I * ω * t - η * |t|) * greenTOState H (proj Ψ) i j t =
      ∑ n, lehmannWeight hH Ψ (.inl n) i j / (ω - lehmannPole hH E₀ (.inl n) + I * η) +
      ∑ m, lehmannWeight hH Ψ (.inr m) i j / (ω - lehmannPole hH E₀ (.inr m) - I * η) := by
  set aP : Finset (Fin M) → ℂ := fun n => I * (ω - lehmannPole hH E₀ (.inl n)) - η
  set aH : Finset (Fin M) → ℂ := fun m => I * (ω - lehmannPole hH E₀ (.inr m)) + η
  have hP : ∀ n, (aP n).re < 0 := by intro n; simp [aP, Complex.mul_re]; linarith
  have hH' : ∀ m, 0 < (aH m).re := by intro m; simp [aH, Complex.mul_re]; linarith
  have eR : Set.EqOn
      (fun t : ℝ => Complex.exp (I * ω * t - η * |t|) * greenTOState H (proj Ψ) i j t)
      (fun t : ℝ => ∑ n, (-I * lehmannWeight hH Ψ (.inl n) i j) * Complex.exp (aP n * t))
      (Set.Ioi 0) := by
    intro t ht
    simp only [greenTOState, ite_eq_left (show (0 : ℝ) < t from ht), greenGtr_eq_sum hH hΨ,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    have : Complex.exp (I * ω * t - η * |t|) *
        Complex.exp (-I * (lehmannPole hH E₀ (.inl n) : ℂ) * t) = Complex.exp (aP n * t) := by
      rw [← Complex.exp_add, abs_of_pos (show (0 : ℝ) < t from ht)]; simp only [aP]; ring_nf
    rw [← this]; ring
  have eL : Set.EqOn
      (fun t : ℝ => Complex.exp (I * ω * t - η * |t|) * greenTOState H (proj Ψ) i j t)
      (fun t : ℝ => ∑ m, (I * lehmannWeight hH Ψ (.inr m) i j) * Complex.exp (aH m * t))
      (Set.Iic 0) := by
    intro t ht
    have ht' : t ≤ 0 := ht
    simp only [greenTOState, ite_eq_right (not_lt.2 ht'), greenLess_eq_sum hH hΨ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    have : Complex.exp (I * ω * t - η * |t|) *
        Complex.exp (-I * (lehmannPole hH E₀ (.inr m) : ℂ) * t) = Complex.exp (aH m * t) := by
      rw [← Complex.exp_add, abs_of_nonpos ht']; simp only [aH]; push_cast; ring_nf
    rw [← this]; ring
  have iR : IntegrableOn (fun t : ℝ => ∑ n, (-I * lehmannWeight hH Ψ (.inl n) i j) *
      Complex.exp (aP n * t)) (Set.Ioi 0) :=
    integrable_finsetSum _ fun n _ => (integrableOn_exp_mul_complex_Ioi (hP n) 0).const_mul _
  have iL : IntegrableOn (fun t : ℝ => ∑ m, (I * lehmannWeight hH Ψ (.inr m) i j) *
      Complex.exp (aH m * t)) (Set.Iic 0) :=
    integrable_finsetSum _ fun m _ => (integrableOn_exp_mul_complex_Iic (hH' m) 0).const_mul _
  rw [← intervalIntegral.integral_Iic_add_Ioi (b := 0) (iL.congr_fun eL.symm measurableSet_Iic)
      (iR.congr_fun eR.symm measurableSet_Ioi),
    setIntegral_congr_fun measurableSet_Iic eL, setIntegral_congr_fun measurableSet_Ioi eR,
    integral_finsetSum _ fun m _ => (integrableOn_exp_mul_complex_Iic (hH' m) 0).const_mul _,
    integral_finsetSum _ fun n _ => (integrableOn_exp_mul_complex_Ioi (hP n) 0).const_mul _,
    add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun n _ => ?_
    rw [integral_const_mul, integral_exp_mul_complex_Ioi (hP n), Complex.ofReal_zero, mul_zero,
      Complex.exp_zero]
    have h1 : aP n ≠ 0 := fun h => by have := hP n; rw [h] at this; simp at this
    have h2 : (ω : ℂ) - lehmannPole hH E₀ (.inl n) + I * η ≠ 0 := by
      intro h; have := congrArg Complex.im h; simp at this; linarith
    have e : aP n = I * ((ω : ℂ) - lehmannPole hH E₀ (.inl n) + I * η) := by
      simp only [aP]; ring_nf; rw [I_sq]; ring
    rw [e]; field_simp
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [integral_const_mul, integral_exp_mul_complex_Iic (hH' m), Complex.ofReal_zero, mul_zero,
      Complex.exp_zero]
    have h2 : (ω : ℂ) - lehmannPole hH E₀ (.inr m) - I * η ≠ 0 := by
      intro h; have := congrArg Complex.im h; simp at this; linarith
    have e : aH m = I * ((ω : ℂ) - lehmannPole hH E₀ (.inr m) - I * η) := by
      simp only [aH]; ring_nf; rw [I_sq]; ring
    rw [e]; field_simp

end Lehmann

/-! ### Ensembles of eigenstates -/

section Ensemble

variable {ι : Type*} [Fintype ι] (H : FockOp M) (b : ι → Fock M) (w : ι → ℝ) (i j : Fin M) (t : ℝ)

/-- `G^>` of an ensemble is the weighted sum of the pure-state `G^>`'s. -/
theorem greenGtrState_eq_sum_ens :
    greenGtrState H (∑ k, ((w k : ℝ) : ℂ) • proj (b k)) i j t =
      ∑ k, (w k : ℂ) * greenGtrState H (proj (b k)) i j t := by
  simp only [greenGtrState, trace_sum_proj_mul, trace_proj_mul_symm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- `G^<` of an ensemble is the weighted sum of the pure-state `G^<`'s. -/
theorem greenLessState_eq_sum_ens :
    greenLessState H (∑ k, ((w k : ℝ) : ℂ) • proj (b k)) i j t =
      ∑ k, (w k : ℂ) * greenLessState H (proj (b k)) i j t := by
  simp only [greenLessState, trace_sum_proj_mul, trace_proj_mul_symm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- `G^A` of an ensemble is the weighted sum of the pure-state `G^A`'s. -/
theorem greenAdvState_eq_sum_ens :
    greenAdvState H (∑ k, ((w k : ℝ) : ℂ) • proj (b k)) i j t =
      ∑ k, (w k : ℂ) * greenAdvState H (proj (b k)) i j t := by
  simp only [greenAdvState_eq, greenGtrState_eq_sum_ens, greenLessState_eq_sum_ens]
  split_ifs
  · rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  · simp

/-- `G^T` of an ensemble is the weighted sum of the pure-state `G^T`'s. -/
theorem greenTOState_eq_sum_ens :
    greenTOState H (∑ k, ((w k : ℝ) : ℂ) • proj (b k)) i j t =
      ∑ k, (w k : ℂ) * greenTOState H (proj (b k)) i j t := by
  simp only [greenTOState]
  split_ifs
  · exact greenGtrState_eq_sum_ens H b w i j t
  · exact greenLessState_eq_sum_ens H b w i j t

end Ensemble

end QM.Green
