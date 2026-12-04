/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import ForMathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import QM.Finite.ThermalSpectrum

/-!
# Finite-dimensional Matsubara Green's functions

## Main results

* `matsubaraGreen_sub_beta`, `tendsto_matsubaraGreen_nhdsLT_zero`, `matsubaraGreen_zero`, and
  `tendsto_matsubaraGreen_jump` give the thermal boundary condition, left-hand limit, and
  equal-time jump `G(0) - G(0⁻) = -(⟨AB⟩ - ζ⟨BA⟩)`.
* `matsubaraTransform_eq_sum` gives the Lehmann formula at nonzero Matsubara frequencies.
  Its leading moment is `tendsto_mul_matsubaraTransform`.
* `thermal_f_sum_rule` gives the positive-frequency first moment for a Hermitian observable.
* `tendsto_sum_inv_fermionFreq` and `tendsto_sum_matsubaraTransform` evaluate the
  symmetric fermionic sums of a pole and of the full transform.
-/

namespace QM.Finite

open Matrix Complex Filter Topology ThermalSpectrum

variable {d : Type*} [Fintype d] [DecidableEq d] {K : Matrix d d ℂ}

/-- Imaginary-time Heisenberg picture `A(τ) = e^{τK} A e^{-τK}`: `heisC` at `t = -iτ`. -/
noncomputable def heisIm (K : Matrix d d ℂ) (τ : ℝ) (A : Matrix d d ℂ) : Matrix d d ℂ :=
  heisC K (-(I * τ)) A

/-- Matsubara (imaginary-time-ordered) Green's function with statistics factor `ζ`:
`G(τ) = -⟨A(τ) B⟩` for `τ ≥ 0` and `G(τ) = -ζ ⟨B A(τ)⟩` for `τ < 0`, `⟨X⟩ = Tr(ρ_β X)`. -/
noncomputable def matsubaraGreen (K : Matrix d d ℂ) (β : ℝ) (ζ : ℂ) (A B : Matrix d d ℂ) (τ : ℝ) :
    ℂ :=
  if 0 ≤ τ then -trace (gibbs K β * heisIm K τ A * B)
  else -(ζ * trace (gibbs K β * B * heisIm K τ A))

/-- Matsubara transform `G(iω) = ∫_0^β e^{iωτ} G(τ) dτ`. -/
noncomputable def matsubaraTransform (K : Matrix d d ℂ) (β : ℝ) (ζ : ℂ) (A B : Matrix d d ℂ)
    (ω : ℝ) : ℂ :=
  ∫ τ in (0 : ℝ)..β, Complex.exp (I * ω * τ) * matsubaraGreen K β ζ A B τ

/-- Fermionic Matsubara frequencies `ω_n = (2n + 1)π/β`. -/
noncomputable def fermionFreq (β : ℝ) (n : ℤ) : ℝ := (2 * n + 1) * Real.pi / β

/-- Bosonic Matsubara frequencies `ν_n = 2nπ/β`. -/
noncomputable def bosonFreq (β : ℝ) (n : ℤ) : ℝ := 2 * n * Real.pi / β

/-! ### Imaginary-time evolution and boundary values -/

/-- Imaginary-time evolution is conjugation by the matrix exponential of τK. -/
theorem heisIm_eq_exp (K : Matrix d d ℂ) (τ : ℝ) (A : Matrix d d ℂ) :
    heisIm K τ A = NormedSpace.exp ((τ : ℂ) • K) * A * NormedSpace.exp ((-(τ : ℂ)) • K) := by
  simp [heisIm, heisC, ← mul_assoc]

/-- At zero imaginary time the observable equals its initial value. -/
theorem heisIm_zero (K A : Matrix d d ℂ) : heisIm K 0 A = A := by
  simp [heisIm_eq_exp]

/-- Successive imaginary-time evolutions add their time parameters. -/
theorem heisIm_add (K : Matrix d d ℂ) (τ σ : ℝ) (A : Matrix d d ℂ) :
    heisIm K (τ + σ) A = heisIm K τ (heisIm K σ A) := by
  simp only [heisIm_eq_exp, ofReal_add, neg_add_rev, ← exp_smul_mul_exp_smul, Matrix.mul_assoc]

/-- The KMS shift exchanges the two time orderings inside the thermal interval. -/
theorem matsubaraGreen_sub_beta (hK : K.IsHermitian) (β : ℝ) (ζ : ℂ) (A B : Matrix d d ℂ)
    {τ : ℝ} (h0 : 0 < τ) (hβ : τ < β) :
    matsubaraGreen K β ζ A B (τ - β) = ζ * matsubaraGreen K β ζ A B τ := by
  simp only [matsubaraGreen, ite_eq_right (not_le.mpr (sub_neg.mpr hβ)), ite_eq_left h0.le, heisIm,
    kms hK β A B (-(I * τ)), ofReal_sub, mul_sub, neg_sub, mul_neg]
  rw [sub_eq_neg_add]

/-- The negative-time branch approaches the reverse-ordered Gibbs expectation at zero. -/
theorem tendsto_matsubaraGreen_nhdsLT_zero (hK : K.IsHermitian) (β : ℝ) (ζ : ℂ)
    (A B : Matrix d d ℂ) :
    Tendsto (matsubaraGreen K β ζ A B) (𝓝[<] 0) (𝓝 (-(ζ * trace (gibbs K β * (B * A))))) := by
  have hc : Continuous (fun t : ℝ => -(ζ * trace (gibbs K β * B * heisIm K t A))) := by
    simp only [heisIm_eq_exp, hK.exp_smul_eq_sum hK.eigenvectorBasis
      (E := hK.eigenvalues) (mulVec_eigenvectorBasis' hK), ← Complex.exp_eq_exp_ℂ,
      Matrix.mul_sum, Matrix.sum_mul, Matrix.smul_mul, Matrix.mul_smul, trace_sum, trace_smul,
      smul_eq_mul]
    fun_prop
  apply Tendsto.congr' (f₁ := fun t => -(ζ * trace (gibbs K β * B * heisIm K t A)))
  · filter_upwards [self_mem_nhdsWithin] with t ht
    simp [matsubaraGreen, ite_eq_right (not_le.mpr (show t < 0 from ht))]
  · simpa [heisIm_zero, Matrix.mul_assoc] using hc.continuousAt.continuousWithinAt
      (s := Set.Iio 0) (x := 0) |>.tendsto

/-- Equal-time value `G(0) = -⟨A B⟩` (the `τ ≥ 0` branch). -/
lemma matsubaraGreen_zero (K : Matrix d d ℂ) (β : ℝ) (ζ : ℂ) (A B : Matrix d d ℂ) :
    matsubaraGreen K β ζ A B 0 = -trace (gibbs K β * (A * B)) := by
  simp [matsubaraGreen, heisIm_zero, Matrix.mul_assoc]

/-- The jump at `τ = 0`: `G(0) - G(0⁻) = -(⟨A B⟩ - ζ ⟨B A⟩)`. -/
theorem tendsto_matsubaraGreen_jump (hK : K.IsHermitian) (β : ℝ) (ζ : ℂ) (A B : Matrix d d ℂ) :
    Tendsto (fun τ => matsubaraGreen K β ζ A B 0 - matsubaraGreen K β ζ A B τ) (𝓝[<] 0)
      (𝓝 (-(trace (gibbs K β * (A * B)) - ζ * trace (gibbs K β * (B * A))))) := by
  have h := (tendsto_const_nhds (x := -trace (gibbs K β * (A * B)))).sub
    (tendsto_matsubaraGreen_nhdsLT_zero hK β ζ A B)
  have hlim : -trace (gibbs K β * (A * B)) - -(ζ * trace (gibbs K β * (B * A))) =
      -(trace (gibbs K β * (A * B)) - ζ * trace (gibbs K β * (B * A))) := by ring
  simpa only [matsubaraGreen_zero, hlim] using h

/-- A fermionic frequency acquires phase −1 over one thermal interval. -/
theorem cexp_fermionFreq {β : ℝ} (hβ : β ≠ 0) (n : ℤ) :
    Complex.exp (I * fermionFreq β n * β) = -1 := by
  have h : (β : ℂ) ≠ 0 := ofReal_ne_zero.mpr hβ
  rw [show I * fermionFreq β n * β = (n : ℂ) * (2 * Real.pi * I) + Real.pi * I by
    unfold fermionFreq
    push_cast
    field_simp, exp_add, exp_int_mul_two_pi_mul_I, exp_pi_mul_I,
    one_mul]

/-- A bosonic frequency acquires phase +1 over one thermal interval. -/
theorem cexp_bosonFreq {β : ℝ} (hβ : β ≠ 0) (n : ℤ) :
    Complex.exp (I * bosonFreq β n * β) = 1 := by
  rw [show I * bosonFreq β n * β = (n : ℂ) * (2 * Real.pi * I) by
    unfold bosonFreq
    push_cast
    field_simp [ofReal_ne_zero.mpr hβ], exp_int_mul_two_pi_mul_I]

/-- Every fermionic Matsubara frequency is nonzero when `β ≠ 0`. -/
lemma fermionFreq_ne_zero {β : ℝ} (hβ : β ≠ 0) (n : ℤ) : fermionFreq β n ≠ 0 := by
  apply div_ne_zero _ hβ
  apply mul_ne_zero _ Real.pi_ne_zero
  exact_mod_cast (show 2 * n + 1 ≠ 0 by omega)

/-- Fermionic frequency pairing symmetry: `ω_{-n-1} = -ω_n`. -/
lemma fermionFreq_neg_sub_one (β : ℝ) (n : ℤ) : fermionFreq β (-n - 1) = -fermionFreq β n := by
  simp only [fermionFreq]
  push_cast
  ring

/-- Bosonic frequency negation symmetry: `ν_{-n} = -ν_n`. -/
lemma bosonFreq_neg (β : ℝ) (n : ℤ) : bosonFreq β (-n) = -bosonFreq β n := by
  simp only [bosonFreq]
  push_cast
  ring

section Spectral

variable {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ d))
  {E : ι → ℝ} (hb : ∀ k, K *ᵥ WithLp.ofLp (b k) = (E k : ℂ) • WithLp.ofLp (b k))

include hb in
private lemma trace_heisIm (hK : K.IsHermitian) (β τ : ℝ) (A B : Matrix d d ℂ) :
    trace (gibbs K β * heisIm K τ A * B) =
      ∑ k, ∑ l, prob β E k * Complex.exp (((E k : ℂ) - E l) * τ) *
        (elem b A k l * elem b B l k) := by
  simpa [heisIm, ← mul_assoc] using trace_heisC b hb hK β (-(I * τ)) A B

private lemma pole_ne {ω : ℝ} (hω : ω ≠ 0) (e : ℝ) : I * ω - (e : ℂ) ≠ 0 := by
  intro h
  exact hω (by simpa using congrArg Complex.im h)

include hb in
private lemma trace_combination (hK : K.IsHermitian) (β : ℝ) (A B : Matrix d d ℂ) (u v : ℂ) :
    u * trace (gibbs K β * (A * B)) + v * trace (gibbs K β * (B * A)) =
      ∑ k, ∑ l, (u * prob β E k + v * prob β E l) * (elem b A k l * elem b B l k) := by
  have ht (X Y : Matrix d d ℂ) : trace (gibbs K β * (X * Y)) =
      ∑ k, ∑ l, prob β E k * (elem b X k l * elem b Y l k) := by
    simpa [heisIm_zero, Matrix.mul_assoc] using trace_heisIm b hb hK β 0 X Y
  rw [ht A B, ht B A, Finset.sum_comm (f := fun k l =>
    prob β E k * (elem b B k l * elem b A l k))]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

end Spectral

/-- For a Hermitian observable, the positive-frequency first moment of the commutator
spectrum equals half the Gibbs expectation of the double commutator. The sum uses
strict energy order in an arbitrary eigenbasis, including in degenerate eigenspaces. -/
theorem thermal_f_sum_rule (hK : K.IsHermitian) {A : Matrix d d ℂ} (hA : A.IsHermitian)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ d)) {E : ι → ℝ}
    (hb : ∀ i, K *ᵥ (b i).ofLp = (E i : ℂ) • (b i).ofLp) (β : ℝ) :
    let p (i : ι) := Real.exp (-β * E i) / ∑ j, Real.exp (-β * E j)
    ((∑ i, ∑ j, if E i < E j then
      (p i - p j) * (E j - E i) * ‖star (b i).ofLp ⬝ᵥ (A *ᵥ (b j).ofLp)‖ ^ 2
      else 0 : ℝ) : ℂ) = expect (gibbs K β) ⁅A, ⁅K, A⁆⁆ / 2 := by
  let B := K * A - A * K
  have hleft (i : ι) (x : d → ℂ) :
      star (b i).ofLp ⬝ᵥ (K *ᵥ x) = (E i : ℂ) * (star (b i).ofLp ⬝ᵥ x) := by
    rw [dotProduct_mulVec, ← hK.eq, ← star_mulVec, hb i, star_smul, smul_dotProduct]
    simp
  have hB (j i : ι) : elem b B j i = ((E j : ℂ) - E i) * elem b A j i := by
    simp only [elem, B, sub_mulVec, ← mulVec_mulVec, dotProduct_sub, hleft, hb,
      mulVec_smul, dotProduct_smul, smul_eq_mul, sub_mul]
  let term (i j : ι) := (prob β E i - prob β E j) * ((E j : ℂ) - E i) *
    ((‖elem b A i j‖ ^ 2 : ℝ) : ℂ)
  have herm (i j : ι) : star (elem b A i j) = elem b A j i :=
    hA.star_dotProduct_mulVec_comm _ _
  have full : expect (gibbs K β) ⁅A, ⁅K, A⁆⁆ = ∑ i, ∑ j, term i j := by
    have H := trace_combination b hb hK β A B 1 (-1)
    simp only [one_mul, neg_one_mul, ← sub_eq_add_neg] at H
    change trace (gibbs K β * (A * B - B * A)) = _
    rw [Matrix.mul_sub, trace_sub, H]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hnorm : elem b A i j * elem b A j i = ((‖elem b A i j‖ ^ 2 : ℝ) : ℂ) := by
      rw [← herm i j]
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hB, mul_left_comm (elem b A i j), hnorm]
    dsimp only [term]
    ring
  have symm (i j : ι) : term j i = term i j := by
    simp only [term, ← herm i j, norm_star]
    ring
  let up (i j : ι) := if E i < E j then term i j else 0
  have splitTerm (i j : ι) : term i j = up i j + up j i := by
    rcases lt_trichotomy (E i) (E j) with h | h | h
    · simp [up, h, h.asymm]
    · simp [up, term, h]
    · simp [up, h, h.asymm, symm i j]
  have twice : expect (gibbs K β) ⁅A, ⁅K, A⁆⁆ = (∑ i, ∑ j, up i j) * 2 := by
    rw [full]
    simp_rw [splitTerm, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i j => up j i), mul_two]
  rw [twice, mul_div_cancel_right₀ _ (by norm_num)]
  push_cast
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : E i < E j <;> simp [up, term, prob, elem, hij]

/-- The nonzero-frequency Lehmann formula in any energy eigenbasis, for either statistics. -/
theorem matsubaraTransform_eq_sum (hK : K.IsHermitian) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ d)) {E : ι → ℝ}
    (hb : ∀ k, K *ᵥ WithLp.ofLp (b k) = (E k : ℂ) • WithLp.ofLp (b k))
    {β : ℝ} (hβ : 0 < β) {ζ : ℂ} {ω : ℝ} (hω : Complex.exp (I * ω * β) = ζ) (hω0 : ω ≠ 0)
    (A B : Matrix d d ℂ) :
    matsubaraTransform K β ζ A B ω =
      ∑ k, ∑ l, (((Real.exp (-β * E k) / ∑ m, Real.exp (-β * E m) : ℝ) : ℂ) -
          ζ * ((Real.exp (-β * E l) / ∑ m, Real.exp (-β * E m) : ℝ) : ℂ)) *
        ((star (WithLp.ofLp (b k)) ⬝ᵥ (A *ᵥ WithLp.ofLp (b l))) *
          (star (WithLp.ofLp (b l)) ⬝ᵥ (B *ᵥ WithLp.ofLp (b k)))) /
        (I * ω - ((E l : ℂ) - E k)) := by
  let c (k l : ι) := I * ω - ((E l : ℂ) - E k)
  let a (k l : ι) := -(prob β E k * (elem b A k l * elem b B l k))
  let f (k l : ι) (t : ℝ) := a k l * Complex.exp (c k l * t)
  have hf (k l : ι) : Continuous (f k l) := by unfold f; fun_prop
  unfold matsubaraTransform
  calc
    _ = ∫ t in (0 : ℝ)..β, ∑ k, ∑ l, f k l t := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le hβ.le] at ht
      simp only [matsubaraGreen, ite_eq_left ht.1, trace_heisIm b hb hK, mul_neg,
        Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      dsimp [f, a, c]
      rw [show (I * ω - ((E l : ℂ) - E k)) * t =
        I * ω * t + ((E k : ℂ) - E l) * t by ring, exp_add]
      ring
    _ = ∑ k, ∑ l, ∫ t in (0 : ℝ)..β, f k l t := by
      rw [intervalIntegral.integral_finsetSum (fun k _ =>
        (continuous_finsetSum _ fun l _ => hf k l).intervalIntegrable ..)]
      exact Finset.sum_congr rfl fun k _ => intervalIntegral.integral_finsetSum
        fun l _ => (hf k l).intervalIntegrable ..
    _ = _ := by
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      have hc : c k l ≠ 0 := by simpa [c] using pole_ne hω0 (E l - E k)
      simp only [f, intervalIntegral.integral_const_mul, integral_exp_mul_complex hc,
        ofReal_zero, mul_zero, Complex.exp_zero]
      rw [show c k l * β = I * ω * β + ((E k : ℂ) - E l) * β by dsimp [c]; ring,
        exp_add, hω]
      have hbal := prob_balance (E := E) β k l
      change -(prob β E k * _) * ((ζ * _ - 1) / c k l) =
        (prob β E k - ζ * prob β E l) * _ / c k l
      rw [← hbal]
      ring

/-- The equal-time jump fixes the leading moment on either side of the frequency axis. -/
theorem tendsto_mul_matsubaraTransform (hK : K.IsHermitian) {β : ℝ} (hβ : 0 < β) {ζ : ℂ}
    {ω : ℕ → ℝ} (hω : ∀ n, Complex.exp (I * ω n * β) = ζ) (hω0 : ∀ n, ω n ≠ 0)
    (hωt : Tendsto (fun n => |ω n|) atTop atTop) (A B : Matrix d d ℂ) :
    Tendsto (fun n => I * ω n * matsubaraTransform K β ζ A B (ω n)) atTop
      (𝓝 (trace (gibbs K β * (A * B)) - ζ * trace (gibbs K β * (B * A)))) := by
  let b := hK.eigenvectorBasis
  let E := hK.eigenvalues
  have hb := mulVec_eigenvectorBasis' hK
  have hlim (e : ℝ) : Tendsto (fun n => I * ω n * (I * ω n - (e : ℂ))⁻¹) atTop (𝓝 1) := by
    have hi : Tendsto (fun n => (I * ω n - (e : ℂ))⁻¹) atTop (𝓝 0) := by
      apply tendsto_inv₀_cobounded.comp
      apply tendsto_norm_atTop_iff_cobounded.mp
      apply tendsto_atTop_mono _ hωt
      intro n
      simpa using (Complex.abs_im_le_norm (I * ω n - (e : ℂ)))
    have h := (hi.const_mul (e : ℂ)).const_add 1
    simp only [mul_zero, add_zero] at h
    apply h.congr fun n => ?_
    field_simp [pole_ne (hω0 n) e]
    ring
  have ht := trace_combination b hb hK β A B 1 (-ζ)
  simp only [one_mul, neg_mul, ← sub_eq_add_neg] at ht
  rw [ht]
  simp_rw [matsubaraTransform_eq_sum hK b hb hβ (hω _) (hω0 _), Finset.mul_sum]
  refine tendsto_finsetSum _ fun k _ => tendsto_finsetSum _ fun l _ => ?_
  have h := (hlim (E l - E k)).mul_const
    ((prob β E k - ζ * prob β E l) * (elem b A k l * elem b B l k))
  simpa only [one_mul, ofReal_sub, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc,
    E, prob, elem] using h

/-! ### Symmetric fermionic sums -/

/-- The symmetric fermionic sum of a single pole, including its half-jump correction. -/
theorem tendsto_sum_inv_fermionFreq {β : ℝ} (hβ : 0 < β) (ε : ℝ) :
    Tendsto (fun N : ℕ => (β : ℂ)⁻¹ * ∑ n ∈ Finset.Ico (-(N : ℤ)) N, (I * fermionFreq β n - ε)⁻¹)
      atTop (𝓝 (((Real.exp (β * ε) + 1)⁻¹ - 1 / 2 : ℝ) : ℂ)) := by
  let x : ℂ := -1/2 - ((β * ε / (2 * Real.pi) : ℝ) : ℂ) * I
  have hx : x ∈ integerComplement := by
    rintro ⟨n, hn⟩
    have hr := congrArg Complex.re hn
    simp only [x, sub_re, neg_div, neg_re, div_ofNat_re, one_re, mul_I_re, ofReal_im,
      neg_zero, sub_zero, intCast_re] at hr
    have he : (2 : ℝ) * n = -1 := by linarith
    have : (2 : ℤ) * n = -1 := by exact_mod_cast he
    omega
  have hp : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hβ' := ofReal_ne_zero.mpr hβ.ne'
  let c : ℂ := -(2 * Real.pi * I)
  have he (n : ℤ) : I * fermionFreq β n - ε = c / β * (x - n) := by
    dsimp [fermionFreq, c, x]
    push_cast
    field_simp
    ring_nf
    simp [I_sq, sub_eq_add_neg]
  have h := (tendsto_sum_Ico_inv_sub_int hx).const_mul c⁻¹
  have hs (N : ℕ) : (β : ℂ)⁻¹ * ∑ n ∈ Finset.Ico (-(N : ℤ)) N, (I * fermionFreq β n - ε)⁻¹ =
      c⁻¹ * ∑ n ∈ Finset.Ico (-(N : ℤ)) N, (x - n)⁻¹ := by
    simp only [he, _root_.mul_inv_rev, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [inv_div]
    field_simp
  have hxexp : Complex.exp (2 * Real.pi * I * x) = -((Real.exp (β * ε) : ℝ) : ℂ) := by
    rw [show 2 * Real.pi * I * x = -(Real.pi * I) + ↑(β * ε) by
      dsimp [x]; push_cast; field_simp; ring_nf; simp [I_sq],
      exp_add, Complex.exp_neg, exp_pi_mul_I, ← ofReal_exp]
    simp
  simp_rw [hs]
  convert h using 2
  rw [cot_pi_eq_exp_ratio, hxexp]
  let y : ℂ := ↑(Real.exp (β * ε))
  have hy : y + 1 ≠ 0 := by
    dsimp only [y]
    exact_mod_cast (show Real.exp (β * ε) + 1 ≠ 0 by positivity)
  simp only [ofReal_sub, ofReal_inv, ofReal_add, ofReal_div, ofReal_one, ofReal_ofNat,
    sub_neg_eq_add]
  change (y + 1)⁻¹ - 1 / 2 = c⁻¹ * (Real.pi * ((-y + 1) / (I * (1 + y))))
  dsimp only [c]
  rw [add_comm 1 y]
  field_simp [hy, hp, I_ne_zero]
  ring_nf
  simp [I_sq, add_comm]

/-- The symmetric fermionic sum gives the midpoint of the equal-time jump. -/
theorem tendsto_sum_matsubaraTransform (hK : K.IsHermitian) {β : ℝ} (hβ : 0 < β)
    (A B : Matrix d d ℂ) :
    Tendsto (fun N : ℕ => (β : ℂ)⁻¹ *
        ∑ n ∈ Finset.Ico (-(N : ℤ)) N, matsubaraTransform K β (-1) A B (fermionFreq β n))
      atTop (𝓝 ((trace (gibbs K β * (B * A)) - trace (gibbs K β * (A * B))) / 2)) := by
  let E := hK.eigenvalues
  let b := hK.eigenvectorBasis
  let a (k l : d) := (prob β E k + prob β E l) * (elem b A k l * elem b B l k)
  let Δ (k l : d) := E l - E k
  let S (N : ℕ) (e : ℝ) := (β : ℂ)⁻¹ *
    ∑ n ∈ Finset.Ico (-(N : ℤ)) N, (I * fermionFreq β n - e)⁻¹
  have hb := mulVec_eigenvectorBasis' hK
  have hM (n : ℤ) : matsubaraTransform K β (-1) A B (fermionFreq β n) =
      ∑ k, ∑ l, a k l * (I * fermionFreq β n - (Δ k l : ℂ))⁻¹ := by
    rw [matsubaraTransform_eq_sum hK b hb hβ (cexp_fermionFreq hβ.ne' n)
      (fermionFreq_ne_zero hβ.ne' n)]
    simp only [a, prob, elem, Δ, E, ofReal_sub, neg_one_mul, sub_neg_eq_add, div_eq_mul_inv]
  have hs (N : ℕ) : (β : ℂ)⁻¹ * ∑ n ∈ Finset.Ico (-(N : ℤ)) N,
      matsubaraTransform K β (-1) A B (fermionFreq β n) = ∑ k, ∑ l, a k l * S N (Δ k l) := by
    simp_rw [hM]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := Finset.Ico (-(N : ℤ)) N)]
    simp only [S, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
      Finset.sum_congr rfl fun n _ => by ring
  have ht := trace_combination b hb hK β A B (-(1/2)) (1/2)
  rw [show (trace (gibbs K β * (B * A)) - trace (gibbs K β * (A * B))) / 2 =
    -(1/2) * trace (gibbs K β * (A * B)) + (1/2) * trace (gibbs K β * (B * A)) by ring, ht]
  simp_rw [hs]
  refine tendsto_finsetSum _ fun k _ => tendsto_finsetSum _ fun l _ => ?_
  have h := (tendsto_sum_inv_fermionFreq hβ (Δ k l)).const_mul (a k l)
  convert h using 2
  have hbal := prob_balance (E := E) β l k
  have he : (((Real.exp (β * Δ k l) + 1 : ℝ)) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  have heq : ((Real.exp (β * Δ k l) : ℝ) : ℂ) = Complex.exp (((E l : ℂ) - E k) * β) := by
    rw [ofReal_exp]; congr 1; dsimp [Δ]; push_cast; ring
  dsimp only [a]
  simp only [ofReal_sub, ofReal_inv, ofReal_add, ofReal_div, ofReal_one, ofReal_ofNat] at he ⊢
  rw [heq] at he ⊢
  rw [← hbal]
  field_simp
  ring

end QM.Finite
