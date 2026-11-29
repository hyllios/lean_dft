/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.Green.HighFrequency
import QM.Green.TwoModeComplete

/-!
# Fixed interaction: the Green's function and the one-body density matrix determine `h`

For `H = h + V` with the interaction `V` fixed, the first moment of the Green's function of any
eigenstate (or ensemble of eigenstates of one `H`) is the Fock matrix `F(γ) = h + Σ_HF[γ]` (S3).
Hence `h = M₁[G] - Σ_HF[γ]`: the pair `(G, γ)` determines `h`, with no ground-state or genericity
assumption. The occupations `γ` are the equal-time value of the lesser Green's function `G^<`.
They are needed: on two modes an excited state of one `h` and the ground state of another `h'` can
have the same retarded `G`. In a chemical-potential gap (`E_{N+1}^0 + E_{N-1}^0 > 2 E_N^0`),
however, `γᵀ` is the total weight of the poles below the gap, so the retarded `G` alone
determines `h`.

## Main definitions

* `greenLess H Ψ i j t = i ⟨Ψ, c_j† c_i(t) Ψ⟩`: the lesser Green's function (**B.0**).
* `HasFirstMoment G M₁`: `iη (iη G(iη) - 1) → M₁` as `η → ∞`.

## Main results

* `greenLess_zero`: `G^<_ij(0) = i γ_ji`.
* `hasFirstMoment_lehmann`: a Lehmann sum with weights adding up to `1` has first moment
  `Σ_k ω_k W_k`; `hasFirstMoment_greenFree`: `(z - h)⁻¹` has first moment `h`.
* `fockMat_eq_add`, `sum_smul_fockMat`: `F(γ) = h + Σ_HF[γ]` is affine in `γ`.
* `hasFirstMoment_greenMat`, `hasFirstMoment_greenEns`: the first moment is `F(γ)`.
* `eq_of_hasFirstMoment` (**B.1**): `h = M₁[G] - Σ_HF[γ]`.
* `eq_of_greenEns_eq` (**B.2**): fixed `V`, same `G` and same `γ` imply the same `h`.
* `hubH_green_not_injective` (**B.3**): two modes, `U ≠ 0`: the same `G` from `h ≠ h'`.
* `isNumConserving_ham`: `h + V` conserves the particle number.
* `sum_lt_eq_of_lehmann`: the total weight below any `x` is determined by `G`.
* `eq_of_sum_lt_of_trace`: the gap argument (positive semidefinite, trace zero).
* `IsChemGap`, `isChemGap_of_convex`: `μ` in the chemical-potential gap.
* `rdm1Ens_eq_of_gap`, `eq_of_greenEns_eq_of_gap` (**C.1**): in a gap, the retarded `G` alone
  determines `γ` and hence `h`.
* `greenMat_vacuum_free`, `greenMat_ham_vacuum`, `isNRepGreen_zero_iff`, `isVRepGreen_zero_iff`
  (**A.4**): with no particles, N- and V-representable Green's functions are exactly the free ones.
-/

namespace QM.Green

open Matrix Complex QM.ManyBody Filter Topology
open scoped ComplexOrder

universe u

variable {M : ℕ}

/-! ### B.0: the lesser Green's function -/

/-- The lesser Green's function `G^<_ij(t) = i ⟨Ψ, c_j† c_i(t) Ψ⟩`. -/
noncomputable def greenLess (H : FockOp M) (Ψ : Fock M) (i j : Fin M) (t : ℝ) : ℂ :=
  I * inner ℂ Ψ ((creOp j * heis H t (annOp i)) Ψ)

lemma evol_zero (H : FockOp M) : evol H 0 = 1 := by
  have h0 : (-((0 : ℝ) : ℂ) * I) • toFockCLM H = 0 := by
    rw [Complex.ofReal_zero, neg_zero, zero_mul]; exact zero_smul ℂ (toFockCLM H)
  rw [evol, h0, NormedSpace.exp_zero]

/-- `G^<_ij(0) = i γ_ji`: the lesser Green's function at equal times is the one-body density
matrix. -/
theorem greenLess_zero (H : FockOp M) (Ψ : Fock M) (i j : Fin M) :
    greenLess H Ψ i j 0 = I * rdm1 Ψ j i := by
  simp [greenLess, heis, evol_zero, rdm1]

/-! ### The first moment -/

/-- `G` has first moment `M₁`: `iη (iη G(iη) - 1) → M₁` as `η → ∞`. -/
def HasFirstMoment (G : ℂ → Matrix (Fin M) (Fin M) ℂ) (M₁ : Matrix (Fin M) (Fin M) ℂ) : Prop :=
  Tendsto (fun η : ℝ => (I * η : ℂ) • ((I * η : ℂ) • G (I * η) - 1)) atTop (𝓝 M₁)

theorem HasFirstMoment.unique {G : ℂ → Matrix (Fin M) (Fin M) ℂ} {A B : Matrix (Fin M) (Fin M) ℂ}
    (hA : HasFirstMoment G A) (hB : HasFirstMoment G B) : A = B :=
  tendsto_nhds_unique hA hB

/-- The first moment only sees `G` on the upper half plane. -/
theorem HasFirstMoment.congr {G G' : ℂ → Matrix (Fin M) (Fin M) ℂ} {A : Matrix (Fin M) (Fin M) ℂ}
    (hA : HasFirstMoment G A) (hG : ∀ z : ℂ, 0 < z.im → G z = G' z) : HasFirstMoment G' A := by
  refine Tendsto.congr' ?_ hA
  filter_upwards [eventually_gt_atTop 0] with η hη
  rw [hG _ (by simpa using hη)]

/-- A Lehmann sum `Σ_k W_k / (z - ω_k)` with `Σ_k W_k = 1` has first moment `Σ_k ω_k W_k`. -/
theorem hasFirstMoment_lehmann {ι : Type*} [Fintype ι] {W : ι → Matrix (Fin M) (Fin M) ℂ}
    {ω : ι → ℝ} (hsum : ∑ k, W k = 1) :
    HasFirstMoment (fun z => ∑ k, (z - ω k)⁻¹ • W k) (∑ k, (ω k : ℂ) • W k) := by
  have hB : Tendsto (fun η : ℝ =>
      ∑ k, ((I * η : ℂ) * ((I * η : ℂ) * ((I * η : ℂ) - ω k)⁻¹ - 1)) • W k) atTop
      (𝓝 (∑ k, (ω k : ℂ) • W k)) :=
    tendsto_finsetSum _ fun k _ => (tendsto_I_mul_mul_div (ω k)).smul_const (W k)
  refine hB.congr fun η => ?_
  simp only [← hsum, Finset.smul_sum, ← Finset.sum_sub_distrib, smul_smul]
  exact Finset.sum_congr rfl fun k _ => by module

/-- The free Green's function `(z - h)⁻¹` has first moment `h`. -/
theorem hasFirstMoment_greenFree (h : Matrix (Fin M) (Fin M) ℂ) :
    HasFirstMoment (greenFree h) h := by
  set A : ℝ → Matrix (Fin M) (Fin M) ℂ := fun η => 1 - (I * η : ℂ)⁻¹ • h
  have h0 : Tendsto (fun η : ℝ => (I * η : ℂ)⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_I_mul_sub 0
  have hA : Tendsto A atTop (𝓝 1) := by
    have := (h0.smul_const h).const_sub (1 : Matrix (Fin M) (Fin M) ℂ)
    simpa [A] using this
  have hprod := (tendsto_inv_of_tendsto_one hA).mul_const h
  rw [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_det_ne_zero hA, eventually_gt_atTop 0] with η hd hη
  have hz : (I * η : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (by exact_mod_cast hη.ne')
  have hAdet : IsUnit (A η).det := isUnit_iff_ne_zero.mpr hd
  have hzA : (I * η : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) - h = (I * η : ℂ) • A η := by
    simp only [A, smul_sub, smul_smul, mul_inv_cancel₀ hz, one_smul]
  have := invertibleOfNonzero hz
  rw [greenFree, hzA, Matrix.inv_smul (A := A η) (I * η : ℂ) hAdet, invOf_eq_inv, smul_smul,
    mul_inv_cancel₀ hz, one_smul]
  have h1 : (A η)⁻¹ - 1 = (A η)⁻¹ * ((I * η : ℂ)⁻¹ • h) := by
    conv_lhs => rw [← nonsing_inv_mul _ hAdet]
    simp only [A, mul_sub, mul_one]
    abel
  rw [h1, mul_smul_comm, smul_smul, mul_inv_cancel₀ hz, one_smul]

/-! ### The Fock matrix is affine in `γ` -/

section Fock

variable (h : Matrix (Fin M) (Fin M) ℂ) (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ)

/-- `F(γ) = h + Σ_HF[γ]` with `Σ_HF[γ] = F_{h = 0}(γ)`. -/
lemma fockMat_eq_add (γ : Matrix (Fin M) (Fin M) ℂ) : fockMat h V γ = h + fockMat 0 V γ := by
  ext a b
  simp [fockMat]

/-- `Σ_k w_k F(γ_k) = F(Σ_k w_k γ_k)` when `Σ_k w_k = 1`. -/
lemma sum_smul_fockMat {ι : Type*} [Fintype ι] {w : ι → ℝ} (hw1 : ∑ k, w k = 1)
    (γ : ι → Matrix (Fin M) (Fin M) ℂ) :
    ∑ k, (w k : ℂ) • fockMat h V (γ k) = fockMat h V (∑ k, (w k : ℂ) • γ k) := by
  ext a b
  simp only [fockMat, Matrix.sum_apply, Matrix.smul_apply, of_apply, smul_eq_mul, mul_add,
    Finset.sum_add_distrib, ← Finset.sum_mul, ← Complex.ofReal_sum, hw1, Complex.ofReal_one,
    one_mul, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

end Fock

/-! ### B.1: the first moment of eigenstates and ensembles -/

section FirstMoment

variable {h : Matrix (Fin M) (Fin M) ℂ} {V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ}

/-- **S3 as a moment**: the Green's function of a normalized eigenstate of `h + V` has first
moment `F(γ)`. -/
theorem hasFirstMoment_greenMat (hH : (ham h V).IsHermitian) {Ψ : Fock M} {E₀ : ℝ}
    (hΨ : toFockCLM (ham h V) Ψ = (E₀ : ℂ) • Ψ) (hn : ‖Ψ‖ = 1) :
    HasFirstMoment (greenMat (ham h V) Ψ) (fockMat h V (rdm1 Ψ)) := by
  rw [← sum_lehmannPole_smul_weight h V hH hΨ hn]
  exact (hasFirstMoment_lehmann (sum_lehmannWeight hH hn)).congr fun z hz =>
    (greenMat_eq_lehmann hH hΨ hz).symm

/-- The Green's function of an ensemble of normalized eigenstates of `h + V` (any energies) has
first moment `F(γ)` with `γ` the ensemble density matrix. -/
theorem hasFirstMoment_greenEns {ι : Type*} [Fintype ι] (hH : (ham h V).IsHermitian)
    {w : ι → ℝ} (hw1 : ∑ k, w k = 1) {Ψ : ι → Fock M} {E : ι → ℝ}
    (hΨ : ∀ k, toFockCLM (ham h V) (Ψ k) = (E k : ℂ) • Ψ k) (hn : ∀ k, ‖Ψ k‖ = 1) :
    HasFirstMoment (greenEns (ham h V) w Ψ) (fockMat h V (rdm1Ens w Ψ)) := by
  have hsum : ∑ k, (w k : ℂ) • fockMat h V (rdm1 (Ψ k)) = fockMat h V (rdm1Ens w Ψ) :=
    sum_smul_fockMat h V hw1 _
  have hmom : ∑ p : ι × (Finset (Fin M) ⊕ Finset (Fin M)),
      ((lehmannPole hH (E p.1) p.2 : ℝ) : ℂ) • ((w p.1 : ℂ) • lehmannWeight hH (Ψ p.1) p.2) =
      fockMat h V (rdm1Ens w Ψ) := by
    rw [← hsum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← sum_lehmannPole_smul_weight h V hH (hΨ k) (hn k), Finset.smul_sum]
    exact Finset.sum_congr rfl fun l _ => smul_comm _ _ _
  rw [← hmom]
  exact (hasFirstMoment_lehmann (sum_ens_weight hH hw1 hn)).congr fun z hz =>
    (greenEns_eq_lehmann hH hΨ hz).symm

/-- **B.1 (inversion formula)**: if `G` is, on the upper half plane, the Green's function of an
ensemble of normalized eigenstates of `h + V` (not necessarily ground states) and `G` has first
moment `M₁`, then `h = M₁ - Σ_HF[γ]`. -/
theorem eq_of_hasFirstMoment {ι : Type*} [Fintype ι] (hH : (ham h V).IsHermitian)
    {w : ι → ℝ} (hw1 : ∑ k, w k = 1) {Ψ : ι → Fock M} {E : ι → ℝ}
    (hΨ : ∀ k, toFockCLM (ham h V) (Ψ k) = (E k : ℂ) • Ψ k) (hn : ∀ k, ‖Ψ k‖ = 1)
    {G : ℂ → Matrix (Fin M) (Fin M) ℂ} (hG : ∀ z : ℂ, 0 < z.im → G z = greenEns (ham h V) w Ψ z)
    {M₁ : Matrix (Fin M) (Fin M) ℂ} (hM : HasFirstMoment G M₁) :
    h = M₁ - fockMat 0 V (rdm1Ens w Ψ) := by
  have h1 := (hasFirstMoment_greenEns hH hw1 hΨ hn).congr fun z hz => (hG z hz).symm
  rw [hM.unique h1, fockMat_eq_add, add_sub_cancel_right]

/-- **B.2 (Hohenberg–Kohn for the pair `(G, γ)`)**: with the interaction `V` fixed, two ensembles
of normalized eigenstates (any energies, any weights) of `h + V` and `h' + V` with the same
Green's function on the upper half plane and the same one-body density matrix have `h = h'`. -/
theorem eq_of_greenEns_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    {h' : Matrix (Fin M) (Fin M) ℂ} (hH : (ham h V).IsHermitian) (hH' : (ham h' V).IsHermitian)
    {w : ι → ℝ} (hw1 : ∑ k, w k = 1) {Ψ : ι → Fock M} {E : ι → ℝ}
    (hΨ : ∀ k, toFockCLM (ham h V) (Ψ k) = (E k : ℂ) • Ψ k) (hn : ∀ k, ‖Ψ k‖ = 1)
    {w' : κ → ℝ} (hw1' : ∑ k, w' k = 1) {Ψ' : κ → Fock M} {E' : κ → ℝ}
    (hΨ' : ∀ k, toFockCLM (ham h' V) (Ψ' k) = (E' k : ℂ) • Ψ' k) (hn' : ∀ k, ‖Ψ' k‖ = 1)
    (hG : ∀ z : ℂ, 0 < z.im → greenEns (ham h V) w Ψ z = greenEns (ham h' V) w' Ψ' z)
    (hγ : rdm1Ens w Ψ = rdm1Ens w' Ψ') : h = h' := by
  have hM := hasFirstMoment_greenEns hH' hw1' hΨ' hn'
  have h1 := eq_of_hasFirstMoment hH hw1 hΨ hn (fun z hz => (hG z hz).symm) hM
  have h2 := eq_of_hasFirstMoment hH' hw1' hΨ' hn' (fun _ _ => rfl) hM
  rw [hγ] at h1
  exact h1.trans h2.symm

/-- **B.2 (pure states)**: the same for two normalized eigenstates. -/
theorem eq_of_greenMat_eq {h' : Matrix (Fin M) (Fin M) ℂ} (hH : (ham h V).IsHermitian)
    (hH' : (ham h' V).IsHermitian) {Ψ Ψ' : Fock M} {E E' : ℝ}
    (hΨ : toFockCLM (ham h V) Ψ = (E : ℂ) • Ψ) (hn : ‖Ψ‖ = 1)
    (hΨ' : toFockCLM (ham h' V) Ψ' = (E' : ℂ) • Ψ') (hn' : ‖Ψ'‖ = 1)
    (hG : ∀ z : ℂ, 0 < z.im → greenMat (ham h V) Ψ z = greenMat (ham h' V) Ψ' z)
    (hγ : rdm1 Ψ = rdm1 Ψ') : h = h' := by
  have h1 := hasFirstMoment_greenMat hH hΨ hn
  have h2 := (hasFirstMoment_greenMat hH' hΨ' hn').congr fun z hz => (hG z hz).symm
  rw [fockMat_eq_add] at h1
  rw [fockMat_eq_add, ← hγ] at h2
  exact add_right_cancel (h1.unique h2)

end FirstMoment

/-! ### B.3: on two modes `G` alone does not determine `h` once excited states are allowed -/

section TwoModeCounterexample

/-- `h = diag(0, A)`. -/
noncomputable def cexH (A : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![0, (A : ℂ)]

/-- `h' = diag(U, A - U)`. -/
noncomputable def cexH' (U A : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  diagonal ![(U : ℂ), ((A - U : ℝ) : ℂ)]

lemma cexH_isHermitian (A : ℝ) : (cexH A).IsHermitian := by
  rw [cexH, isHermitian_diagonal_iff]
  intro i; fin_cases i <;> simp [IsSelfAdjoint]

lemma cexH'_isHermitian (U A : ℝ) : (cexH' U A).IsHermitian := by
  rw [cexH', isHermitian_diagonal_iff]
  intro i; fin_cases i <;> simp [IsSelfAdjoint]

lemma one_sub_vecMulVec_single_one :
    1 - vecMulVec ![(0 : ℂ), 1] (star ![(0 : ℂ), 1]) =
      vecMulVec ![(1 : ℂ), 0] (star ![(1 : ℂ), 0]) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [vecMulVec]

lemma one_sub_vecMulVec_single_zero :
    1 - vecMulVec ![(1 : ℂ), 0] (star ![(1 : ℂ), 0]) =
      vecMulVec ![(0 : ℂ), 1] (star ![(0 : ℂ), 1]) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [vecMulVec]

/-- **B.3**: on two modes with `U ≠ 0`, the state `c₁†|∅⟩` of `h = diag(0, A)` and the state
`c₀†|∅⟩` of `h' = diag(U, A - U)` are eigenstates with the same Green's function
`G = P₀/(z - U) + P₁/(z - A)`, but `h ≠ h'` and their density matrices differ. For `2U < A` the
second is the ground state of `h'` (and for `0 < A` the first is an excited state of `h`). -/
theorem hubH_green_not_injective (U A : ℝ) (hU : U ≠ 0) :
    (toFockCLM (hubH (cexH A) U) (oneState ![0, 1]) = (A : ℂ) • oneState ![0, 1]) ∧
    (toFockCLM (hubH (cexH' U A) U) (oneState ![1, 0]) = (U : ℂ) • oneState ![1, 0]) ∧
    (∀ z : ℂ, 0 < z.im →
      greenMat (hubH (cexH A) U) (oneState ![0, 1]) z =
        greenMat (hubH (cexH' U A) U) (oneState ![1, 0]) z) ∧
    cexH A ≠ cexH' U A ∧ rdm1 (oneState ![(0 : ℂ), 1]) ≠ rdm1 (oneState ![1, 0]) ∧
    (2 * U < A → IsNGround (hubH (cexH' U A) U) 1 (oneState ![1, 0]) U) := by
  have hu₁ : star ![(0 : ℂ), 1] ⬝ᵥ ![0, 1] = 1 := by simp [dotProduct, Fin.sum_univ_two]
  have hu₀ : star ![(1 : ℂ), 0] ⬝ᵥ ![1, 0] = 1 := by simp [dotProduct, Fin.sum_univ_two]
  have he₁ : cexH A *ᵥ ![0, 1] = (A : ℂ) • ![0, 1] := by
    ext i; fin_cases i <;> simp [cexH, mulVec_diagonal]
  have he₀ : cexH' U A *ᵥ ![1, 0] = (U : ℂ) • ![1, 0] := by
    ext i; fin_cases i <;> simp [cexH', mulVec_diagonal]
  have htr : (cexH A).trace.re = A := by simp [cexH, trace, Fin.sum_univ_two]
  have htr' : (cexH' U A).trace.re = A := by simp [cexH', trace, Fin.sum_univ_two]
  refine ⟨hubH_oneState_eigen U he₁, hubH_oneState_eigen U he₀, fun z hz => ?_, fun hh => ?_,
    fun hγ => ?_, fun hA => ?_⟩
  · rw [greenMat_hubH (cexH_isHermitian A) hu₁ he₁ U hz,
      greenMat_hubH (cexH'_isHermitian U A) hu₀ he₀ U hz, htr, htr',
      one_sub_vecMulVec_single_one, one_sub_vecMulVec_single_zero]
    have h1 : ((A - A + U : ℝ) : ℂ) = (U : ℂ) := by push_cast; ring
    have h2 : ((A - U + U : ℝ) : ℂ) = (A : ℂ) := by push_cast; ring
    rw [h1, h2, add_comm]
  · have := congrFun (congrFun hh 0) 0
    simp [cexH, cexH'] at this
    exact hU (by exact_mod_cast this.symm)
  · have := congrFun (congrFun (congrArg transpose hγ) 1) 1
    rw [rdm1_oneState_transpose, rdm1_oneState_transpose] at this
    simp [vecMulVec] at this
  · exact isNGround_hubH (cexH'_isHermitian U A) hu₀ he₀ U (by rw [htr']; linarith)

end TwoModeCounterexample

/-! ### Number conservation of `h + V` -/

/-- `N̂ c_j† = c_j† N̂ + c_j†`. -/
lemma numTot_mul_cre (j : Fin M) : numTot * cre j = cre j * numTot + cre j := by
  have h := congrArg conjTranspose (numTot_mul_ann (M := M) j)
  simp only [conjTranspose_mul, conjTranspose_sub, ann, conjTranspose_conjTranspose,
    numTot_isHermitian.eq] at h
  rw [h]; abel

/-- Shifts of the particle number add up under products. -/
lemma mul_shift {R : Type*} [Ring R] {N x y : R} {a b : ℤ} (hx : N * x = x * N + (a : R) * x)
    (hy : N * y = y * N + (b : R) * y) :
    N * (x * y) = (x * y) * N + ((a + b : ℤ) : R) * (x * y) := by
  have hc : x * ((b : R) * y) = (b : R) * (x * y) := by
    rw [← mul_assoc, ← (Int.cast_commute b x).eq, mul_assoc]
  rw [← mul_assoc, hx, add_mul, mul_assoc, hy, mul_add, hc, Int.cast_add, add_mul, ← mul_assoc,
    ← mul_assoc, ← mul_assoc]
  abel

lemma commute_numTot_of_shift {X : FockOp M} {d : ℤ} (hd : d = 0)
    (h : numTot * X = X * numTot + (d : FockOp M) * X) : Commute X numTot := by
  rw [hd, Int.cast_zero, zero_mul, add_zero] at h
  exact h.symm

/-- `h + V` conserves the particle number. -/
theorem isNumConserving_ham (h : Matrix (Fin M) (Fin M) ℂ)
    (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) : IsNumConserving (ham h V) := by
  have hc : ∀ i, numTot * cre i = cre i * numTot + ((1 : ℤ) : FockOp M) * cre i := by
    intro i; rw [numTot_mul_cre, Int.cast_one, one_mul]
  have ha : ∀ i, numTot * ann i = ann i * numTot + ((-1 : ℤ) : FockOp M) * ann i := by
    intro i; rw [numTot_mul_ann, Int.cast_neg, Int.cast_one, neg_one_mul, sub_eq_add_neg]
  unfold IsNumConserving ham oneBody twoBody
  refine Commute.add_left (Commute.sum_left _ _ _ fun i _ => Commute.sum_left _ _ _ fun j _ =>
    (commute_numTot_of_shift (by norm_num) (mul_shift (hc i) (ha j))).smul_left _)
    ((Commute.sum_left _ _ _ fun i _ => Commute.sum_left _ _ _ fun j _ =>
      Commute.sum_left _ _ _ fun k _ => Commute.sum_left _ _ _ fun l _ =>
        (commute_numTot_of_shift (by norm_num)
          (mul_shift (mul_shift (mul_shift (hc i) (hc j)) (ha l)) (ha k))).smul_left _).smul_left _)

/-! ### Sector eigenvectors are states of definite particle number -/

lemma isNState_of_support {K : ℕ} {Φ : Fock M} (hn : ‖Φ‖ = 1)
    (hs : ∀ s : Finset (Fin M), s.card ≠ K → Φ s = 0) : IsNState K Φ := by
  refine ⟨hn, ?_⟩
  obtain ⟨φ, rfl⟩ : ∃ φ, Φ = WithLp.toLp 2 φ := ⟨Φ.ofLp, rfl⟩
  rw [numTotOp, toEuclideanCLM_toLp]
  ext s
  simp only [PiLp.smul_apply, mulVec, dotProduct, numTot_apply, ite_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, smul_eq_mul]
  by_cases h : s.card = K
  · rw [h]
  · have : φ s = 0 := hs s h
    rw [this, mul_zero, mul_zero]

section Sector

variable {H : FockOp M} (hH : H.IsHermitian) {P : Finset (Fin M) → Prop} [DecidablePred P]

lemma norm_sectorBasis (a : {s // P s}) : ‖sectorBasis hH P a‖ = 1 := by
  have h := inner_sectorBasis hH a a
  rw [ite_eq_left rfl, inner_self_eq_norm_sq_to_K] at h
  have h2 : ‖sectorBasis hH P a‖ ^ 2 = 1 := by
    have h' : ((‖sectorBasis hH P a‖ ^ 2 : ℝ) : ℂ) = 1 := by push_cast; exact h
    exact_mod_cast h'
  nlinarith [norm_nonneg (sectorBasis hH P a), sq_nonneg (‖sectorBasis hH P a‖ - 1)]

lemma sectorBasis_apply_eq_zero (a : {s // P s}) {s : Finset (Fin M)} (hs : ¬P s) :
    sectorBasis hH P a s = 0 := by
  rw [sectorBasis, sectorVec_apply, dite_eq_right hs]

lemma re_inner_sectorBasis (hblk : ∀ s t, ¬(P s ↔ P t) → H s t = 0) (a : {s // P s}) :
    (inner ℂ (sectorBasis hH P a) (toFockCLM H (sectorBasis hH P a))).re = sectorEnergy hH P a := by
  rw [toFockCLM_sectorBasis hH hblk a, inner_smul_right, inner_sectorBasis, ite_eq_left rfl,
    mul_one,
    Complex.ofReal_re]

end Sector

/-! ### Residues below an energy -/

/-- The weights of the poles below `x`, written through the residues at the points of any finite
set containing all poles. -/
lemma sum_lt_eq_sum_residue {ι : Type*} [Fintype ι] (ω : ι → ℝ) (W : ι → Matrix (Fin M) (Fin M) ℂ)
    {T : Finset ℝ} (hT : ∀ k, ω k ∈ T) (x : ℝ) :
    ∑ k, (if ω k < x then (1 : ℂ) else 0) • W k =
      ∑ y ∈ T, (if y < x then (1 : ℂ) else 0) • ∑ k, (if ω k = y then (1 : ℂ) else 0) • W k := by
  simp_rw [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_smul, Finset.sum_eq_single (ω k)]
  · simp
  · intro y _ hy; simp [Ne.symm hy]
  · intro h; exact absurd (hT k) h

/-- Two Lehmann sums that agree on the upper half plane have the same total weight below every
`x`. -/
theorem sum_lt_eq_of_lehmann {ι κ : Type*} [Fintype ι] [Fintype κ]
    {ω : ι → ℝ} {W : ι → Matrix (Fin M) (Fin M) ℂ} {ω' : κ → ℝ} {W' : κ → Matrix (Fin M) (Fin M) ℂ}
    (hG : ∀ z : ℂ, 0 < z.im → ∑ k, (z - ω k)⁻¹ • W k = ∑ l, (z - ω' l)⁻¹ • W' l) (x : ℝ) :
    ∑ k, (if ω k < x then (1 : ℂ) else 0) • W k =
      ∑ l, (if ω' l < x then (1 : ℂ) else 0) • W' l := by
  classical
  set T := Finset.univ.image ω ∪ Finset.univ.image ω'
  rw [sum_lt_eq_sum_residue ω W (T := T) (fun k => by simp [T]) x,
    sum_lt_eq_sum_residue ω' W' (T := T) (fun k => by simp [T]) x]
  exact Finset.sum_congr rfl fun y _ => by rw [residue_eq_of_lehmann hG y]

/-- **The gap argument**: if two Lehmann sums with positive semidefinite weights agree, their
weights below `μ` add up to `A` and below `μ'` to `A'`, and `tr A = tr A'`, then `A = A'`. (For
`μ ≤ μ'`, `A' - A` is the positive semidefinite weight in `[μ, μ')`, of trace `0`.) -/
theorem eq_of_sum_lt_of_trace {ι κ : Type u} [Fintype ι] [Fintype κ]
    {ω : ι → ℝ} {W : ι → Matrix (Fin M) (Fin M) ℂ} {ω' : κ → ℝ} {W' : κ → Matrix (Fin M) (Fin M) ℂ}
    (hW : ∀ k, (W k).PosSemidef) (hW' : ∀ l, (W' l).PosSemidef)
    (hG : ∀ z : ℂ, 0 < z.im → ∑ k, (z - ω k)⁻¹ • W k = ∑ l, (z - ω' l)⁻¹ • W' l)
    {μ μ' : ℝ} {A A' : Matrix (Fin M) (Fin M) ℂ}
    (hA : ∑ k, (if ω k < μ then (1 : ℂ) else 0) • W k = A)
    (hA' : ∑ l, (if ω' l < μ' then (1 : ℂ) else 0) • W' l = A') (htr : A.trace = A'.trace) :
    A = A' := by
  -- reduce to the case `μ ≤ μ'`
  wlog hμ : μ ≤ μ' generalizing ι κ ω W ω' W' μ μ' A A'
  · exact (this hW' hW (fun z hz => (hG z hz).symm) hA' hA htr.symm (le_of_not_ge hμ)).symm
  rw [← sum_lt_eq_of_lehmann hG μ'] at hA'
  set D := ∑ k, (if μ ≤ ω k ∧ ω k < μ' then (1 : ℂ) else 0) • W k
  have hD : A' = A + D := by
    rw [← hA, ← hA', ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← add_smul]
    congr 1
    by_cases h1 : ω k < μ
    · simp [h1, lt_of_lt_of_le h1 hμ, not_le.mpr h1]
    · by_cases h2 : ω k < μ' <;> simp [h1, h2, not_lt.mp h1]
  have hDpsd : D.PosSemidef := by
    refine Matrix.posSemidef_sum _ fun k _ => ?_
    split_ifs
    · rw [one_smul]; exact hW k
    · rw [zero_smul]; exact PosSemidef.zero
  have hD0 : D.trace = 0 := by
    have := congrArg trace hD
    rw [trace_add, ← htr] at this
    linear_combination -this
  rw [hD, (hDpsd.trace_eq_zero_iff).mp hD0, add_zero]

/-! ### C.1: Hohenberg–Kohn for the retarded `G` at a gapped particle number -/

/-- `μ` lies in the chemical-potential gap of the level `E` in the `N`-particle sector: every hole
excitation `E - E_{N-1,m}` is below `μ` and every particle excitation `E_{N+1,n} - E` is at least
`μ` (the hole condition is vacuous for `N = 0`). For a ground state such a `μ` exists iff
`E_{N+1}^0 + E_{N-1}^0 > 2 E_N^0`. -/
def IsChemGap (H : FockOp M) (N : ℕ) (E μ : ℝ) : Prop :=
  (∀ Φ, IsNState (N + 1) Φ → μ ≤ (inner ℂ Φ (toFockCLM H Φ)).re - E) ∧
    ∀ m Φ, m + 1 = N → IsNState m Φ → E - (inner ℂ Φ (toFockCLM H Φ)).re < μ

/-- Strict convexity gives a gap: if all `(N+1)`-particle energies are `≥ E⁺`, all
`(N-1)`-particle energies are `≥ E⁻`, and `E⁺ + E⁻ > 2E`, then `μ = E⁺ - E` is in the gap. -/
lemma isChemGap_of_convex {H : FockOp M} {N : ℕ} {E Ep Em : ℝ}
    (hp : ∀ Φ, IsNState (N + 1) Φ → Ep ≤ (inner ℂ Φ (toFockCLM H Φ)).re)
    (hm : ∀ m Φ, m + 1 = N → IsNState m Φ → Em ≤ (inner ℂ Φ (toFockCLM H Φ)).re)
    (hconv : 2 * E < Ep + Em) : IsChemGap H N E (Ep - E) :=
  ⟨fun Φ hΦ => by linarith [hp Φ hΦ], fun m Φ hmN hΦ => by linarith [hm m Φ hmN hΦ]⟩

section Gap

variable {H : FockOp M} (hH : H.IsHermitian) (N : ℕ) {n : ℕ}

/-- The poles of an ensemble of `N`-particle eigenstates, by sector. -/
noncomputable def ensPole (E : Fin n → ℝ) :
    Fin n × ({s : Finset (Fin M) // s.card = N + 1} ⊕ {s : Finset (Fin M) // s.card + 1 = N}) → ℝ
  | (k, .inl a) => sectorEnergy hH (fun s => s.card = N + 1) a - E k
  | (k, .inr b) => E k - sectorEnergy hH (fun s => s.card + 1 = N) b

/-- The weights of an ensemble of `N`-particle eigenstates, by sector. -/
noncomputable def ensWeight (w : Fin n → ℝ) (Ψ : Fin n → Fock M) :
    Fin n × ({s : Finset (Fin M) // s.card = N + 1} ⊕ {s : Finset (Fin M) // s.card + 1 = N}) →
      Matrix (Fin M) (Fin M) ℂ
  | (k, .inl a) => (w k : ℂ) • vecMulVec (star (partVec hH N (Ψ k) a)) (partVec hH N (Ψ k) a)
  | (k, .inr b) => (w k : ℂ) • vecMulVec (holeVec hH N (Ψ k) b) (star (holeVec hH N (Ψ k) b))

variable {hH N}

lemma ensWeight_posSemidef {w : Fin n → ℝ} (hw : ∀ k, 0 ≤ w k) (Ψ : Fin n → Fock M) (p) :
    (ensWeight hH N w Ψ p).PosSemidef := by
  obtain ⟨k, a | b⟩ := p
  · exact (posSemidef_vecMulVec_star_self _).smul (by exact_mod_cast hw k)
  · exact (posSemidef_vecMulVec_self_star _).smul (by exact_mod_cast hw k)

/-- **N2 for ensembles**: the ensemble Green's function as one Lehmann sum by sector. -/
theorem greenEns_eq_ensSector (hc : IsNumConserving H) {w : Fin n → ℝ} {Ψ : Fin n → Fock M}
    {E : Fin n → ℝ} (hN : ∀ k, IsNState N (Ψ k)) (hΨ : ∀ k, toFockCLM H (Ψ k) = (E k : ℂ) • Ψ k)
    {z : ℂ} (hz : 0 < z.im) :
    greenEns H w Ψ z = ∑ p, (z - ensPole hH N E p)⁻¹ • ensWeight hH N w Ψ p := by
  rw [greenEns, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [greenMat_eq_sector (hH := hH) hc (hN k) (hΨ k) hz, Fintype.sum_sum_type, smul_add,
    Finset.smul_sum, Finset.smul_sum]
  simp only [ensPole, ensWeight]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

/-- In a gap, the weights below `μ` are exactly the hole weights, which add up to `γᵀ`. -/
theorem sum_lt_ensWeight (hc : IsNumConserving H) {w : Fin n → ℝ} {Ψ : Fin n → Fock M}
    {E : Fin n → ℝ} (hN : ∀ k, IsNState N (Ψ k)) {μ : ℝ} (hgap : ∀ k, IsChemGap H N (E k) μ) :
    ∑ p, (if ensPole hH N E p < μ then (1 : ℂ) else 0) • ensWeight hH N w Ψ p =
      (rdm1Ens w Ψ)ᵀ := by
  rw [rdm1Ens, transpose_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_sum_type, transpose_smul, ← sum_hole_weight (hH := hH) (hN k), Finset.smul_sum]
  have hp : ∀ a, ¬ ensPole hH N E (k, .inl a) < μ := by
    intro a
    have hst : IsNState (N + 1) (sectorBasis hH (fun s => s.card = N + 1) a) :=
      isNState_of_support (norm_sectorBasis hH a) fun s hs => sectorBasis_apply_eq_zero hH a hs
    have := (hgap k).1 _ hst
    rw [re_inner_sectorBasis hH (blk_card hc (N + 1)) a] at this
    simp only [ensPole]
    linarith
  have hh : ∀ b, ensPole hH N E (k, .inr b) < μ := by
    intro b
    have hst : IsNState b.1.card (sectorBasis hH (fun s => s.card + 1 = N) b) :=
      isNState_of_support (norm_sectorBasis hH b) fun s hs => sectorBasis_apply_eq_zero hH b
        (fun h => hs (by have := b.2; omega))
    have := (hgap k).2 _ _ b.2 hst
    rw [re_inner_sectorBasis hH (blk_card_succ hc N) b] at this
    simpa only [ensPole] using this
  simp only [hp, hh, ite_false, ite_true, zero_smul, one_smul, Finset.sum_const_zero, zero_add,
    ensWeight]

end Gap

/-- **C.1 (the retarded `G` determines `γ` in a gap)**: fix `V` and `N`. For ensembles of
`N`-particle eigenstates of `h + V` and of `h' + V` whose levels all have `μ` (resp. `μ'`) in their
chemical-potential gap — e.g. ground-state ensembles with `E_{N+1}^0 + E_{N-1}^0 > 2 E_N^0` —
equal retarded Green's functions imply equal one-body density matrices. -/
theorem rdm1Ens_eq_of_gap {V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ} {N : ℕ}
    {h h' : Matrix (Fin M) (Fin M) ℂ} (hH : (ham h V).IsHermitian) (hH' : (ham h' V).IsHermitian)
    {n n' : ℕ} {w : Fin n → ℝ} {Ψ : Fin n → Fock M} {E : Fin n → ℝ} {μ : ℝ}
    (hens : IsNEnsemble N w Ψ) (hΨ : ∀ k, toFockCLM (ham h V) (Ψ k) = (E k : ℂ) • Ψ k)
    (hgap : ∀ k, IsChemGap (ham h V) N (E k) μ)
    {w' : Fin n' → ℝ} {Ψ' : Fin n' → Fock M} {E' : Fin n' → ℝ} {μ' : ℝ}
    (hens' : IsNEnsemble N w' Ψ') (hΨ' : ∀ k, toFockCLM (ham h' V) (Ψ' k) = (E' k : ℂ) • Ψ' k)
    (hgap' : ∀ k, IsChemGap (ham h' V) N (E' k) μ')
    (hG : ∀ z : ℂ, 0 < z.im → greenEns (ham h V) w Ψ z = greenEns (ham h' V) w' Ψ' z) :
    rdm1Ens w Ψ = rdm1Ens w' Ψ' := by
  have hc := isNumConserving_ham h V
  have hc' := isNumConserving_ham h' V
  have hT := eq_of_sum_lt_of_trace (ensWeight_posSemidef (hH := hH) hens.1 Ψ)
    (ensWeight_posSemidef (hH := hH') hens'.1 Ψ')
    (fun z hz => by
      rw [← greenEns_eq_ensSector (hH := hH) hc hens.2.2 hΨ hz,
        ← greenEns_eq_ensSector (hH := hH') hc' hens'.2.2 hΨ' hz]
      exact hG z hz)
    (sum_lt_ensWeight (hH := hH) hc hens.2.2 hgap)
    (sum_lt_ensWeight (hH := hH') hc' hens'.2.2 hgap')
    (by rw [trace_transpose, trace_transpose, trace_rdm1Ens hens, trace_rdm1Ens hens'])
  exact transpose_injective hT

/-- **C.1 (Hohenberg–Kohn for the retarded Green's function)**: with the interaction `V` fixed,
two ensembles of `N`-particle eigenstates of `h + V` and `h' + V` with a chemical-potential gap
(e.g. ground-state ensembles with `E_{N+1}^0 + E_{N-1}^0 > 2 E_N^0`) and the same retarded
Green's function have `h = h'`. -/
theorem eq_of_greenEns_eq_of_gap {V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ} {N : ℕ}
    {h h' : Matrix (Fin M) (Fin M) ℂ} (hH : (ham h V).IsHermitian) (hH' : (ham h' V).IsHermitian)
    {n n' : ℕ} {w : Fin n → ℝ} {Ψ : Fin n → Fock M} {E : Fin n → ℝ} {μ : ℝ}
    (hens : IsNEnsemble N w Ψ) (hΨ : ∀ k, toFockCLM (ham h V) (Ψ k) = (E k : ℂ) • Ψ k)
    (hgap : ∀ k, IsChemGap (ham h V) N (E k) μ)
    {w' : Fin n' → ℝ} {Ψ' : Fin n' → Fock M} {E' : Fin n' → ℝ} {μ' : ℝ}
    (hens' : IsNEnsemble N w' Ψ') (hΨ' : ∀ k, toFockCLM (ham h' V) (Ψ' k) = (E' k : ℂ) • Ψ' k)
    (hgap' : ∀ k, IsChemGap (ham h' V) N (E' k) μ')
    (hG : ∀ z : ℂ, 0 < z.im → greenEns (ham h V) w Ψ z = greenEns (ham h' V) w' Ψ' z) :
    h = h' :=
  eq_of_greenEns_eq hH hH' hens.2.1 hΨ (fun k => (hens.2.2 k).1) hens'.2.1 hΨ'
    (fun k => (hens'.2.2 k).1) hG
    (rdm1Ens_eq_of_gap hH hH' hens hΨ hgap hens' hΨ' hgap' hG)

/-! ### A.4: no particles, any number of modes and any interaction -/

section Vacuum

/-- `M` rank-one projectors `y_a y_a†` adding up to the identity of `ℂ^M` come from an
orthonormal basis. -/
lemma orthonormal_of_sum_vecMulVec {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι ≃ Fin M)
    {y : ι → Fin M → ℂ} (h : ∑ a, vecMulVec (y a) (star (y a)) = 1) (a b : ι) :
    star (y a) ⬝ᵥ y b = if a = b then 1 else 0 := by
  let Y : Matrix (Fin M) ι ℂ := of fun i k => y k i
  have hY : Y * Yᴴ = 1 := by
    rw [← h]
    ext i j
    rw [Matrix.mul_apply, Matrix.sum_apply]
    rfl
  have hY' : (Yᴴ * Y) a b = (1 : Matrix ι ι ℂ) a b := by
    rw [(mul_eq_one_comm_of_equiv e.symm).mp hY]
  rw [Matrix.mul_apply, Matrix.one_apply] at hY'
  rw [← hY']
  rfl

/-- A Lehmann sum whose rank-one weights add up to the identity and come from `M` vectors is a
free Green's function. -/
lemma lehmann_eq_greenFree {ι : Type*} [Fintype ι] (hcard : Fintype.card ι = M)
    {y : ι → Fin M → ℂ} (h : ∑ a, vecMulVec (y a) (star (y a)) = 1) (ω : ι → ℝ) :
    (∑ a, (ω a : ℂ) • vecMulVec (y a) (star (y a))).IsHermitian ∧ ∀ z : ℂ, 0 < z.im →
      ∑ a, (z - ω a)⁻¹ • vecMulVec (y a) (star (y a)) =
        greenFree (∑ a, (ω a : ℂ) • vecMulVec (y a) (star (y a))) z := by
  classical
  have hon := orthonormal_of_sum_vecMulVec (Fintype.equivFinOfCardEq hcard) h
  have hPP : ∀ a b, vecMulVec (y a) (star (y a)) * vecMulVec (y b) (star (y b)) =
      if a = b then vecMulVec (y a) (star (y a)) else 0 := by
    intro a b
    rw [vecMulVec_mul_vecMulVec, hon a b]
    split_ifs with hab
    · subst hab; rw [one_smul]
    · rw [zero_smul]; ext i j; simp [vecMulVec]
  refine ⟨?_, fun z hz => ?_⟩
  · rw [IsHermitian, conjTranspose_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [conjTranspose_smul, conjTranspose_vecMulVec, star_star, Complex.star_def,
      Complex.conj_ofReal]
  have hne : ∀ a, z - ω a ≠ 0 := by
    intro a h0; have := congrArg Complex.im h0; simp at this; linarith
  set P := fun a => vecMulVec (y a) (star (y a))
  have hHP : ∀ a, (z • (1 : Matrix (Fin M) (Fin M) ℂ) - ∑ b, (ω b : ℂ) • P b) * P a =
      (z - ω a) • P a := by
    intro a
    rw [sub_mul, Finset.sum_mul, smul_mul_assoc, Matrix.one_mul, sub_smul]
    congr 1
    rw [Finset.sum_eq_single a]
    · rw [smul_mul_assoc, hPP, ite_eq_left rfl]
    · intro b _ hb; rw [smul_mul_assoc, hPP, ite_eq_right hb, smul_zero]
    · simp
  refine (Matrix.inv_eq_right_inv ?_).symm
  rw [Finset.mul_sum]
  calc _ = ∑ a, P a := Finset.sum_congr rfl fun a _ => by
          rw [mul_smul_comm, hHP, smul_smul, inv_mul_cancel₀ (hne a), one_smul]
    _ = 1 := h

/-- The vacuum of `M` modes. -/
noncomputable def vacuum : Fock M := EuclideanSpace.single ∅ 1

lemma isNState_vacuum : IsNState 0 (vacuum (M := M)) := by
  have := isNState_single (M := M) ∅
  rwa [Finset.card_empty] at this

lemma eq_smul_vacuum {Ψ : Fock M} (hΨ : IsNState 0 Ψ) : Ψ = Ψ ∅ • vacuum := by
  ext s
  by_cases hs : s = ∅
  · subst hs; simp [vacuum]
  · rw [isNState_apply_eq_zero hΨ (by simpa using hs)]
    simp [vacuum, hs]

lemma rdm1_vacuum : rdm1 (vacuum (M := M)) = 0 := by
  ext i j
  have h0 : annOp j (vacuum (M := M)) = 0 := by
    ext t
    exact annOp_apply_eq_zero (fun s hs => isNState_apply_eq_zero isNState_vacuum hs) j
      (by omega)
  simp [rdm1, h0]

/-- The vacuum is an eigenstate of any number-conserving Hermitian `H`. -/
lemma vacuum_eigen {H : FockOp M} (hH : H.IsHermitian) (hc : IsNumConserving H) :
    toFockCLM H vacuum = (((H ∅ ∅).re : ℝ) : ℂ) • vacuum := by
  change toFockCLM H (WithLp.toLp 2 (Pi.single ∅ 1)) = _
  rw [toEuclideanCLM_toLp]
  change _ = _ • WithLp.toLp 2 (Pi.single ∅ 1)
  rw [← WithLp.toLp_smul, coe_re_of_isHermitian hH]
  congr 1
  funext s
  rw [mulVec_single_one]
  by_cases hs : s = ∅
  · subst hs; simp
  · have hcard : s.card ≠ (∅ : Finset (Fin M)).card := by simpa using hs
    simp [apply_eq_zero_of_card_ne hc hcard, hs]

/-- The vacuum is the zero-particle ground state. -/
lemma isNGround_vacuum {H : FockOp M} (hH : H.IsHermitian) (hc : IsNumConserving H) :
    IsNGround H 0 vacuum (H ∅ ∅).re := by
  refine ⟨isNState_vacuum, vacuum_eigen hH hc, fun Φ hΦ => ?_⟩
  have hph := phase_of_unit hΦ.1 isNState_vacuum.1 (eq_smul_vacuum hΦ)
  rw [eq_smul_vacuum hΦ, map_smul, vacuum_eigen hH hc, inner_smul_left, inner_smul_right,
    inner_smul_right, inner_self_eq_norm_sq_to_K, isNState_vacuum.1]
  have : (starRingEnd ℂ) (Φ ∅) * (Φ ∅ * (((H ∅ ∅).re : ℂ) * ((1 : ℝ) : ℂ) ^ 2)) =
      ((H ∅ ∅).re : ℂ) := by
    rw [← Complex.star_def]; push_cast; linear_combination ((H ∅ ∅).re : ℂ) * hph
  have h2 := congrArg Complex.re this
  rw [Complex.ofReal_re] at h2
  exact h2.ge

/-- The one-particle configurations are the singletons. -/
noncomputable def singletonEquiv : {s : Finset (Fin M) // s.card = 0 + 1} ≃ Fin M :=
  (Equiv.ofBijective (fun i : Fin M => (⟨{i}, by simp⟩ : {s : Finset (Fin M) // s.card = 0 + 1}))
    ⟨fun i j hij => by simpa using congrArg Subtype.val hij, fun s => by
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp s.2
      exact ⟨i, Subtype.ext hi.symm⟩⟩).symm

/-- The Green's function of the vacuum of a number-conserving Hermitian `H` (any `M`) is a free
Green's function. -/
theorem greenMat_vacuum_free {H : FockOp M} (hH : H.IsHermitian) (hc : IsNumConserving H) :
    ∃ h' : Matrix (Fin M) (Fin M) ℂ, h'.IsHermitian ∧
      ∀ z : ℂ, 0 < z.im → greenMat H vacuum z = greenFree h' z := by
  have : IsEmpty {s : Finset (Fin M) // s.card + 1 = 0} := ⟨fun s => by have := s.2; omega⟩
  have hsum := sum_particle_weight (hH := hH) (isNState_vacuum (M := M))
  rw [rdm1_vacuum, transpose_zero, sub_zero] at hsum
  set y := fun a => star (partVec hH 0 vacuum a)
  have hsum' : ∑ a, vecMulVec (y a) (star (y a)) = 1 := by simpa [y] using hsum
  set ω := fun a => sectorEnergy hH (fun s => s.card = 0 + 1) a - (H ∅ ∅).re
  obtain ⟨hh', hfree⟩ := lehmann_eq_greenFree (by simp [Fintype.card_congr singletonEquiv]) hsum' ω
  refine ⟨_, hh', fun z hz => ?_⟩
  rw [greenMat_eq_sector (hH := hH) hc isNState_vacuum (vacuum_eigen hH hc) hz, ← hfree z hz,
    Finset.sum_of_isEmpty (Finset.univ : Finset {s : Finset (Fin M) // s.card + 1 = 0}),
    add_zero]
  simp [y, ω]

lemma fockMat_zero_rdm (h : Matrix (Fin M) (Fin M) ℂ)
    (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) : fockMat h V 0 = h := by
  ext a b; simp [fockMat]

/-- With `V` fixed, the vacuum Green's function of `h + V` is `(z - h)⁻¹`. -/
theorem greenMat_ham_vacuum {h : Matrix (Fin M) (Fin M) ℂ}
    {V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ} (hH : (ham h V).IsHermitian) {z : ℂ}
    (hz : 0 < z.im) : greenMat (ham h V) vacuum z = greenFree h z := by
  have hc := isNumConserving_ham h V
  obtain ⟨h'', -, hfree⟩ := greenMat_vacuum_free hH hc
  have m1 := hasFirstMoment_greenMat hH (vacuum_eigen hH hc) isNState_vacuum.1
  have m2 := (hasFirstMoment_greenFree h'').congr fun z hz => (hfree z hz).symm
  have hmom := m1.unique m2
  rw [rdm1_vacuum, fockMat_zero_rdm] at hmom
  rw [hfree z hz, hmom]

lemma greenEns_vacuum {H : FockOp M} {n : ℕ} {w : Fin n → ℝ} {Ψ : Fin n → Fock M}
    (hens : IsNEnsemble 0 w Ψ) (z : ℂ) : greenEns H w Ψ z = greenMat H vacuum z :=
  greenEns_of_phases hens.2.1 (fun k => ⟨Ψ k ∅,
    phase_of_unit (hens.2.2 k).1 isNState_vacuum.1 (eq_smul_vacuum (hens.2.2 k)),
    eq_smul_vacuum (hens.2.2 k)⟩) z

/-- **A.4 (no particles; any `M`)**: the N-representable Green's functions are exactly the free
ones `(z - h')⁻¹`, `h'` Hermitian. -/
theorem isNRepGreen_zero_iff {G : ℂ → Matrix (Fin M) (Fin M) ℂ} :
    IsNRepGreen 0 G ↔
      ∃ h' : Matrix (Fin M) (Fin M) ℂ, h'.IsHermitian ∧
        ∀ z : ℂ, 0 < z.im → G z = greenFree h' z := by
  constructor
  · rintro ⟨H, hH, hc, n, w, Ψ, E, hens, -, hGz⟩
    obtain ⟨h', hh', hfree⟩ := greenMat_vacuum_free hH hc
    exact ⟨h', hh', fun z hz => by rw [hGz z hz, greenEns_vacuum hens, hfree z hz]⟩
  · rintro ⟨h', hh', hG⟩
    have hH : (ham h' 0).IsHermitian := by
      have : twoBody (0 : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) = 0 := by simp [twoBody]
      rw [ham, this, add_zero]; exact oneBody_isHermitian hh'
    have hc := isNumConserving_ham h' 0
    refine ⟨ham h' 0, hH, hc, 1, ![1], ![vacuum], ![((ham h' 0) ∅ ∅).re],
      ⟨fun _ => by simp, by simp, fun k => by fin_cases k; exact isNState_vacuum⟩,
      fun k => by fin_cases k; exact vacuum_eigen hH hc, fun z hz => ?_⟩
    rw [hG z hz, greenEns_vacuum ⟨fun _ => by simp, by simp,
      fun k => by fin_cases k; exact isNState_vacuum⟩, greenMat_ham_vacuum hH hz]

/-- **A.4 (no particles; any `M`, any interaction `V` with `h + V` Hermitian)**: the
V-representable Green's functions are exactly the free ones. -/
theorem isVRepGreen_zero_iff {V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ}
    (hV : (twoBody V).IsHermitian) {G : ℂ → Matrix (Fin M) (Fin M) ℂ} :
    IsVRepGreen V 0 G ↔
      ∃ h' : Matrix (Fin M) (Fin M) ℂ, h'.IsHermitian ∧
        ∀ z : ℂ, 0 < z.im → G z = greenFree h' z := by
  constructor
  · rintro ⟨h, hh, n, w, Ψ, E, hens, -, hGz⟩
    exact ⟨h, hh, fun z hz => by
      rw [hGz z hz, greenEns_vacuum hens, greenMat_ham_vacuum ((oneBody_isHermitian hh).add hV) hz]⟩
  · rintro ⟨h', hh', hG⟩
    have hH : (ham h' V).IsHermitian := (oneBody_isHermitian hh').add hV
    have hens : IsNEnsemble 0 ![(1 : ℝ)] ![vacuum (M := M)] :=
      ⟨fun _ => by simp, by simp, fun k => by fin_cases k; exact isNState_vacuum⟩
    refine ⟨h', hh', 1, ![1], ![vacuum], ((ham h' V) ∅ ∅).re, hens,
      fun k => by fin_cases k; exact isNGround_vacuum hH (isNumConserving_ham h' V),
      fun z hz => ?_⟩
    rw [hG z hz, greenEns_vacuum hens, greenMat_ham_vacuum hH hz]

end Vacuum

end QM.Green
