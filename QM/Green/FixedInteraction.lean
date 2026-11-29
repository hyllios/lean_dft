/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.Green.HighFrequency
import QM.Green.TwoMode

/-!
# Fixed interaction: the Green's function and the one-body density matrix determine `h`

For `H = h + V` with the interaction `V` fixed, the first moment of the Green's function of any
eigenstate (or ensemble of eigenstates of one `H`) is the Fock matrix `F(γ) = h + Σ_HF[γ]` (S3).
Hence `h = M₁[G] - Σ_HF[γ]`: the pair `(G, γ)` determines `h`, with no ground-state or genericity
assumption. The occupations `γ` are the equal-time value of the lesser Green's function `G^<`.
They are needed: on two modes an excited state of one `h` and the ground state of another `h'` can
have the same retarded `G`.

## Main definitions

* `greenLess H Ψ i j t = i ⟨Ψ, c_j† c_i(t) Ψ⟩`: the lesser Green's function (**B.0**).
* `HasFirstMoment G M₁`: `iη (iη G(iη) - 1) → M₁` as `η → ∞`.

## Main results

* `greenLess_zero`: `G^<_ij(0) = i γ_ji`.
* `hasFirstMoment_lehmann`: a Lehmann sum with weights adding up to `1` has first moment
  `Σ_k ω_k W_k`.
* `fockMat_eq_add`, `sum_smul_fockMat`: `F(γ) = h + Σ_HF[γ]` is affine in `γ`.
* `hasFirstMoment_greenMat`, `hasFirstMoment_greenEns`: the first moment is `F(γ)`.
* `eq_of_hasFirstMoment` (**B.1**): `h = M₁[G] - Σ_HF[γ]`.
* `eq_of_greenEns_eq` (**B.2**): fixed `V`, same `G` and same `γ` imply the same `h`.
* `hubH_green_not_injective` (**B.3**): two modes, `U ≠ 0`: the same `G` from `h ≠ h'`.
-/

namespace QM.Green

open Matrix Complex QM.ManyBody Filter Topology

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

end QM.Green
