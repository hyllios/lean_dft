/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.Green.HighFrequency
import QM.Green.Residue
import QM.Green.Vacuum

/-!
# Fixed interaction: the Green's function and the one-body density matrix determine `h`

For `H = h + V` with the interaction `V` fixed, the first moment of the Green's function of any
eigenstate (or ensemble of eigenstates of one `H`) is the Fock matrix `F(γ) = h + Σ_HF[γ]` (S3).
Hence `h = M₁[G] - Σ_HF[γ]`: the pair `(G, γ)` determines `h`, with no ground-state or genericity
assumption. The occupations `γ` are the equal-time value of the lesser Green's function `G^<`.
They are needed: on two modes an excited state of one `h` and the ground state of another `h'` can
have the same retarded `G` (`hubH_green_not_injective`, in `QM.Green.TwoMode.FixedU`). In a chemical-potential gap (`E_{N+1}^0 + E_{N-1}^0 > 2 E_N^0`),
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
* `IsChemGap`, `isChemGap_of_convex`: `μ` in the chemical-potential gap.
* `rdm1Ens_eq_of_gap`, `eq_of_greenEns_eq_of_gap` (**C.1**): in a gap, the retarded `G` alone
  determines `γ` and hence `h`.
* `greenMat_ham_vacuum`, `isVRepGreen_zero_iff` (**A.4**): with no particles the V-representable
  Green's functions are exactly the free ones (the N-representable case, `isNRepGreen_zero_iff`, is
  in `QM.Green.Vacuum`).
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

/-- The gap puts every addition pole at or above the cutoff. -/
lemma IsChemGap.le_particlePole {H : FockOp M} {N : ℕ} {E μ : ℝ} (hg : IsChemGap H N E μ)
    (hH : H.IsHermitian) (hc : IsNumConserving H) (a : {s : Finset (Fin M) // s.card = N + 1}) :
    μ ≤ sectorEnergy hH (fun s => s.card = N + 1) a - E := by
  have hs : IsNState (N + 1) (sectorBasis hH _ a) :=
    isNState_of_support (norm_sectorBasis hH a) fun s h => sectorBasis_apply_eq_zero hH a h
  simpa only [re_inner_sectorBasis hH (blk_card hc (N + 1)) a] using hg.1 _ hs

/-- The gap puts every removal pole strictly below the cutoff. -/
lemma IsChemGap.holePole_lt {H : FockOp M} {N : ℕ} {E μ : ℝ} (hg : IsChemGap H N E μ)
    (hH : H.IsHermitian) (hc : IsNumConserving H) (b : {s : Finset (Fin M) // s.card + 1 = N}) :
    E - sectorEnergy hH (fun s => s.card + 1 = N) b < μ := by
  have hs : IsNState b.1.card (sectorBasis hH _ b) :=
    isNState_of_support (norm_sectorBasis hH b) fun s h => sectorBasis_apply_eq_zero hH b
      (fun he => h (by have := b.2; omega))
  simpa only [re_inner_sectorBasis hH (blk_card_succ hc N) b] using hg.2 _ _ b.2 hs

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

/-- A chemical-potential cut for the transitions which carry weight in an ensemble.
A zero-weight state or transition imposes no constraint on the cutoff. -/
def IsActiveGap (hH : H.IsHermitian) (N : ℕ) (w : Fin n → ℝ) (Ψ : Fin n → Fock M)
    (E : Fin n → ℝ) (μ : ℝ) : Prop :=
  ∀ p, ensWeight hH N w Ψ p ≠ 0 → (ensPole hH N E p < μ ↔ p.2.isRight = true)

lemma activeGap_of_chemGap (hc : IsNumConserving H) {E : Fin n → ℝ} {μ : ℝ}
    (hg : ∀ k, IsChemGap H N (E k) μ) (w : Fin n → ℝ) (Ψ : Fin n → Fock M) :
    IsActiveGap hH N w Ψ E μ := by
  rintro ⟨k, a | b⟩ _
  · simp [ensPole, not_lt.mpr ((hg k).le_particlePole hH hc a)]
  · simp [ensPole, (hg k).holePole_lt hH hc b]

/-- Integrating any multiplier below the cut selects the removal transitions. -/
lemma sum_cut_activeGap {w : Fin n → ℝ} {Ψ : Fin n → Fock M} {E : Fin n → ℝ} {μ : ℝ}
    (hg : IsActiveGap hH N w Ψ E μ) (f : ℝ → ℂ) :
    ∑ p, (if ensPole hH N E p < μ then f (ensPole hH N E p) else 0) • ensWeight hH N w Ψ p =
      ∑ k, ∑ b, f (E k - sectorEnergy hH _ b) • ensWeight hH N w Ψ (k, .inr b) := by
  have term p : (if ensPole hH N E p < μ then f (ensPole hH N E p) else 0) • ensWeight hH N w Ψ p =
      (if p.2.isRight then f (ensPole hH N E p) else 0) • ensWeight hH N w Ψ p := by
    by_cases hw : ensWeight hH N w Ψ p = 0
    · simp [hw]
    · by_cases hp : ensPole hH N E p < μ
      · rw [ite_eq_left hp, ite_eq_left ((hg p hw).mp hp)]
      · rw [ite_eq_right hp, ite_eq_right (fun h => hp ((hg p hw).mpr h))]
  simp only [term]
  simp only [Fintype.sum_prod_type, Fintype.sum_sum_type, Sum.isRight_inl, Sum.isRight_inr,
    Bool.false_eq_true, ite_false, ite_true, zero_smul, Finset.sum_const_zero, zero_add, ensPole]

lemma sum_lt_ensWeight_of_activeGap {w : Fin n → ℝ} {Ψ : Fin n → Fock M} {E : Fin n → ℝ}
    {μ : ℝ} (hN : ∀ k, IsNState N (Ψ k)) (hg : IsActiveGap hH N w Ψ E μ) :
    ∑ p, (if ensPole hH N E p < μ then (1 : ℂ) else 0) • ensWeight hH N w Ψ p =
      (rdm1Ens w Ψ)ᵀ := by
  rw [sum_cut_activeGap hg (fun _ => 1)]
  simp only [ensWeight, one_smul, ← Finset.smul_sum, sum_hole_weight (hN _), rdm1Ens,
    transpose_sum, transpose_smul]

/-- In a gap, the weights below `μ` are exactly the hole weights, which add up to `γᵀ`. -/
theorem sum_lt_ensWeight (hc : IsNumConserving H) {w : Fin n → ℝ} {Ψ : Fin n → Fock M}
    {E : Fin n → ℝ} (hN : ∀ k, IsNState N (Ψ k)) {μ : ℝ} (hgap : ∀ k, IsChemGap H N (E k) μ) :
    ∑ p, (if ensPole hH N E p < μ then (1 : ℂ) else 0) • ensWeight hH N w Ψ p =
      (rdm1Ens w Ψ)ᵀ := by
  exact sum_lt_ensWeight_of_activeGap hN (activeGap_of_chemGap hc hgap w Ψ)

end Gap

/-- With cuts for nonzero spectral weights, equal Green functions determine the density. -/
theorem rdm1Ens_eq_of_activeGap {H H' : FockOp M} (hH : H.IsHermitian) (hH' : H'.IsHermitian)
    (hc : IsNumConserving H) (hc' : IsNumConserving H') {N : ℕ}
    {n n' : ℕ} {w : Fin n → ℝ} {Ψ : Fin n → Fock M} {E : Fin n → ℝ} {μ : ℝ}
    (hens : IsNEnsemble N w Ψ) (hΨ : ∀ k, toFockCLM H (Ψ k) = (E k : ℂ) • Ψ k)
    (hgap : IsActiveGap hH N w Ψ E μ)
    {w' : Fin n' → ℝ} {Ψ' : Fin n' → Fock M} {E' : Fin n' → ℝ} {μ' : ℝ}
    (hens' : IsNEnsemble N w' Ψ') (hΨ' : ∀ k, toFockCLM H' (Ψ' k) = (E' k : ℂ) • Ψ' k)
    (hgap' : IsActiveGap hH' N w' Ψ' E' μ')
    (hG : ∀ z : ℂ, 0 < z.im → greenEns H w Ψ z = greenEns H' w' Ψ' z) :
    rdm1Ens w Ψ = rdm1Ens w' Ψ' := by
  have hT := eq_of_sum_lt_of_trace (ensWeight_posSemidef (hH := hH) hens.1 Ψ)
    (ensWeight_posSemidef (hH := hH') hens'.1 Ψ')
    (fun z hz => by
      rw [← greenEns_eq_ensSector (hH := hH) hc hens.2.2 hΨ hz,
        ← greenEns_eq_ensSector (hH := hH') hc' hens'.2.2 hΨ' hz]
      exact hG z hz)
    (sum_lt_ensWeight_of_activeGap (hH := hH) hens.2.2 hgap)
    (sum_lt_ensWeight_of_activeGap (hH := hH') hens'.2.2 hgap')
    (by rw [trace_transpose, trace_transpose, trace_rdm1Ens hens, trace_rdm1Ens hens'])
  exact transpose_injective hT

/-- Theorem 4 with a gap only for active transitions in each ensemble. -/
theorem eq_of_greenEns_eq_of_activeGap {V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ} {N : ℕ}
    {h h' : Matrix (Fin M) (Fin M) ℂ} (hH : (ham h V).IsHermitian) (hH' : (ham h' V).IsHermitian)
    {n n' : ℕ} {w : Fin n → ℝ} {Ψ : Fin n → Fock M} {E : Fin n → ℝ} {μ : ℝ}
    (hens : IsNEnsemble N w Ψ) (hΨ : ∀ k, toFockCLM (ham h V) (Ψ k) = (E k : ℂ) • Ψ k)
    (hgap : IsActiveGap hH N w Ψ E μ)
    {w' : Fin n' → ℝ} {Ψ' : Fin n' → Fock M} {E' : Fin n' → ℝ} {μ' : ℝ}
    (hens' : IsNEnsemble N w' Ψ') (hΨ' : ∀ k, toFockCLM (ham h' V) (Ψ' k) = (E' k : ℂ) • Ψ' k)
    (hgap' : IsActiveGap hH' N w' Ψ' E' μ')
    (hG : ∀ z : ℂ, 0 < z.im → greenEns (ham h V) w Ψ z = greenEns (ham h' V) w' Ψ' z) :
    h = h' :=
  eq_of_greenEns_eq hH hH' hens.2.1 hΨ (fun k => (hens.2.2 k).1) hens'.2.1 hΨ'
    (fun k => (hens'.2.2 k).1) hG
    (rdm1Ens_eq_of_activeGap hH hH' (isNumConserving_ham h V) (isNumConserving_ham h' V) hens hΨ hgap
      hens' hΨ' hgap' hG)

/-- **C.1 (the retarded `G` determines `γ` in a gap)**: fix `N`. For ensembles of `N`-particle
eigenstates of two Hermitian number-conserving Hamiltonians whose levels all have `μ` (resp. `μ'`)
in their chemical-potential gap — e.g. ground-state ensembles with
`E_{N+1}^0 + E_{N-1}^0 > 2 E_N^0` — equal retarded Green's functions imply equal one-body density
matrices. -/
theorem rdm1Ens_eq_of_gap {H H' : FockOp M} (hH : H.IsHermitian) (hH' : H'.IsHermitian)
    (hc : IsNumConserving H) (hc' : IsNumConserving H') {N : ℕ}
    {n n' : ℕ} {w : Fin n → ℝ} {Ψ : Fin n → Fock M} {E : Fin n → ℝ} {μ : ℝ}
    (hens : IsNEnsemble N w Ψ) (hΨ : ∀ k, toFockCLM H (Ψ k) = (E k : ℂ) • Ψ k)
    (hgap : ∀ k, IsChemGap H N (E k) μ)
    {w' : Fin n' → ℝ} {Ψ' : Fin n' → Fock M} {E' : Fin n' → ℝ} {μ' : ℝ}
    (hens' : IsNEnsemble N w' Ψ') (hΨ' : ∀ k, toFockCLM H' (Ψ' k) = (E' k : ℂ) • Ψ' k)
    (hgap' : ∀ k, IsChemGap H' N (E' k) μ')
    (hG : ∀ z : ℂ, 0 < z.im → greenEns H w Ψ z = greenEns H' w' Ψ' z) :
    rdm1Ens w Ψ = rdm1Ens w' Ψ' :=
  rdm1Ens_eq_of_activeGap hH hH' hc hc' hens hΨ (activeGap_of_chemGap hc hgap w Ψ)
    hens' hΨ' (activeGap_of_chemGap hc' hgap' w' Ψ') hG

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
    (rdm1Ens_eq_of_gap hH hH' (isNumConserving_ham h V) (isNumConserving_ham h' V) hens hΨ hgap
      hens' hΨ' hgap' hG)

/-! ### A.4: no particles, any number of modes and any interaction -/

section Vacuum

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
