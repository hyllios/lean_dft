/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import DFT.Lattice.Bridge.HubbardDimer

/-!
# A certified value of the Hubbard dimer functional at an asymmetric density (N4)

For the half-filled Hubbard dimer `hubD 1 4` (hopping `t = 1`, on-site `U = 4`) and the density
`(5/4, 3/4)` (site imbalance `½`), Lieb's functional is enclosed by rational endpoints:
`-0.416 ≤ F(5/4, 3/4) ≤ -0.4158`. The exact value is `≈ -0.415960`.

* **Upper bound.** For a normalized `ψ`, `F(ρ_ψ) ≤ ⟨ψ, H₀ ψ⟩`. Two rational unit vectors
  `ψ₁ = (45, 51, 51, 13)/86` and `ψ₂ = (172, 199, 198, 50)/333` have densities on either side of
  `(5/4, 3/4)`, and convexity of `F` along the chord gives the bound `-142876/343545`.
* **Lower bound.** `F(ρ) ≥ E(v) - v·ρ` for every `v`. At `v = (-57/20, 0)` the matrix
  `H(v) - e` with `e = -7957/2000` is positive semidefinite by an exact rational `LDLᵀ`
  factorization, so `E(v) ≥ e` and `F(ρ) ≥ e + 57/16 = -0.416`.

## Main results

* `lieb_le_qf`: the constrained-search upper bound `F(ρ_ψ) ≤ ⟨ψ, H₀ ψ⟩` for normalized `ψ`.
* `le_Egs_of_qf`: a variational lower bound `e ‖φ‖² ≤ ⟨φ, H(v) φ⟩` gives `e ≤ E(v)`.
* `lieb_hubD_certificate`: `-0.416 ≤ F(5/4, 3/4) ≤ -0.4158`.
-/

open DFT.Lattice.HK DFT.Lattice.KohnSham DFT.Lattice.Spin DFT.Lattice.TDDFT

open QM.Finite

namespace DFT.Lattice.Bridge

open Matrix

namespace HubbardDimer

section general

variable {C V : Type*} [Fintype C] [DecidableEq C] [Fintype V] [Nonempty C]

/-- **Constrained-search upper bound.** Lieb's functional at the density of a normalized state is
at most the state's internal energy. -/
theorem lieb_le_qf {H0 : Matrix C C ℝ} (hH0 : H0.IsSymm) (n : V → C → ℝ) {ψ : C → ℝ}
    (hn : ψ ⬝ᵥ ψ = 1) : lieb H0 n (dens n ψ) ≤ qf H0 ψ := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨v, rfl⟩
  have := gsEnergy_le (hamN_isSymm hH0 n v) hn
  rw [qf_hamN] at this
  unfold Egs
  have hd : ∑ i, v i * dens n ψ i = v ⬝ᵥ dens n ψ := rfl
  linarith

/-- A variational lower bound on `H(v)` bounds the ground-state energy from below. -/
theorem le_Egs_of_qf {H0 : Matrix C C ℝ} (hH0 : H0.IsSymm) (n : V → C → ℝ) (v : V → ℝ) {e : ℝ}
    (h : ∀ φ, e * (φ ⬝ᵥ φ) ≤ qf (hamN H0 n v) φ) : e ≤ Egs H0 n v := by
  obtain ⟨g, hg, hn⟩ := exists_groundState (hamN_isSymm hH0 n v)
  unfold Egs
  rw [← qf_groundState_eq (hamN_isSymm hH0 n v) hg hn]
  simpa [hn] using h g

end general

/-- First rational trial state, with density `(2313/1849, 1385/1849)`. -/
noncomputable def psiA : Fin 4 → ℝ := ![45 / 86, 51 / 86, 51 / 86, 13 / 86]

/-- Second rational trial state, with density `(1243/999, 755/999)`. -/
noncomputable def psiB : Fin 4 → ℝ := ![172 / 333, 199 / 333, 198 / 333, 50 / 333]

lemma psiA_norm : psiA ⬝ᵥ psiA = 1 := by
  simp [psiA, dotProduct, Fin.sum_univ_four]; norm_num

lemma psiB_norm : psiB ⬝ᵥ psiB = 1 := by
  simp [psiB, dotProduct, Fin.sum_univ_four]; norm_num

lemma qf_psiA : qf (hubD 1 4) psiA = -764 / 1849 := by
  simp [qf, hubD, psiA, mulVec, dotProduct, Fin.sum_univ_four]; norm_num

lemma qf_psiB : qf (hubD 1 4) psiB = -47932 / 110889 := by
  simp [qf, hubD, psiB, mulVec, dotProduct, Fin.sum_univ_four]; norm_num

/-- The target density is on the chord between the two trial densities. -/
lemma rho_eq_combo :
    (![5 / 4, 3 / 4] : Fin 2 → ℝ) =
      (42527 / 49520 : ℝ) • dens occD psiA + (6993 / 49520 : ℝ) • dens occD psiB := by
  funext i
  fin_cases i <;> simp [dens, occD, psiA, psiB, Fin.sum_univ_four] <;> norm_num

lemma lieb_hubD_upper : lieb (hubD 1 4) occD ![5 / 4, 3 / 4] ≤ -2079 / 5000 := by
  have hS := hubD_isSymm 1 4
  have hA := dens_mem_domain occD psiA_norm
  have hB := dens_mem_domain occD psiB_norm
  have hconv := (lieb_convexOn hS occD).2 hA hB (by norm_num : (0 : ℝ) ≤ 42527 / 49520)
    (by norm_num : (0 : ℝ) ≤ 6993 / 49520) (by norm_num)
  rw [← rho_eq_combo] at hconv
  have uA := lieb_le_qf hS occD psiA_norm
  have uB := lieb_le_qf hS occD psiB_norm
  rw [qf_psiA] at uA
  rw [qf_psiB] at uB
  simp only [smul_eq_mul] at hconv
  linarith

/-- The potential `v = (-57/20, 0)` used in the lower bound. -/
noncomputable def vLow : Fin 2 → ℝ := ![-(57 / 20), 0]

/-- **Exact `LDLᵀ` certificate.** `H(v) - e` is positive semidefinite for `v = (-57/20, 0)` and
`e = -7957/2000`; the pivots are `4557/2000`, `6285149/9114000`, `5157581293/12570298000` and
`8122593/4570298000`. -/
lemma hamN_vLow : hamN (hubD 1 4) occD vLow =
    !![-(17 / 10), -1, -1, 0; -1, -(57 / 20), 0, -1; -1, 0, -(57 / 20), -1; 0, -1, -1, 4] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hamN, hubD, occD, vLow, Fin.sum_univ_two]
  norm_num

lemma qf_hamN_vLow_ge (φ : Fin 4 → ℝ) :
    (-7957 / 2000 : ℝ) * (φ ⬝ᵥ φ) ≤ qf (hamN (hubD 1 4) occD vLow) φ := by
  rw [hamN_vLow]
  simp [qf, mulVec, dotProduct, Fin.sum_univ_four]
  nlinarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 4557 / 2000)
      (sq_nonneg (φ 0 - 2000 / 4557 * φ 1 - 2000 / 4557 * φ 2)),
    mul_nonneg (by norm_num : (0 : ℝ) ≤ 6285149 / 9114000)
      (sq_nonneg (φ 1 - 4000000 / 6285149 * φ 2 - 9114000 / 6285149 * φ 3)),
    mul_nonneg (by norm_num : (0 : ℝ) ≤ 5157581293 / 12570298000)
      (sq_nonneg (φ 2 - 9114000 / 2285149 * φ 3)),
    mul_nonneg (by norm_num : (0 : ℝ) ≤ 8122593 / 4570298000) (sq_nonneg (φ 3))]

lemma rho_mem_domain : (![5 / 4, 3 / 4] : Fin 2 → ℝ) ∈ DensDomain occD := by
  refine ⟨![1 / 4, 3 / 4, 0, 0], ?_, ?_, ?_⟩
  · intro c; fin_cases c <;> simp
    norm_num
  · simp [Fin.sum_univ_four]; norm_num
  · funext i; fin_cases i <;> simp [occD, Fin.sum_univ_four]
    norm_num

lemma lieb_hubD_lower : -(52 / 125 : ℝ) ≤ lieb (hubD 1 4) occD ![5 / 4, 3 / 4] := by
  have hS := hubD_isSymm 1 4
  have hE := le_Egs_of_qf hS occD vLow qf_hamN_vLow_ge
  have hl := le_lieb hS occD rho_mem_domain vLow
  have hdot : vLow ⬝ᵥ (![5 / 4, 3 / 4] : Fin 2 → ℝ) = -57 / 16 := by
    simp [vLow, dotProduct, Fin.sum_univ_two]; norm_num
  rw [hdot] at hl
  linarith

/-- **N4: a certified value of the dimer functional.** For the half-filled Hubbard dimer with
`t = 1`, `U = 4`, Lieb's functional at the density `(5/4, 3/4)` lies in `[-0.416, -0.4158]`. -/
theorem lieb_hubD_certificate :
    -(416 / 1000 : ℝ) ≤ lieb (hubD 1 4) occD ![5 / 4, 3 / 4] ∧
      lieb (hubD 1 4) occD ![5 / 4, 3 / 4] ≤ -(4158 / 10000 : ℝ) := by
  constructor
  · have := lieb_hubD_lower; norm_num at this ⊢; linarith
  · have := lieb_hubD_upper; norm_num at this ⊢; linarith

end HubbardDimer

end DFT.Lattice.Bridge
