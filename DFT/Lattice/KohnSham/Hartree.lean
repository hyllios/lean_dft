/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import DFT.Lattice.KohnSham.AdiabaticConnection

/-!
# Hartree subtraction for lattice density–density interactions

## Main results

* `trv_pairHamiltonian` expresses the interaction energy in terms of ensemble pair occupations.
* `xcEnergy_eq_integral_covariance` gives the exchange–correlation energy as the coupling
  integral of the weighted occupation covariances of any family of minimizing ensembles.
-/

namespace DFT.Lattice.KohnSham

open Matrix MeasureTheory

variable {C V : Type*}

/-- A real symmetric interaction between distinct lattice sites. -/
structure PairInteraction (V : Type*) where
  weight : Matrix V V ℝ
  symmetric : weight.IsSymm
  zero_diag : ∀ i, weight i i = 0

/-- The diagonal two-body Hamiltonian, with the factor one half for the ordered site sum. -/
noncomputable def pairHamiltonian [Fintype V] [DecidableEq C] (U : PairInteraction V)
    (n : V → C → ℝ) : Matrix C C ℝ :=
  (1 / 2 : ℝ) • ∑ i, ∑ j, U.weight i j • diagonal (fun c => n i c * n j c)

/-- The ensemble expectation of the product of two site occupations. -/
def pairOccupation [Fintype C] (n : V → C → ℝ) (Γ : Matrix C C ℝ) (i j : V) : ℝ :=
  ensDens (fun k c => n i c * n k c) Γ j

/-- The classical pair energy of the prescribed site densities. -/
noncomputable def hartreeEnergy [Fintype V] (U : PairInteraction V) (ρ : V → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i, ∑ j, U.weight i j * (ρ i * ρ j)

variable [DecidableEq C] [Fintype V]

lemma isSymm_pairHamiltonian (U : PairInteraction V) (n : V → C → ℝ) :
    (pairHamiltonian U n).IsSymm := by
  simp only [IsSymm, pairHamiltonian, transpose_smul, transpose_sum, diagonal_transpose]

variable [Fintype C]

/-- Pair occupations determine the interaction energy even when the ensemble has off-diagonal
matrix elements in the configuration basis. -/
theorem trv_pairHamiltonian (U : PairInteraction V) (n : V → C → ℝ) (Γ : Matrix C C ℝ) :
    Scope.trv (pairHamiltonian U n) Γ =
      (1 / 2 : ℝ) * ∑ i, ∑ j, U.weight i j * pairOccupation n Γ i j := by
  simp only [pairHamiltonian, Scope.trv_smul, Scope.trv_sum]
  have hpair (i j : V) :
      Scope.trv (diagonal (fun c => n i c * n j c)) Γ = pairOccupation n Γ i j := by
    simp [pairOccupation, ensDens, Scope.trv, trace, mul_diagonal, mul_comm]
  simp only [hpair]

variable [Nonempty C]

/-- Exchange–correlation energy at a fixed density, after subtracting the noninteracting
constrained-search energy and the Hartree energy. -/
noncomputable def xcEnergy (T : Matrix C C ℝ) (U : PairInteraction V) (n : V → C → ℝ)
    (ρ : V → ℝ) : ℝ :=
  lieb (T + pairHamiltonian U n) n ρ - lieb T n ρ - hartreeEnergy U ρ

/-- For any minimizing ensemble family at fixed density, the exchange–correlation energy is
one half the integral of the interaction-weighted pair covariances. -/
theorem xcEnergy_eq_integral_covariance {T : Matrix C C ℝ} (hT : T.IsSymm)
    (U : PairInteraction V) (n : V → C → ℝ) {ρ : V → ℝ} (hρ : ρ ∈ DensDomain n)
    (Γ : ℝ → Matrix C C ℝ) (hmin : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      Γ t ∈ Scope.densMats ∧ ensDens n (Γ t) = ρ ∧
      lieb (T + t • pairHamiltonian U n) n ρ = Scope.trv (T + t • pairHamiltonian U n) (Γ t)) :
    xcEnergy T U n ρ = (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1,
      ∑ i, ∑ j, U.weight i j * (pairOccupation n (Γ t) i j - ρ i * ρ j) := by
  let W := pairHamiltonian U n
  have hW : W.IsSymm := isSymm_pairHamiltonian U n
  obtain ⟨K, hK⟩ := exists_lipschitzWith_lieb_coupling hT hW n hρ
  have hInt : IntervalIntegrable (fun t => Scope.trv W (Γ t)) volume 0 1 :=
    (hK.lipschitzOnWith.absolutelyContinuousOnInterval.intervalIntegrable_deriv).congr_ae
      (trv_ae_eq_deriv_lieb_coupling hT hW n hρ Γ hmin).symm
  calc
    xcEnergy T U n ρ = ∫ t in (0 : ℝ)..1, Scope.trv W (Γ t) - hartreeEnergy U ρ := by
      rw [intervalIntegral.integral_sub hInt intervalIntegrable_const,
        integral_trv_lieb_coupling hT hW n hρ Γ hmin]
      simp [xcEnergy, W]
    _ = ∫ t in (0 : ℝ)..1, (1 / 2 : ℝ) *
        ∑ i, ∑ j, U.weight i j * (pairOccupation n (Γ t) i j - ρ i * ρ j) := by
      apply intervalIntegral.integral_congr
      intro t _
      simp only [W, trv_pairHamiltonian, hartreeEnergy, mul_sub, Finset.sum_sub_distrib]
    _ = _ := intervalIntegral.integral_const_mul _ _

end DFT.Lattice.KohnSham
