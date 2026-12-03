/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.ManyBody.Klyachko.BorlandDennisPairing
import QM.ManyBody.OccupationTail
import QM.ManyBody.SeparatedConfigurations

/-!
# Borland–Dennis constraints for pure three-fermion states

## Main results

* `borlandDennis_necessary` gives all three pair equalities and the occupation inequality.
* `borlandDennis_inequality` bounds the fourth largest natural occupation by the sum of the
  two smallest for an arbitrary pure three-fermion state in six modes.
* `exists_rdm1_of_borlandDennis` realizes admissible ordered occupation numbers by a pure
  three-fermion state on six modes. Its four configurations differ pairwise in two occupied
  orbitals, so their relative phases do not enter the one-body density matrix.
-/

namespace QM.ManyBody

open Matrix

/-- The determinants 123, 145, 246 and 356 in zero-based orbital indices. -/
def borlandDennisConfig : Fin 4 → Finset (Fin 6) :=
  ![{0, 1, 2}, {0, 3, 4}, {1, 3, 5}, {2, 4, 5}]

/-- Sufficiency of the Borland–Dennis constraints, including zero and degenerate occupations. -/
theorem exists_rdm1_of_borlandDennis (occ : Fin 6 → ℝ) (hord : Antitone occ)
    (h₀ : 0 ≤ occ 5) (_h₁ : occ 0 ≤ 1) (h16 : occ 0 + occ 5 = 1)
    (h25 : occ 1 + occ 4 = 1) (h34 : occ 2 + occ 3 = 1) (hBD : occ 3 ≤ occ 4 + occ 5) :
    ∃ Ψ : Fock 6, IsNState 3 Ψ ∧ rdm1 Ψ = diagonal (fun i => (occ i : ℂ)) ∧
      ∀ s ∉ Set.range borlandDennisConfig, Ψ s = 0 := by
  let u := occ 3
  let v := occ 4
  let w := occ 5
  let p : Fin 4 → ℝ := ![1 - (u + v + w) / 2, (u + v - w) / 2,
    (u + w - v) / 2, (v + w - u) / 2]
  have huv : v ≤ u := hord (by decide : (3 : Fin 6) ≤ 4)
  have hvw : w ≤ v := hord (by decide : (4 : Fin 6) ≤ 5)
  have hu : u ≤ occ 2 := hord (by decide : (2 : Fin 6) ≤ 3)
  have hp (k) : 0 ≤ p k := by
    fin_cases k <;> simp [p, u, v, w] at * <;> linarith
  have hsum : ∑ k, p k = 1 := by simp [p, Fin.sum_univ_succ]; ring
  have hocc (i : Fin 6) :
      ∑ k, p k * (if i ∈ borlandDennisConfig k then (1 : ℝ) else 0) = occ i := by
    fin_cases i <;> norm_num [Fin.sum_univ_succ, p, u, v, w, borlandDennisConfig] <;> linarith
  simpa only [hocc] using exists_rdm1_of_separated_configs borlandDennisConfig (N := 3)
    (by decide) (by decide) p hp hsum

/-- The nontrivial Borland–Dennis inequality in an ordered natural-orbital basis. -/
theorem borlandDennis_inequality_of_diagonal {Ψ : Fock 6} (hΨ : IsNState 3 Ψ)
    {n : Fin 6 → ℝ} (hd : rdm1 Ψ = diagonal fun i => (n i : ℂ)) (hn : Antitone n) :
    n 3 ≤ n 4 + n 5 := by
  let S : Finset (Fin 6) := {0, 1, 2, 3}
  have hc : Sᶜ = {4, 5} := by decide
  have h := occupation_le_sum_compl hΨ hd S (by decide)
    (l := n 3) (fun i hi => hn ((by decide : ∀ j ∈ S, j ≤ 3) i hi))
  simpa [hc] using h

/-- For every pure three-fermion state in six orbitals, the fourth largest natural occupation
is at most the sum of the fifth and sixth, counting eigenvalues with multiplicity. -/
theorem borlandDennis_inequality {Ψ : Fock 6} (hΨ : IsNState 3 Ψ) :
    let n := (rdm1_isHermitian Ψ).eigenvalues₀
    n 3 ≤ n 4 + n 5 := by
  obtain ⟨u, hu, hd⟩ := exists_sorted_natural_orbitals Ψ
  exact borlandDennis_inequality_of_diagonal (hΨ.modeRotOp hu) hd
    (fun _ _ hij => (rdm1_isHermitian Ψ).eigenvalues₀_antitone hij)

/-- Necessity of all Borland–Dennis occupation constraints for pure three-fermion states.
The eigenvalues are ordered decreasingly and counted with multiplicity. -/
theorem borlandDennis_necessary {Ψ : Fock 6} (hΨ : IsNState 3 Ψ) :
    let n := (rdm1_isHermitian Ψ).eigenvalues₀
    (n 0 + n 5 = 1 ∧ n 1 + n 4 = 1 ∧ n 2 + n 3 = 1) ∧ n 3 ≤ n 4 + n 5 :=
  ⟨borlandDennis_pair_equalities hΨ, borlandDennis_inequality hΨ⟩

end QM.ManyBody
