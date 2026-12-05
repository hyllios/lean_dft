/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.ManyBody.Klyachko.OneFermionCriterion
import QM.ManyBody.Klyachko.OneHoleCriterion
import QM.ManyBody.Klyachko.ParticleHole
import QM.ManyBody.Klyachko.SevenOrbitalCriterion
import QM.ManyBody.Klyachko.SixOrbitalCriterion

/-!
# Klyachko's criterion through seven orbitals

The sectors with at most two particles or at most two holes are settled in every
dimension. Through seven orbitals the remaining fillings are $(3,6)$, $(3,7)$ and $(4,7)$.
The last is particle–hole dual to $(3,7)$.

## Main results

* `pureFermionCriterion_four_seven` treats four fermions in seven orbitals.
* `pureFermionCriterion_of_le_seven` proves the criterion at every positive filling in
  at most seven orbitals.
-/

namespace QM.ManyBody.Klyachko

open Matrix

/-- All Schubert tests characterize pure one-body spectra of four fermions in seven
orbitals. Particle–hole duality reduces this to three fermions. -/
theorem pureFermionCriterion_four_seven (n : Fin 7 → ℝ) (hn : Antitone n)
    (hb : ∀ i, n i ∈ Set.Icc (0 : ℝ) 1) (hs : ∑ i, n i = 4) :
    (∃ Ψ : Fock 7, IsNState 4 Ψ ∧ rdm1 Ψ = diagonal fun i => (n i : ℂ)) ↔
      SatisfiesKlyachko (by decide : 4 ≤ 7) n := by
  rw [exists_rdm1_particleHole_iff (H := 3) (by norm_num),
    satisfiesKlyachko_particleHole_iff (H := 3) (by norm_num)]
  have hsum : ∑ i : Fin 7, (1 - n i.rev) = 3 := by
    have e : ∑ i : Fin 7, n i.rev = ∑ i, n i :=
      Fintype.sum_equiv Fin.revPerm _ n (fun _ => rfl)
    rw [Finset.sum_sub_distrib, e, hs]
    norm_num
  exact pureFermionCriterion_three_seven _ (fun _ _ hij =>
    sub_le_sub_left (hn (Fin.rev_le_rev.mpr hij)) _)
    (fun i => ⟨sub_nonneg.mpr (hb i.rev).2, by linarith [(hb i.rev).1]⟩) hsum

/-- The generalized Pauli criterion holds at every positive filling in at most seven
orbitals, including degenerate spectra. -/
theorem pureFermionCriterion_of_le_seven {d N : ℕ} (hN : 0 < N) (hNd : N ≤ d) (hd : d ≤ 7)
    (n : Fin d → ℝ) (hn : Antitone n) (hb : ∀ i, n i ∈ Set.Icc (0 : ℝ) 1)
    (hs : ∑ i, n i = N) :
    (∃ Ψ : Fock d, IsNState N Ψ ∧ rdm1 Ψ = diagonal fun i => (n i : ℂ)) ↔
      SatisfiesKlyachko hNd n := by
  have hpos (i : Fin d) : 0 ≤ n i := (hb i).1
  by_cases h1 : N = 1
  · subst h1; exact pureFermionCriterion_one_fermion hNd n hn hpos hs
  by_cases h2 : N = 2
  · subst h2; exact pureFermionCriterion_two_fermions hNd n hn hpos (by exact_mod_cast hs)
  by_cases h0 : N = d
  · subst h0; exact pureFermionCriterion_full (fun i => (hb i).2) hs
  by_cases h3 : N + 1 = d
  · subst h3; exact pureFermionCriterion_one_hole n hn hb hs
  by_cases h4 : N + 2 = d
  · exact pureFermionCriterion_two_holes h4 n hn hb hs
  have cases : (N = 3 ∧ d = 6) ∨ (N = 3 ∧ d = 7) ∨ (N = 4 ∧ d = 7) := by omega
  rcases cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact pureFermionCriterion_three_six n hn hb (by exact_mod_cast hs)
  · exact pureFermionCriterion_three_seven n hn hb (by exact_mod_cast hs)
  · exact pureFermionCriterion_four_seven n hn hb (by exact_mod_cast hs)

end QM.ManyBody.Klyachko
