/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Green.HubbardDimer
import DFT.Lattice.Bridge.Ensemble.Symmetric

/-!
# Charged ground sectors of the Hubbard dimer

The Green-function construction already gives the one- and three-particle
lower bounds and eigenvectors. The lowest modes attain the bounds and
give equally populated sites.

## Main results

* `Dimer.sectors` gives all three sector minima with their witnesses.
* `Dimer.centred_density` computes the site density of the centred ensemble.
-/

namespace DFT.Lattice.Bridge.Ensemble
namespace Dimer

noncomputable section
open Real Matrix QM.ManyBody QM.Green QM.Green.Dimer HubbardDimer

attribute [local irreducible] dimerH

variable {t U : ℝ}

lemma hole_state : IsNState 1 (chi rD 0) := by
  refine isNState_of_support ((orthonormal_chi rD_rel).1 0) fun s hs => ?_
  change chiVec rD 0 s = 0
  have e : ∀ u : Finset (Fin 4), u.card = 1 → s ≠ u := fun u hu h => hs (h ▸ hu)
  simp [chiVec, cfg, Pi.single_apply, e {0} rfl, e {2} rfl]

lemma particle_state : IsNState 3 (phi rD 0) := by
  refine isNState_of_support ((orthonormal_phi rD_rel).1 0) fun s hs => ?_
  change phiVec rD 0 s = 0
  have e : ∀ u : Finset (Fin 4), u.card = 3 → s ≠ u := fun u hu h => hs (h ▸ hu)
  simp [phiVec, cfg, Pi.single_apply, e {0,1,2} rfl, e {0,2,3} rfl]

theorem sectors (ht : 0 < t) (U : ℝ) :
    IsNGround (dimerH t U) 1 (chi rD 0) (-t) ∧
    IsNGround (dimerH t U) 2 (psi0 (aD t U) (bD t U)) (E0 t U) ∧
    IsNGround (dimerH t U) 3 (phi rD 0) (U-t) := by
  refine ⟨⟨hole_state,dimerH_chi 0,?_⟩,isNGround_hubbardDimer ht.ne',
    ⟨particle_state,dimerH_phi 0,?_⟩⟩
  · intro Φ hΦ
    simpa only [abs_of_pos ht] using le_one_particle (t := t) (U := U) Φ hΦ
  · intro Φ hΦ
    simpa only [abs_of_pos ht] using le_three_particle (t := t) (U := U) Φ hΦ

def count (i : Fin 2) (s : Finset (Fin 4)) : ℝ :=
  if i = 0 then (if 0 ∈ s then 1 else 0) + (if 1 ∈ s then 1 else 0)
  else (if 2 ∈ s then 1 else 0) + (if 3 ∈ s then 1 else 0)

def siteNumber (v : Fock 4) (i : Fin 2) := ∑ s, count i s * Complex.normSq (v s)

lemma site_hole (i : Fin 2) : siteNumber (chi rD 0) i = 1 / 2 := by
  have hr := rD_rel
  unfold siteNumber
  rw [← Finset.sum_subset (Finset.subset_univ ({ {0}, {2} } : Finset (Finset (Fin 4))))]
  · fin_cases i <;>
      norm_num [count, chi, chiVec, cfg,
        Pi.single_apply, Complex.normSq_ofReal] <;>
      nlinarith
  · intro s _ hs
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
    simp [chi, chiVec, cfg, hs.1, hs.2]

lemma site_particle (i : Fin 2) : siteNumber (phi rD 0) i = 3 / 2 := by
  have hr := rD_rel
  unfold siteNumber
  rw [← Finset.sum_subset
    (Finset.subset_univ ({ {0,1,2}, {0,2,3} } : Finset (Finset (Fin 4))))]
  · rw [Finset.sum_insert (by decide), Finset.sum_singleton]
    fin_cases i <;>
      simp (config := {decide := true}) [count, phi, phiVec, cfg,
        Complex.normSq_ofReal] <;>
      nlinarith
  · intro s _ hs
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
    simp [phi, phiVec, cfg, hs.1, hs.2]

lemma site_pair (ht : 0 < t) (U : ℝ) (i : Fin 2) :
    siteNumber (psi0 (aD t U) (bD t U)) i = 1 := by
  have hr := two_norm (U := U) ht.ne'
  unfold siteNumber
  rw [← Finset.sum_subset
    (Finset.subset_univ ({ {0,1}, {2,3}, {0,3}, {1,2} } : Finset (Finset (Fin 4))))]
  · rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    fin_cases i <;>
      simp (config := {decide := true}) [count, psi0, singlet, cfg,
        Complex.normSq_ofReal] <;>
      nlinarith
  · intro s _ hs
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
    simp [psi0, singlet, cfg, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2]

theorem centred_density (ht : 0 < t) (U η : ℝ) (i : Fin 2) :
    η * siteNumber (chi rD 0) i + (1-2*η) * siteNumber (psi0 (aD t U) (bD t U)) i +
      η * siteNumber (phi rD 0) i = 1 := by
  rw [site_pair ht, site_hole, site_particle]
  ring

end
end Dimer

end DFT.Lattice.Bridge.Ensemble
