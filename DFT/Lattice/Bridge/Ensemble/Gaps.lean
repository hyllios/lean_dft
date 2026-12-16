/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Ensemble.Parity
import DFT.Lattice.Bridge.Ensemble.Sectors
import DFT.Lattice.Bridge.Ensemble.Search

/-!
# Comparing neutral and charge gaps at the same density

Single and double singlet excitations use the fixed-number search.
Equal populations above and below half filling instead probe the
fundamental gap. We keep the singlet restriction on the neutral side.

## Main results

* `Dimer.centred_minimum` and `Dimer.singlet_minimum` fix both site densities.
* `Dimer.gap_slopes` differentiates the three energies.
* `Dimer.discontinuities` compares the corrections to the free gaps.
-/

namespace DFT.Lattice.Bridge.Ensemble
namespace Dimer

noncomputable section
open Real QM.ManyBody QM.Green QM.Green.Dimer HubbardDimer HubbardDimer.Response

attribute [local irreducible] dimerH

def centred (t U η : ℝ) :=
  η * (-t) + (1-2*η) * E0 t U + η * (U-t)

def energyN (t U : ℝ) (ψ : Fock 4) :=
  (inner ℂ ψ (toFockCLM (dimerH t U) ψ)).re

def centredFibre (t U η : ℝ) : Set ℝ :=
  {z | ∃ l m r : Fock 4, IsNState 1 l ∧ IsNState 2 m ∧ IsNState 3 r ∧
    (∀ i, η * siteNumber l i + (1-2*η) * siteNumber m i + η * siteNumber r i = 1) ∧
    η * energyN t U l + (1-2*η) * energyN t U m + η * energyN t U r = z}

variable {t U η p q : ℝ}

private lemma attained {N : ℕ} {ψ : Fock 4} {e : ℝ}
    (h : IsNGround (dimerH t U) N ψ e) : energyN t U ψ = e := by
  rw [energyN, h.2.1, inner_smul_right, inner_self_eq_norm_sq_to_K, h.1.1]
  simp

theorem centred_minimum (ht : 0 < t) (U : ℝ) (hη : η ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    IsLeast (centredFibre t U η) (centred t U η) := by
  obtain ⟨hl,hm,hr⟩ := sectors ht U
  constructor
  · exact ⟨_,_,_,hl.1,hm.1,hr.1,centred_density ht U η,by
      rw [attained hl, attained hm, attained hr, centred]⟩
  · rintro _ ⟨l,m,r,h₁,h₂,h₃,_,rfl⟩
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hl.2.2 _ h₁) hη.1)
      (mul_le_mul_of_nonneg_left (hm.2.2 _ h₂) (by linarith [hη.2] : 0 ≤ 1-2*η)))
      (mul_le_mul_of_nonneg_left (hr.2.2 _ h₃) hη.1)

theorem singlet_minimum (ht : 0 < t) (U : ℝ) (h : Allowed p q) :
    IsLeast (fibre (symH t U) (weights h) 0) (neutral t U p q) := by
  refine ⟨⟨symBasis ht U, neutral_density ht U _,neutral_optimal ht U h⟩,?_⟩
  rintro _ ⟨φ,_,rfl⟩
  exact (neutral_minimum ht U h).2 ⟨φ,rfl⟩

theorem gap_slopes (t U p q η : ℝ) :
    HasDerivAt (centred t U) (cH t U - 2*t) η ∧
    HasDerivAt (fun z => neutral t U z q) ((U+cH t U)/2) p ∧
    HasDerivAt (neutral t U p) (cH t U) q := by
  refine ⟨?_,?_,?_⟩
  · have hx := hasDerivAt_id' η
    apply (((hx.mul_const (-t)).add (((hx.const_mul 2).const_sub 1).mul_const (E0 t U))).add
      (hx.mul_const (U-t))).congr_deriv
    unfold E0
    ring
  · apply ((((hasDerivAt_id' p).mul_const ((U+cH t U)/2)).const_add (E0 t U)).add_const
      (q*cH t U)).congr_deriv
    ring
  · apply (((hasDerivAt_id' q).mul_const (cH t U)).const_add
      (E0 t U + p*((U+cH t U)/2))).congr_deriv
    ring

theorem discontinuities (ht : 0 < t) (hU : 0 < U) :
    let charged := (cH t U - 2*t) - (cH t 0 - 2*t)
    let single := (U+cH t U)/2 - (0+cH t 0)/2
    let double := cH t U - cH t 0
    0 < charged ∧ charged = cH t U - 4*t ∧ charged = double ∧ charged < single := by
  have he := cH_sq (t := t) (U := U)
  have hn := cH_nonneg (t := t) (U := U)
  have hl : 4*t < cH t U := by nlinarith
  have hu : cH t U < U + 4*t := by nlinarith
  dsimp only
  rw [free_split ht]
  constructor
  · linarith
  exact ⟨by ring, by ring, by linarith⟩

theorem dark_gap (ht : 0 < t) (U p q : ℝ) :
    line t U 0 2 = 0 ∧ 0 < deriv (neutral t U p) q ∧
      deriv (neutral t U p) q = symE t U 2 - symE t U 0 := by
  rw [(gap_slopes t U p q 0).2.2.deriv]
  refine ⟨dark t U, (abs_nonneg U).trans_lt (abs_lt_cH ht.ne'), ?_⟩
  simp [symE, E0]
  ring

end
end Dimer

end DFT.Lattice.Bridge.Ensemble
