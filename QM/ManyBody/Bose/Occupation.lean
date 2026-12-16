/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.ManyBody.Bose.JointVacuum

/-!
# Occupation expectations in a simultaneous squeezed vacuum

## Main results

* `Vacuum.occupation_sum` sums the actual Fock probabilities over configurations.
-/

noncomputable section

namespace QM.ManyBody.BoseMode.Squeezing

open Filter Topology Real
open scoped InnerProductSpace ComplexConjugate

variable {ι : Type} {t : ι → ℝ} {κ : ℝ}

abbrev Fibre (i : ι) := {m : Config ι // m i = 0}

def splitMode (i : ι) : Fibre i × ℕ ≃ Config ι where
  toFun p := Finsupp.single i p.2 + p.1.val
  invFun m := (⟨m.erase i, by simp⟩, m i)
  left_inv := by
    rintro ⟨⟨m, h⟩, n⟩
    simp [Finsupp.erase_add, h]
  right_inv m := Finsupp.single_add_erase i m

variable {ψ : Config ι → ℂ} {i : ι}

def mass (ψ : Config ι → ℂ) (i : ι) (m : Fibre i) :=
  ∑' n, ‖ψ (splitMode i (m, n))‖ ^ 2

lemma UnitState.mass_sum (h : UnitState ψ) (i : ι) : HasSum (mass ψ i) 1 := by
  have hs := (splitMode i).hasSum_iff.mpr (show HasSum _ _ from h)
  exact hs.prod_fiberwise fun m ↦ (hs.summable.prod_factor m).hasSum

lemma mass_eq {m : Fibre i} {x : Ladder} (hx : ∀ n, x n = ψ (splitMode i (m, n))) :
    mass ψ i m = ‖x‖ ^ 2 := by
  unfold mass
  simp_rw [← hx]
  exact (Actions.norm_sum x).tsum_eq

def occupation (s : ℝ) := s ^ 2 / (1 - s ^ 2)

theorem Vacuum.occupation_sum (h : Vacuum t ψ) (i : ι) (ht : 0 ≤ t i) (hl : t i < 1) :
    HasSum (fun m ↦ (m i : ℝ) * ‖ψ m‖ ^ 2) (occupation (t i)) := by
  let f := fun p : Fibre i × ℕ ↦ ((splitMode i p) i : ℝ) * ‖ψ (splitMode i p)‖ ^ 2
  have hf (m : Fibre i) : HasSum (fun n ↦ f (m, n)) (occupation (t i) * mass ψ i m) := by
    obtain ⟨x,z,hx,ha⟩ := h.1 i m.val m.property
    have he := ha.norm_identity
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht, mul_pow] at he
    have hp : 0 < 1 - t i ^ 2 := by nlinarith
    have hy : occupation (t i) * mass ψ i m = ‖(t i : ℂ) • z‖ ^ 2 := by
      rw [mass_eq (x := x) hx, norm_smul, Complex.norm_real, Real.norm_of_nonneg ht,
        mul_pow, Squeezing.occupation, div_mul_eq_mul_div, div_eq_iff hp.ne']
      linear_combination -(t i ^ 2) * he
    rw [hy]
    refine ha.particles.congr_fun fun n ↦ ?_
    simp [f, splitMode, hx, m.property]
  have hg := (h.2.mass_sum i).mul_left (occupation (t i))
  rw [mul_one] at hg
  have hs : Summable f := (summable_prod_of_nonneg (fun p ↦ by unfold f; positivity)).mpr
    ⟨fun m ↦ (hf m).summable, hg.summable.congr fun m ↦ (hf m).tsum_eq.symm⟩
  apply (splitMode i).hasSum_iff.mp
  exact (hs.hasSum.prod_fiberwise hf).unique hg ▸ hs.hasSum

end QM.ManyBody.BoseMode.Squeezing
