/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Lattice.Boundary.Coherence
import QM.ManyBody.Lattice.Exchange.Cost

/-!
# Changing boundary bonds at fixed interaction

The only input on the common bulk is a ground energy on
the same subspace before and after the perturbation.

## Main results

* `ground_shift` bounds a change by a uniform form bound.
* `closing` controls the change by the absolute bond strengths.
-/

namespace QM.ManyBody.Lattice.Boundary

noncomputable section
open Matrix Real QM.ManyBody.Exchange
open scoped InnerProductSpace

variable {M : ℕ}

def expect (X : Op M) (p : State M) := inner ℂ p (act p X)

lemma test_energy {H : Op M} {p : State M} {E : ℝ}
    (h : toFockCLM H p = (E : ℂ) • p) :
    (expect H p).re = E*‖p‖^2 := by
  rw [expect,act_eq,h,inner_smul_right,inner_self_eq_norm_sq_to_K]
  simp [← Complex.ofReal_pow]

lemma ground_shift {H B : Op M} {E F C : ℝ} {S : Submodule ℂ (State M)}
    (he : IsGroundEnergyOn H S E) (hf : IsGroundEnergyOn (H + B) S F)
    (hb : ∀ p : State M, ‖expect B p‖ ≤ C*‖p‖^2) :
    |F-E| ≤ C := by
  have add (p : State M) : (expect (H+B) p).re = (expect H p).re + (expect B p).re := by
    rw [expect,map_add,inner_add_right,Complex.add_re]; rfl
  apply abs_le.mpr
  constructor
  · obtain ⟨p,hp,hn,hh⟩ := hf.2
    have hu := test_energy hh
    rw [add] at hu
    have hl : E*‖p‖^2 ≤ (expect H p).re := he.1 p hp
    have hc := (abs_le.mp ((Complex.abs_re_le_norm _).trans (hb p))).1
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos (norm_pos_iff.mpr hn))
    linarith
  · obtain ⟨p,hp,hn,hh⟩ := he.2
    have hl : F*‖p‖^2 ≤ (expect (H+B) p).re := hf.1 p hp
    rw [add,test_energy hh] at hl
    have hc := (abs_le.mp ((Complex.abs_re_le_norm _).trans (hb p))).2
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos (norm_pos_iff.mpr hn))
    linarith

variable {ι : Type*} [Fintype ι]

def links (i j : ι → Fin M) (t : ι → ℝ) : Op M :=
  ∑ b, (t b : ℂ) • (transfer (i b) (j b) + transfer (j b) (i b))

lemma form_bound {i j : ι → Fin M} (hd : ∀ b, i b ≠ j b) (t : ι → ℝ) (p : State M) :
    ‖expect (links i j t) p‖ ≤ (2*∑ b, |t b|)*‖p‖^2 := by
  rw [expect,links,map_sum,inner_sum,Finset.mul_sum,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [map_smul,map_add,inner_smul_right,inner_add_right,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  calc
    _ ≤ |t b| * (‖p‖^2+‖p‖^2) := mul_le_mul_of_nonneg_left
      ((norm_add_le _ _).trans (add_le_add (two_spins p (hd b)) (two_spins p (hd b).symm)))
      (abs_nonneg _)
    _ = _ := by ring

theorem closing {H : Op M} {E F : ℝ} {S : Submodule ℂ (State M)}
    {i j : ι → Fin M} {t : ι → ℝ} (hd : ∀ b, i b ≠ j b)
    (he : IsGroundEnergyOn H S E) (hf : IsGroundEnergyOn (H + links i j t) S F) :
    |F-E| ≤ 2*∑ b, |t b| :=
  ground_shift he hf (form_bound hd t)

end

end QM.ManyBody.Lattice.Boundary
