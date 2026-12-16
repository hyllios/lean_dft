/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.RDM
import QM.ManyBody.Lattice.Exchange.Hopping

/-!
# The maximum coherence of two distinct modes

Particle and hole Cauchy inequalities together give the sharp
factor one half without assuming a fixed particle number.

## Main results

* `coherence` bounds an off-diagonal entry of the one-body matrix.
* `two_spins` bounds a spin-summed transfer.
-/

namespace QM.ManyBody.Lattice.Boundary

noncomputable section
open Matrix Real QM.ManyBody.Exchange
open scoped InnerProductSpace

variable {M : ℕ}

lemma car (p : Fock M) (i j : Fin M) :
    inner ℂ (creOp j p) (creOp i p) + rdm1 p i j =
      if j = i then inner ℂ p p else 0 := by
  rw [← inner_annOp,rdm1,← inner_add_right]
  have h := DFunLike.congr_fun (annOp_mul_creOp_add j i) p
  change annOp j (creOp i p) + creOp i (annOp j p) = _ at h
  rw [h]
  split <;> simp

lemma particle_hole (p : Fock M) (i : Fin M) :
    ‖creOp i p‖^2 + ‖annOp i p‖^2 = ‖p‖^2 := by
  have h := car p i i
  rw [ite_eq_left rfl,rdm1,inner_creOp i p] at h
  have hs (x : Fock M) : (inner ℂ x x).re = ‖x‖^2 := (norm_sq_eq_re_inner (𝕜 := ℂ) x).symm
  simpa only [Complex.add_re,hs] using congrArg Complex.re h

lemma inner_bound (x y : Fock M) :
    2*‖inner ℂ x y‖ ≤ ‖x‖^2+‖y‖^2 := by
  nlinarith [norm_inner_le_norm x y (𝕜 := ℂ),sq_nonneg (‖x‖-‖y‖)]

theorem coherence (p : Fock M) {i j : Fin M} (h : i ≠ j) :
    ‖rdm1 p i j‖ ≤ ‖p‖^2/2 := by
  have hh := car p i j
  rw [ite_eq_right h.symm] at hh
  have hp := inner_bound (annOp i p) (annOp j p)
  rw [← inner_creOp] at hp
  have hc := inner_bound (creOp j p) (creOp i p)
  rw [eq_neg_of_add_eq_zero_left hh,norm_neg] at hc
  change 2*‖rdm1 p i j‖ ≤ _ at hp
  linarith [particle_hole p i,particle_hole p j]

theorem two_spins (p : State M) {i j : Fin M} (h : i ≠ j) :
    ‖inner ℂ p (toFockCLM (transfer i j) p)‖ ≤ ‖p‖^2 := by
  have hu : upM i ≠ upM j := by simpa [upM] using h
  have hd : dnM i ≠ dnM j := by simpa [dnM] using h
  rw [transfer,map_add,_root_.add_apply,inner_add_right,map_mul,map_mul]
  change ‖rdm1 p (upM i) (upM j) + rdm1 p (dnM i) (dnM j)‖ ≤ _
  exact (norm_add_le _ _).trans (by linarith [coherence p hu,coherence p hd])

end

end QM.ManyBody.Lattice.Boundary
