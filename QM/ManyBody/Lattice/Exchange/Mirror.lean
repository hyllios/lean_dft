/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Lattice.Exchange.Reflection

/-!
# Mirrored half-filled vectors and site charges

Staggered conjugation is unitary. At half filling it leaves the
eigenvalue unchanged. Pairing an eigenstate with its image yields
unit site charge without a simplicity hypothesis.

## Main results

* `mirror_eigen` preserves the half-filled eigenspace.
* `mirror_average` computes the site density of the equal mixture.
-/

namespace QM.ManyBody.Exchange

noncomputable section
open Matrix Finset
open scoped InnerProductSpace

variable {M : ℕ}

abbrev mirror (A : Finset (Fin M)) := toFockCLM (flip A)ᴴ

def density (p : State M) (i : Fin M) := (⟪p,toFockCLM (charge i) p⟫_ℂ).re

variable {A : Finset (Fin M)} {t : Bonds M} {p : State M} {E U : ℝ}

lemma mirror_form (A : Finset (Fin M)) (p : State M) (X : Op M) :
    ⟪mirror A p,toFockCLM X (mirror A p)⟫_ℂ =
      ⟪p,toFockCLM (flip A * X * (flip A)ᴴ) p⟫_ℂ := by
  rw [Matrix.mul_assoc,apply_prod,apply_prod,inner_toFockCLM_conjTranspose (flip A)]

lemma mirror_norm (A : Finset (Fin M)) (p : State M) : ‖mirror A p‖ = ‖p‖ := by
  have he := mirror_form A p 1
  rw [Matrix.mul_one,unit_right,map_one,_root_.one_apply_eq_self,
    _root_.one_apply_eq_self] at he
  have hh := congrArg Complex.re he
  rw [inner_self_re_eq_norm_sq,inner_self_re_eq_norm_sq] at hh
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hh

lemma mirror_move (A : Finset (Fin M)) (p : State M) (X : Op M) :
    toFockCLM X (mirror A p) = mirror A (toFockCLM (flip A * X * (flip A)ᴴ) p) := by
  unfold mirror
  rw [← apply_prod,← apply_prod,← Matrix.mul_assoc,← Matrix.mul_assoc,unit_left,one_mul]

lemma mirror_half (A : Finset (Fin M)) (hp : p ∈ Half M) : mirror A p ∈ Half M := by
  have hn : toFockCLM numTot p = (M : ℂ) • p := Module.End.mem_eigenspace_iff.mp hp
  apply Module.End.mem_eigenspace_iff.mpr
  change toFockCLM numTot _ = (M : ℂ) • _
  rw [mirror_move,flip_number,map_sub,map_smul,map_one,_root_.sub_apply,
    _root_.smul_apply,_root_.one_apply_eq_self,hn,add_smul,add_sub_cancel_right,map_smul]

theorem mirror_eigen (ht : t.IsSymm) (ha : Crosses t A)
    (hp : p ∈ eigenspaceOn (hubbardHam t (fun _ => U)) (Half M) E) :
    mirror A p ∈ eigenspaceOn (hubbardHam t (fun _ => U)) (Half M) E := by
  have hn : toFockCLM numTot p = (M : ℂ) • p := Module.End.mem_eigenspace_iff.mp hp.1
  have he : toFockCLM (hubbardHam t (fun _ => U)) p = (E : ℂ) • p :=
    Module.End.mem_eigenspace_iff.mp hp.2
  refine ⟨mirror_half A hp.1,Module.End.mem_eigenspace_iff.mpr ?_⟩
  change toFockCLM (hubbardHam t (fun _ => U)) (mirror A p) = (E : ℂ) • mirror A p
  rw [mirror_move,flip_hubbard ht ha,map_add,map_smul,map_sub,map_smul,map_one,
    _root_.add_apply,_root_.smul_apply,_root_.sub_apply,_root_.smul_apply,
    _root_.one_apply_eq_self,hn,he,sub_self,smul_zero,add_zero,map_smul]

theorem mirror_average (A : Finset (Fin M)) (hn : ‖p‖ = 1) (i : Fin M) :
    (density p i + density (mirror A p) i)/2 = 1 := by
  rw [density,density,mirror_form,flip_charge,map_sub,map_add,map_one,_root_.sub_apply,
    _root_.add_apply,_root_.one_apply_eq_self,inner_sub_right,inner_add_right,
    Complex.sub_re,Complex.add_re,inner_self_re_eq_norm_sq,hn]
  ring

end

end QM.ManyBody.Exchange
