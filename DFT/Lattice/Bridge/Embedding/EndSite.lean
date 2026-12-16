/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Embedding.Chain
import QM.Green.SelfEnergy

/-!
# Resolvent at the end of a four-site chain

A single cofactor column yields the scalar resolvent without
expanding a matrix inverse. The remote bond cancels identically
when the middle bond is cut.

## Main results

* `end_identity` evaluates the local Green function after clearing poles.
* `disconnected` removes the inaccessible remote dimer.
-/

namespace DFT.Lattice.Bridge.Embedding

noncomputable section
open Matrix Real QM.Finite
open scoped InnerProductSpace
open QM.Green

def localG (a b c : ℝ) (z : ℂ) := greenFree (chain a b c) z 0 0
def poly (a b c : ℝ) (z : ℂ) :=
  z^4-((a : ℂ)^2+(b : ℂ)^2+(c : ℂ)^2)*z^2+(a : ℂ)^2*c^2

def column (a b c : ℝ) (z : ℂ) : Fin 4 → ℂ :=
  ![z*(z^2-b^2-c^2), -a*(z^2-c^2), a*b*z, -((a : ℂ)*b*c)]

lemma column_eq (a b c : ℝ) (z : ℂ) :
    (z • 1 - chain a b c) *ᵥ column a b c z = Pi.single 0 (poly a b c z) := by
  funext i
  fin_cases i <;>
    norm_num [chain,column,poly,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,
      Matrix.one_apply,Pi.single_apply] <;> ring

theorem end_identity (a b c : ℝ) {z : ℂ} (hz : 0 < z.im) :
    localG a b c z * poly a b c z = z*(z^2-b^2-c^2) := by
  have hh := hermitian a b c
  have hi := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
    (isUnit_greenFree hh hz))
  rw [inv_greenFree hh hz] at hi
  have he := congrArg (fun x => greenFree (chain a b c) z *ᵥ x) (column_eq a b c z)
  simp only [mulVec_mulVec,hi,Matrix.one_mulVec] at he
  simpa [localG,column,Matrix.mulVec,dotProduct,Pi.single_apply] using
    congrFun he.symm 0

lemma poles_away (a : ℝ) {z : ℂ} (hz : 0 < z.im) : z^2-(a : ℂ)^2 ≠ 0 := by
  rw [sq_sub_sq]
  apply mul_ne_zero <;> intro he <;> have hh := congrArg Complex.im he <;>
    simp at hh <;> linarith

theorem disconnected (a c : ℝ) {z : ℂ} (hz : 0 < z.im) :
    localG a 0 c z = z/(z^2-a^2) := by
  have hh := end_identity a 0 c hz
  rw [eq_div_iff (poles_away a hz)]
  apply mul_right_cancel₀ (poles_away c hz)
  rw [show poly a 0 c z = (z^2-a^2)*(z^2-c^2) by simp [poly]; ring] at hh
  simpa [mul_assoc] using hh

end

end DFT.Lattice.Bridge.Embedding
