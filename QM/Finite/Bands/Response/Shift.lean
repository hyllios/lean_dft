/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Finite.Bands.Response.Mesh
import QM.Finite.Bands.Response.Derivative

/-!
# The longest wave on the closed-shell mesh

The two Boolean indices specify energy sign and direction
along the folded band. The one-step shift crosses two Fermi
points and turns around at the two equal-energy pairs.

## Main results

* `uniform_sum` gives the response to a constant chemical shift.
* `wave_sum` gives the one-step trace per site.
-/

namespace QM.Finite.Bands.Response

noncomputable section
open Matrix Real QM.Finite
open scoped Matrix.Norms.L2Operator

variable {β x y : ℝ}

namespace Metal

variable {n j : ℕ}

abbrev Grid (n : ℕ) := Bool × Bool × Fin (n + 1)

def advance : Grid n → Grid n
  | (s,true,j) => Fin.lastCases (s,false,Fin.last n) (fun k => (s,true,k.succ)) j
  | (s,false,j) => Fin.cases (!s,true,0) (fun k => (s,false,k.castSucc)) j

def retreat : Grid n → Grid n
  | (s,true,j) => Fin.cases (!s,false,0) (fun k => (s,true,k.castSucc)) j
  | (s,false,j) => Fin.lastCases (s,true,Fin.last n) (fun k => (s,false,k.succ)) j

def shift (n : ℕ) : Equiv.Perm (Grid n) where
  toFun := advance
  invFun := retreat
  left_inv := by
    rintro ⟨s,_|_,j⟩
    · cases j using Fin.cases <;> simp [advance,retreat]
    · cases j using Fin.lastCases <;> simp [advance,retreat]
  right_inv := by
    rintro ⟨s,_|_,j⟩
    · cases j using Fin.lastCases <;> simp [advance,retreat]
    · cases j using Fin.cases <;> simp [advance,retreat]

def band (k : Grid n) : ℝ :=
  if k.1 then level n k.2.2.val else -level n k.2.2.val

def response (β : ℝ) (p : Equiv.Perm (Grid n)) :=
  (∑ k, weight β (band k) (band (p k)))/(4*size n)

def diag (n : ℕ) (β : ℝ) (j : ℕ) := slope β (level n j)
def pair (n : ℕ) (β : ℝ) (j : ℕ) := weight β (level n j) (level n (j+1))
def central (n : ℕ) (β : ℝ) := weight β (-level n 0) (level n 0)

def uniform (n : ℕ) (β : ℝ) := (∑ j ∈ Finset.range (n+1), diag n β j)/size n
def wave (n : ℕ) (β : ℝ) :=
  (central n β + 2*(∑ j ∈ Finset.range n, pair n β j) + diag n β n)/(2*size n)

theorem uniform_sum (n : ℕ) (β : ℝ) : response β (Equiv.refl (Grid n)) = uniform n β := by
  simp only [response,Grid,Fintype.sum_prod_type,Fintype.sum_bool,Equiv.refl_apply,
    band,↓reduceIte,weight,even_slope,uniform,diag,Bool.false_eq_true]
  rw [← Fin.sum_univ_eq_sum_range (fun j => slope β (level n j))]
  ring

lemma forward (n : ℕ) (β : ℝ) (s : Bool) :
    (∑ j : Fin (n + 1), weight β (band (s,true,j)) (band (advance (s,true,j)))) =
      (∑ j ∈ Finset.range n, pair n β j) + diag n β n := by
  rw [Fin.sum_univ_castSucc,← Fin.sum_univ_eq_sum_range (pair n β)]
  have he (x : ℝ) : weight β x x = slope β x := by simp [weight]
  cases s <;> simp [advance,band,mirror,pair,diag,he,even_slope]

lemma backward (n : ℕ) (β : ℝ) (s : Bool) :
    (∑ j : Fin (n + 1), weight β (band (s,false,j)) (band (advance (s,false,j)))) =
      central n β + ∑ j ∈ Finset.range n, pair n β j := by
  rw [Fin.sum_univ_succ,← Fin.sum_univ_eq_sum_range (pair n β)]
  have he (x : ℝ) : weight β x (-x) = weight β (-x) x := swap _ _ _
  have hs (j : ℕ) : weight β (level n (j+1)) (level n j) = pair n β j := swap _ _ _
  cases s <;> simp [advance,band,mirror,central,he,hs]

theorem wave_sum (n : ℕ) (β : ℝ) : response β (shift n) = wave n β := by
  have he (k : Grid n) : shift n k = advance k := rfl
  simp only [response,he,Grid,Fintype.sum_prod_type,Fintype.sum_bool,forward,backward,wave]
  ring

end Metal

end

end QM.Finite.Bands.Response
