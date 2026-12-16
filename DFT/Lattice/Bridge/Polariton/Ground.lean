/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Polariton.Model
import QM.Finite.GroundState

/-!
# The simple ground state at the first oscillator cutoff

## Main results

* `simple` characterizes all minimizers, including the scalar energy offset.
* `probes` gives the two transition vectors in the original basis.
-/

namespace DFT.Lattice.Bridge.Polariton

noncomputable section
open Matrix Real
open Crossing
open QM.Finite

def ground (d g : ℝ) : Vector4 := ![a g (center d),-b g (center d),0,0]
def model (d g c : ℝ) := vibration d g + c • (1 : Four)

variable {d g : ℝ}

lemma unit_ground (hg : 0 < g) (d : ℝ) : ground d g ⬝ᵥ ground d g = 1 := by
  simp [dotProduct,ground,Fin.sum_univ_succ]
  linarith [(mixing hg (center d)).2.2.1]

lemma in_basis (hg : 0 < g) (d c : ℝ) (x : Vector4) :
    qf (model d g c) (basis d g *ᵥ x) -
      (bottom d g + c) * ((basis d g *ᵥ x) ⬝ᵥ (basis d g *ᵥ x)) =
    P d g*x 1^2 + lo d g*x 2^2 + hi d g*x 3^2 := by
  have hp := (orthogonal hg d).1
  have hdot (v : Vector4) : (basis d g *ᵥ x) ⬝ᵥ (basis d g *ᵥ v) = x ⬝ᵥ v := by
    rw [dotProduct_mulVec,← vecMul_transpose,vecMul_vecMul,hp,vecMul_one]
  rw [model,qf,add_mulVec,smul_mulVec,one_mulVec,dotProduct_add,dotProduct_smul,
    mulVec_mulVec,diagonalize hg,← mulVec_mulVec,hdot,hdot]
  simp [dotProduct,mulVec_diagonal,levels,gaps,Fin.sum_univ_succ]
  ring

lemma ground_column (d g r : ℝ) :
    basis d g *ᵥ ![r,0,0,0] = r • ground d g := by
  ext i
  fin_cases i <;> simp [mulVec,dotProduct,basis,ground,Fin.sum_univ_succ,mul_comm]

theorem simple (hd : 0 < d) (hg : 0 < g) (c : ℝ) (y : Vector4) :
    (bottom d g + c) * (y ⬝ᵥ y) ≤ qf (model d g c) y ∧
    (qf (model d g c) y = (bottom d g + c) * (y ⬝ᵥ y) ↔ ∃ r : ℝ, y = r • ground d g) := by
  obtain ⟨hl,hh⟩ := gap_order hd hg
  have hu := hl.trans hh
  have hp := P_pos hg d
  constructor
  · have h := in_basis hg d c ((basis d g)ᵀ *ᵥ y)
    rw [mulVec_mulVec,(orthogonal hg d).2,one_mulVec] at h
    exact sub_nonneg.mp (h.symm ▸ (by positivity : 0 ≤ P d g*((basis d g)ᵀ *ᵥ y) 1^2 +
      lo d g*((basis d g)ᵀ *ᵥ y) 2^2 + hi d g*((basis d g)ᵀ *ᵥ y) 3^2))
  constructor
  · obtain ⟨x,rfl⟩ : ∃ x, y = basis d g *ᵥ x :=
      ⟨(basis d g)ᵀ *ᵥ y,by rw [mulVec_mulVec,(orthogonal hg d).2,one_mulVec]⟩
    rw [← sub_eq_zero,in_basis hg]
    have hn (i : Fin 4) (a : ℝ) (ha : 0 < a) : 0 ≤ a * x i^2 :=
      mul_nonneg ha.le (sq_nonneg _)
    intro he
    have hz : ∀ i a, 0 < a → a*x i^2 ≤ 0 → x i = 0 := by
      intro i a ha hi
      by_contra hx
      exact hi.not_gt (mul_pos ha (sq_pos_of_ne_zero hx))
    have h1 := hz 1 _ hp (by linarith [hn 2 _ hl,hn 3 _ hu])
    have h2 := hz 2 _ hl (by linarith [hn 1 _ hp,hn 3 _ hu])
    have h3 := hz 3 _ hu (by linarith [hn 1 _ hp,hn 2 _ hl])
    refine ⟨x 0,?_⟩
    rw [← ground_column]
    congr 1
    ext i
    fin_cases i <;> simp [h1,h2,h3]
  rintro ⟨r,rfl⟩
  rw [← ground_column,← sub_eq_zero,in_basis hg]
  simp

theorem probes (d g : ℝ) :
    charge *ᵥ ground d g = ![0,0,a g (center d),-b g (center d)] ∧
    position *ᵥ ground d g = ![0,0,-b g (center d),a g (center d)] := by
  constructor <;> ext i <;> fin_cases i <;>
    simp [charge,position,ground,mulVec,dotProduct,Fin.sum_univ_succ]

end
end DFT.Lattice.Bridge.Polariton
