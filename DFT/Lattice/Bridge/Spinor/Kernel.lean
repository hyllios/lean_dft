/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Current.Reduction
import Mathlib.Analysis.Matrix.PosDef

/-!
# Kernel criterion for a simple ground ray at zero energy

When both sites carry charge, a zero-energy simple ground state
forces strict positivity of either site block.

## Main results

* `simple_kernel` characterizes simplicity in terms of the null space.
* `left_pos` tests vectors supported on the first site.
-/

namespace DFT.Lattice.Bridge.Spinor

noncomputable section
open Matrix Current
open scoped ComplexConjugate ComplexOrder

variable {ι : Type*} [Fintype ι]

variable {A B T : Matrix ι ι ℂ} {x y : ι → ℂ}

theorem simple_kernel : Simple A x ↔ A.PosSemidef ∧ A *ᵥ x = 0 ∧
    ∀ v, A *ᵥ v = 0 → ∃ z : ℂ, v = z • x := by
  constructor
  · rintro ⟨ha,hx,h⟩
    refine ⟨.of_dotProduct_mulVec_nonneg ha (fun v => ?_),hx,fun v hv => ?_⟩
    · by_cases hv : ∃ z : ℂ, v = z • x
      · obtain ⟨z,rfl⟩ := hv
        simp [mulVec_smul,hx]
      have he := ha.star_dotProduct_mulVec_comm v v
      have hi := congrArg Complex.im he
      simp only [Complex.star_def, Complex.conj_im] at hi
      exact Complex.nonneg_iff.mpr ⟨(h v hv).le, by linarith⟩
    by_contra hn
    have hh := h v hn
    simp [form, hv] at hh
  rintro ⟨ha,hx,h⟩
  refine ⟨ha.isHermitian,hx,fun v hv => (Complex.pos_iff.mp ?_).1⟩
  exact lt_of_le_of_ne' (ha.dotProduct_mulVec_nonneg v)
    (fun he => hv (h v (ha.dotProduct_mulVec_zero_iff.mp he)))

def ham (A B T : Matrix ι ι ℂ) := fromBlocks A (-T) (-T)ᴴ B

omit [Fintype ι] in
lemma pair_eq {u v : ι → ℂ} {z : ℂ} :
    Sum.elim u v = z • Sum.elim x y ↔ u = z • x ∧ v = z • y := by
  constructor
  · intro h
    exact ⟨funext (fun i => congrFun h (.inl i)),funext (fun i => congrFun h (.inr i))⟩
  rintro ⟨rfl,rfl⟩
  funext i
  cases i <;> rfl

theorem left_pos (hy : y ≠ 0) (h : Simple (ham A B T) (Sum.elim x y)) :
    A.PosDef := by
  have hh : A.IsHermitian := h.1.submatrix Sum.inl
  apply PosDef.of_dotProduct_mulVec_pos hh
  intro u hu
  have hn : ¬ ∃ z : ℂ, Sum.elim u (0 : ι → ℂ) = z • Sum.elim x y := by
    rintro ⟨z,hz⟩
    obtain ⟨he,hf⟩ := pair_eq.mp hz
    have : z = 0 := (smul_eq_zero.mp hf.symm).resolve_right hy
    simp [this,hu] at he
  have hp := h.2.2 _ hn
  have he : form (ham A B T) (Sum.elim u 0) = form A u := by
    have hz : (Sum.elim u (0 : ι → ℂ)) ∘ Sum.inr = 0 := rfl
    rw [form, form, ham, fromBlocks_mulVec, hz, mulVec_zero, add_zero]
    simp [dotProduct, Fintype.sum_sum_type]
  rw [he] at hp
  have hi := congrArg Complex.im (hh.star_dotProduct_mulVec_comm u u)
  simp only [Complex.star_def, Complex.conj_im] at hi
  exact Complex.pos_iff.mpr ⟨hp, by linarith⟩

end

end DFT.Lattice.Bridge.Spinor
