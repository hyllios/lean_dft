/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Current.Branches
import DFT.Lattice.Bridge.Current.Bonds

/-!
# Equal nonzero currents and different fluxes

The ground orbital is identical in a common basis. Even its
bare one-body matrix fails to distinguish the two fields.

## Main results

* `same_data` checks the two ground rays and all physical data.
* `different_fields` distinguishes the scalar and loop fields.
-/

namespace DFT.Lattice.Bridge.Current

noncomputable section
open Matrix
open scoped ComplexConjugate

namespace Triangle

variable {a b c j : ℝ}

open Real

def uniform : Fin 3 → ℂ := fun _ => ↑(√(1 / 3 : ℝ))

def model (a : ℝ) : Mat := (3 : ℂ) • kernel a 3 3 1

lemma normalized : ∑ i, ‖uniform i‖ ^ 2 = 1 := by
  simp only [uniform, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 3)]
  norm_num

lemma reduction (a : ℝ) : weighted (model a) uniform = kernel a 3 3 1 := by
  have hh : (↑(√(1 / 3 : ℝ)) : ℂ) ^ 2 = 1 / 3 := by
    rw [← Complex.ofReal_pow, sq_sqrt (by norm_num)]
    norm_num
  ext i l
  simp only [weighted, model, uniform, Complex.conj_ofReal, Matrix.smul_apply, smul_eq_mul]
  linear_combination 3 * kernel a 3 3 1 i l * hh

lemma ground (h : a = 1 ∨ a = -1) : Simple (model a) uniform := by
  have hu (i) : uniform i ≠ 0 := by
    unfold uniform
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 1 / 3)).ne'
  rw [simple_iff hu, reduction, simple_kernel, determinant]
  rcases h with rfl|rfl <;> norm_num

lemma link_norm (a j : ℝ) : ‖link (-a) j‖ = ‖link a j‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp [link, Complex.sq_norm, Complex.normSq_apply]

theorem same_data :
    Simple (model 1) uniform ∧ Simple (model (-1)) uniform ∧
    (∀ i l, i ≠ l → ‖model 1 i l‖ = ‖model (-1) i l‖) ∧
    (∀ i l, current (model 1) uniform i l = current (model (-1)) uniform i l) ∧
    current (model 1) uniform 1 0 = 2 ∧ current (model 1) uniform 2 1 = 2 ∧
    current (model 1) uniform 0 2 = 2 := by
  refine ⟨ground (.inl rfl), ground (.inr rfl), ?_, ?_, ?_, ?_, ?_⟩
  · intro i l h
    fin_cases i <;> fin_cases l <;>
      first | exact (h rfl).elim | simp [model,kernel,link_norm]
  · intro i l
    simp only [current, reduction]
    fin_cases i <;> fin_cases l <;> norm_num [kernel,link]
  all_goals norm_num [current,reduction,kernel,link]

def loop (H : Mat) := H 0 1 * H 1 2 * H 2 0

lemma loop_invariant {H G : Mat} (h : Gauged H G) : loop G = loop H := by
  obtain ⟨z,hz,he⟩ := h
  have hu (i) : z i * conj (z i) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow, Complex.ofReal_one]
  rw [loop, he, he, he]
  calc
    _ = loop H * (z 0 * conj (z 0)) * (z 1 * conj (z 1)) * (z 2 * conj (z 2)) := by
      unfold loop
      ring
    _ = _ := by rw [hu, hu, hu, mul_one, mul_one, mul_one]

theorem different_fields :
    (¬ ∃ d : ℝ, ∀ i, model 1 i i = model (-1) i i + ↑d) ∧
    loop (model 1) ≠ loop (model (-1)) ∧ ¬ Gauged (model 1) (model (-1)) := by
  have hn : loop (model 1) ≠ loop (model (-1)) := by
    intro he
    have hh := congrArg Complex.re he
    norm_num [loop, model, kernel, link, Complex.mul_re, Complex.mul_im] at hh
  refine ⟨?_, hn, fun h => hn (loop_invariant h).symm⟩
  rintro ⟨d,h⟩
  have h₀ := congrArg Complex.re (h 0)
  have h₂ := congrArg Complex.re (h 2)
  norm_num [model,kernel,Complex.mul_re] at h₀ h₂
  linarith

end Triangle

end

end DFT.Lattice.Bridge.Current
