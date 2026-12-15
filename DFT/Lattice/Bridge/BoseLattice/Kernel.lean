/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import ForMathlib.Analysis.Matrix.DiagonalInverse

/-!
# Positive weight matrix at prescribed hopping

## Main results

* `fixed_hopping` solves the normal coefficient equations bond by bond
  and makes the weight positive definite by a diagonal shift.
-/

namespace DFT.Lattice.Bridge.BoseLattice.Paired

open Matrix Matrix.Spectral
open scoped ComplexConjugate ComplexOrder
noncomputable section

variable {ι : Type*} {T K : Matrix ι ι ℂ} {t : ι → ℝ}

/-- Normal coefficient after reordering the two creator terms. -/
def normal (K : Matrix ι ι ℂ) (t : ι → ℝ) : Matrix ι ι ℂ :=
  Matrix.of fun i j ↦ K i j + (t i : ℂ) * t j * K j i

/-- Inverse before choosing the free diagonal. -/
def raw (T : Matrix ι ι ℂ) (t : ι → ℝ) : Matrix ι ι ℂ :=
  Matrix.of fun i j ↦ (T i j - (t i : ℂ) * t j * T j i) / (1 - ((t i : ℂ) * t j) ^ 2)

lemma raw_hermitian (hT : T.IsHermitian) (t : ι → ℝ) : (raw T t).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, raw, of_apply, Complex.star_def, map_div₀, map_sub,
    map_one, map_mul, map_pow, Complex.conj_ofReal, show conj (T j i) = T i j from hT.apply i j,
    show conj (T i j) = T j i from hT.apply j i, mul_comm (t j : ℂ) (t i)]

lemma raw_normal (T : Matrix ι ι ℂ) (ht : ∀ i, 0 ≤ t i) (hl : ∀ i, t i < 1) :
    normal (raw T t) t = T := by
  ext i j
  have hh : t i * t j < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_right (ht i) (hl j).le) (hl i)
  have hn : (1 : ℂ) - ((t i : ℂ) * t j) ^ 2 ≠ 0 := by
    exact_mod_cast (show (1 : ℝ) - (t i * t j) ^ 2 ≠ 0 by
      nlinarith [mul_nonneg (ht i) (ht j)])
  simp only [normal, raw, of_apply, mul_comm (t j : ℂ) (t i)]
  rw [← mul_div_assoc, ← add_div, div_eq_iff hn]
  ring

variable [DecidableEq ι]

lemma positive_shift [Fintype ι] (hK : K.IsHermitian) :
    ∃ r : ℝ, (K + algebraMap ℝ (Matrix ι ι ℂ) r).PosDef := by
  let r := 1 + ∑ i, |hK.eigenvalues i|
  have hp (i : ι) : 0 < hK.eigenvalues i + r := by
    have hh := Finset.single_le_sum (f := fun j ↦ |hK.eigenvalues j|)
      (fun j _ ↦ abs_nonneg _) (Finset.mem_univ i)
    unfold r
    linarith [neg_le_abs (hK.eigenvalues i)]
  refine ⟨r, ?_⟩
  let f (x : ℝ) := x + r
  have he : cfc f K = K + algebraMap ℝ (Matrix ι ι ℂ) r := by
    rw [show f = (fun x ↦ id x + r) from rfl,
      cfc_add K id (fun _ ↦ r) continuousOn_id continuousOn_const, cfc_id ℝ K hK.isSelfAdjoint,
      cfc_const r K hK.isSelfAdjoint]
  rw [← he]
  have ha := (cfc_predicate f K).isHermitian
  apply ha.posDef_iff_eigenvalues_pos.mpr
  intro i
  have hi : ha.eigenvalues i ∈ spectrum ℝ (cfc f K) :=
    ha.spectrum_real_eq_range_eigenvalues.symm ▸ Set.mem_range_self i
  rw [cfc_map_spectrum f K hK.isSelfAdjoint (by unfold f; fun_prop),
    hK.spectrum_real_eq_range_eigenvalues] at hi
  obtain ⟨_, ⟨j, rfl⟩, h⟩ := hi
  exact h ▸ hp j

/-- The diagonal shift on the weights changes only the real site potentials. -/
theorem fixed_hopping [Finite ι] (hT : T.IsHermitian) (ht : ∀ i, 0 ≤ t i) (hl : ∀ i, t i < 1) :
    ∃ (K : Matrix ι ι ℂ) (v : ι → ℝ), K.PosDef ∧ normal K t = field T v := by
  let := Fintype.ofFinite ι
  obtain ⟨r, hr⟩ := positive_shift (raw_hermitian hT t)
  refine ⟨_, fun i ↦ r * (1 + t i ^ 2), hr, ?_⟩
  ext i j
  have he := congrArg (fun M : Matrix ι ι ℂ ↦ M i j) (raw_normal T ht hl)
  simp only [normal, of_apply] at he
  simp only [normal, field, of_apply, algebraMap_eq_diagonal, Matrix.add_apply,
    Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one,
    Complex.ofReal_pow]
  by_cases h : i = j
  · subst j
    simp only [diagonal_apply_eq]
    change raw T t i i + (r : ℂ) + (t i : ℂ) * t i * (raw T t i i + (r : ℂ)) = _
    linear_combination he
  · simpa [h, Ne.symm h] using he

end
end DFT.Lattice.Bridge.BoseLattice.Paired
