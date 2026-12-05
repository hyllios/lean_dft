/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Spectral weights and orthogonal compression

## Main results

* `level` lists the energies of a finite Hermitian Hamiltonian in increasing order.
* `compression` restricts the quadratic form to a trial space.
* `energy_sum` and `residual_sum` express the energy and squared residual in the eigenbasis.
-/

namespace QM.Finite.Galerkin

open scoped InnerProductSpace
open Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {H : E →ₗ[ℂ] E}

/-- Eigenvalues in increasing order, indexed from zero and counted with multiplicity. -/
noncomputable def level (hH : H.IsSymmetric) (i : Fin (finrank ℂ E)) : ℝ :=
  hH.eigenvalues rfl i.rev

lemma level_mono (hH : H.IsSymmetric) : Monotone (level hH) :=
  fun _ _ hij => hH.eigenvalues_antitone rfl (Fin.rev_le_rev.mpr hij)

/-- The orthonormal eigenbasis in the same increasing order. -/
noncomputable def eigenbasis (hH : H.IsSymmetric) : OrthonormalBasis (Fin (finrank ℂ E)) ℂ E :=
  (hH.eigenvectorBasis rfl).reindex Fin.revPerm

lemma eigenbasis_apply_H (hH : H.IsSymmetric) (u : E) (i : Fin (finrank ℂ E)) :
    (eigenbasis hH).repr (H u) i = (level hH i : ℂ) * (eigenbasis hH).repr u i := by
  simp only [eigenbasis, OrthonormalBasis.repr_reindex, Fin.revPerm_symm, level]
  exact hH.eigenvectorBasis_apply_self_apply rfl u i.rev

lemma H_eigenbasis (hH : H.IsSymmetric) (i : Fin (finrank ℂ E)) :
    H (eigenbasis hH i) = (level hH i : ℂ) • eigenbasis hH i := by
  simp only [eigenbasis, OrthonormalBasis.reindex_apply, Fin.revPerm_symm, level]
  exact hH.apply_eigenvectorBasis rfl i.rev

/-- Energy expectation (without dividing by the squared norm). -/
noncomputable def energy (H : E →ₗ[ℂ] E) (u : E) : ℝ := (inner ℂ u (H u)).re

lemma mass_sum (hH : H.IsSymmetric) (u : E) :
    ∑ i, ‖(eigenbasis hH).repr u i‖ ^ 2 = ‖u‖ ^ 2 := by
  simp only [OrthonormalBasis.repr_apply_apply]
  exact (eigenbasis hH).sum_sq_norm_inner_right u

lemma energy_sum (hH : H.IsSymmetric) (u : E) :
    energy H u = ∑ i, level hH i * ‖(eigenbasis hH).repr u i‖ ^ 2 := by
  let b := eigenbasis hH
  unfold energy
  rw [← b.sum_inner_mul_inner u (H u), Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← inner_conj_symm u (b i), ← b.repr_apply_apply, ← b.repr_apply_apply,
    eigenbasis_apply_H]
  simp [mul_left_comm, ← mul_assoc, Complex.sq_norm, b, Complex.mul_re, Complex.normSq_apply]
  ring

lemma residual_sum (hH : H.IsSymmetric) (u : E) (μ : ℝ) :
    ‖H u - (μ : ℂ) • u‖ ^ 2 =
      ∑ i, (level hH i - μ) ^ 2 * ‖(eigenbasis hH).repr u i‖ ^ 2 := by
  rw [← mass_sum hH]
  apply Finset.sum_congr rfl
  intro i _
  simp only [map_sub, map_smul, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    eigenbasis_apply_H, ← sub_mul, ← Complex.ofReal_sub, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]

/-- The bottom and top levels allow arbitrary spectral degeneracies. -/
noncomputable def lowest [Nontrivial E] (hH : H.IsSymmetric) : ℝ :=
  level hH ⟨0, Module.finrank_pos⟩

/-- The largest energy on a nonzero space. -/
noncomputable def highest [Nontrivial E] (hH : H.IsSymmetric) : ℝ :=
  level hH (⟨0, Module.finrank_pos⟩ : Fin (finrank ℂ E)).rev

lemma lowest_le_level [Nontrivial E] (hH : H.IsSymmetric) (i : Fin (finrank ℂ E)) :
    lowest hH ≤ level hH i := level_mono hH (Fin.mk_le_mk.mpr (Nat.zero_le _))

lemma level_le_highest [Nontrivial E] (hH : H.IsSymmetric) (i : Fin (finrank ℂ E)) :
    level hH i ≤ highest hH := by
  apply level_mono hH
  change i.val ≤ finrank ℂ E - 1 - 0
  omega

lemma energy_le_of_support (hH : H.IsSymmetric) (u : E) (c : ℝ)
    (hc : ∀ i, (eigenbasis hH).repr u i ≠ 0 → level hH i ≤ c) :
    energy H u ≤ c * ‖u‖ ^ 2 := by
  rw [energy_sum hH, ← mass_sum hH, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : (eigenbasis hH).repr u i = 0
  · simp [hi]
  · exact mul_le_mul_of_nonneg_right (hc i hi) (sq_nonneg _)

lemma le_energy_of_support (hH : H.IsSymmetric) (u : E) (c : ℝ)
    (hc : ∀ i, (eigenbasis hH).repr u i ≠ 0 → c ≤ level hH i) :
    c * ‖u‖ ^ 2 ≤ energy H u := by
  rw [energy_sum hH, ← mass_sum hH, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : (eigenbasis hH).repr u i = 0
  · simp [hi]
  · exact mul_le_mul_of_nonneg_right (hc i hi) (sq_nonneg _)

/-- Galerkin compression by orthogonal projection onto the trial space. -/
noncomputable def compression (H : E →ₗ[ℂ] E) (V : Submodule ℂ E) : V →ₗ[ℂ] V :=
  V.orthogonalProjectionOnto.toLinearMap ∘ₗ H ∘ₗ V.subtype

lemma compression_symmetric (hH : H.IsSymmetric) (V : Submodule ℂ E) :
    (compression H V).IsSymmetric := by
  intro x y
  simpa [compression] using hH (x : E) (y : E)

lemma energy_compression (V : Submodule ℂ E) (v : V) :
    energy (compression H V) v = energy H (v : E) := by
  simp [energy, compression]

/-- The ordered eigenvalues of the trial-space Hamiltonian. -/
noncomputable def ritz (hH : H.IsSymmetric) (V : Submodule ℂ E) :=
  level (compression_symmetric hH V)

end QM.Finite.Galerkin
