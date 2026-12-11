/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.Finite.Perturbation
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# London dispersion for two finite fragments

## Main results

* `finite_fragment_london` gives the first-order cancellation and the large-distance
  limit of the actual lowest energy for dipole coupling in a fixed direction.
* `londonCoefficient_pos_iff` characterizes strict attraction by a nonzero transition
  out of the product ground state.
-/

namespace QM.Dispersion

open Matrix Filter Topology
open scoped Kronecker

/-- Fragment data in an orthonormal energy eigenbasis, with vanishing permanent dipole. -/
structure DipoleFragment (ι : Type*) where
  energy : ι → ℝ
  ground : ι
  gap : ∀ i, i ≠ ground → energy ground < energy i
  dipole : Fin 3 → Matrix ι ι ℂ
  hermitian : ∀ k, (dipole k).IsHermitian
  centered : ∀ k, dipole k ground ground = 0

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable (A : DipoleFragment ι) (B : DipoleFragment κ)

/-- A unit separation direction in Cartesian coordinates. -/
abbrev SeparationDirection := {n : Fin 3 → ℝ // ∑ k, n k ^ 2 = 1}

/-- Nonretarded dipole interaction with its distance factor removed, in atomic units. -/
noncomputable def dipoleCoupling (n : SeparationDirection) : Matrix (ι × κ) (ι × κ) ℂ :=
  ∑ k : Fin 3, ∑ l : Fin 3, ((if k = l then 1 else 0) - 3 * n.val k * n.val l) •
    (A.dipole k ⊗ₖ B.dipole l)

/-- Unperturbed energy of an orbital pair. -/
def fragmentPairEnergy (p : ι × κ) := A.energy p.1 + B.energy p.2

/-- The London coefficient is a sum over simultaneous excitations of the two fragments. -/
noncomputable def londonCoefficient (n : SeparationDirection) : ℝ :=
  ∑ i ∈ Finset.univ.erase A.ground, ∑ j ∈ Finset.univ.erase B.ground,
    ‖dipoleCoupling A B n (i, j) (A.ground, B.ground)‖^2 /
      ((A.energy i - A.energy A.ground) + (B.energy j - B.energy B.ground))

variable (n : SeparationDirection)

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
private lemma coupling_hermitian : (dipoleCoupling A B n).IsHermitian := by
  unfold dipoleCoupling
  change _ᴴ = _
  simp [conjTranspose_sum, conjTranspose_kronecker, (A.hermitian _).eq, (B.hermitian _).eq]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
private lemma left_ground (j : κ) :
    dipoleCoupling A B n (A.ground, j) (A.ground, B.ground) = 0 := by
  simp [dipoleCoupling, Matrix.sum_apply, A.centered]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
private lemma right_ground (i : ι) :
    dipoleCoupling A B n (i, B.ground) (A.ground, B.ground) = 0 := by
  simp [dipoleCoupling, Matrix.sum_apply, B.centered]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
private lemma pair_gap (p : ι × κ) (h : p ≠ (A.ground, B.ground)) :
    fragmentPairEnergy A B (A.ground, B.ground) < fragmentPairEnergy A B p := by
  obtain ⟨i, j⟩ := p
  by_cases hi : i = A.ground
  · subst i
    exact add_lt_add_right (B.gap j (by simpa using h)) _
  by_cases hj : j = B.ground
  · subst j; exact add_lt_add_left (A.gap i hi) _
  exact add_lt_add (A.gap i hi) (B.gap j hj)

private lemma sum_erase_of_zero {α : Type*} [DecidableEq α] [Fintype α]
    (g : α → ℝ) (o : α) (h : g o = 0) : ∑ i ∈ Finset.univ.erase o, g i = ∑ i, g i := by
  simp [h]

private lemma coefficient_sum :
    ∑ p ∈ Finset.univ.erase (A.ground, B.ground),
      ‖dipoleCoupling A B n p (A.ground, B.ground)‖^2 /
        (fragmentPairEnergy A B p - fragmentPairEnergy A B (A.ground, B.ground)) =
      londonCoefficient A B n := by
  let f := fun p : ι × κ => ‖dipoleCoupling A B n p (A.ground, B.ground)‖^2 /
    (fragmentPairEnergy A B p - fragmentPairEnergy A B (A.ground, B.ground))
  have hl (j) : f (A.ground, j) = 0 := by simp [f, left_ground]
  have hr (i) : f (i, B.ground) = 0 := by simp [f, right_ground]
  change ∑ p ∈ Finset.univ.erase _, f p = _
  rw [sum_erase_of_zero f (A.ground, B.ground) (hl _), Fintype.sum_prod_type]
  rw [← sum_erase_of_zero (fun i => ∑ j, f (i, j)) A.ground (by simp [hl])]
  apply Finset.sum_congr rfl; intro i _
  rw [← sum_erase_of_zero (fun j => f (i, j)) B.ground (hr i)]
  apply Finset.sum_congr rfl; intro j _
  dsimp [f, fragmentPairEnergy]; congr 1; ring

/-- The coefficient is nonnegative, and is positive precisely when the dipole
interaction applied to the product ground ket is nonzero. -/
theorem londonCoefficient_pos_iff :
    0 ≤ londonCoefficient A B n ∧
      (0 < londonCoefficient A B n ↔
        (dipoleCoupling A B n) *ᵥ Pi.single (A.ground, B.ground) 1 ≠ 0) := by
  let o := (A.ground, B.ground)
  let W := dipoleCoupling A B n
  let f := fun p => ‖W p o‖^2 / (fragmentPairEnergy A B p - fragmentPairEnergy A B o)
  have he : londonCoefficient A B n = ∑ p ∈ Finset.univ.erase o, f p :=
    (coefficient_sum A B n).symm
  have den (p) (hp : p ∈ Finset.univ.erase o) :
      0 < fragmentPairEnergy A B p - fragmentPairEnergy A B o :=
    sub_pos.mpr (pair_gap A B p (Finset.mem_erase.mp hp).1)
  have hf (p) (hp : p ∈ Finset.univ.erase o) : 0 ≤ f p := div_nonneg (sq_nonneg _) (den p hp).le
  have hv : W *ᵥ Pi.single o 1 = fun p => W p o := by
    ext p; simp [mulVec, dotProduct, Pi.single_apply]
  rw [he, hv]
  have nn := Finset.sum_nonneg hf
  refine ⟨nn, ?_⟩
  rw [lt_iff_le_and_ne, and_iff_right nn, ne_comm]
  apply not_congr
  rw [Finset.sum_eq_zero_iff_of_nonneg hf]
  constructor
  · intro h; funext p
    by_cases hp : p = o
    · subst p; exact left_ground A B n _
    have hm := Finset.mem_erase_of_ne_of_mem hp (Finset.mem_univ p)
    simpa [f, (den p hm).ne'] using h p hm
  · intro h p _; simp [f, congrFun h p]

/-- At fixed orientation the first-order shift vanishes. The exact lowest-energy
shift multiplied by the sixth power of the separation tends to minus the London coefficient. -/
theorem finite_fragment_london :
    let E := fragmentPairEnergy A B
    let o := (A.ground, B.ground)
    let G := fun t : ℝ => QM.Finite.groundEnergy
      (diagonal (fun p => (E p : ℂ)) + (t : ℂ) • dipoleCoupling A B n)
    deriv G 0 = 0 ∧ Tendsto (fun R : ℝ => R^6 * (G ((R^3)⁻¹) - E o)) atTop
      (𝓝 (-londonCoefficient A B n)) := by
  intro E o G
  have hw := coupling_hermitian A B n
  have hz := left_ground A B n B.ground
  refine ⟨(QM.Finite.groundEnergy_perturbation E o _ hw (pair_gap A B)).1.trans
    (by rw [hz]; rfl), ?_⟩
  have h := QM.Finite.groundEnergy_quadratic_limit E o _ hw (pair_gap A B) hz
  rw [← coefficient_sum A B n]
  have hr : Tendsto (fun R : ℝ => (R^3)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_inv_atTop_nhdsGT_zero.comp (tendsto_pow_atTop (by decide : 3 ≠ 0))
  apply (h.comp hr).congr
  intro R
  change (G _ - E o) / ((R^3)⁻¹)^2 = _
  simp only [inv_pow, div_inv_eq_mul]; ring

end QM.Dispersion
