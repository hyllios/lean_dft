/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Analysis.Fourier.AddCircleMulti

/-!
# The first filled shell on the square unit torus

In the five-particle Slater basis a configuration is an unordered set of five
distinct Fourier modes. The free Hamiltonian is diagonal in this basis. A state
is specified by its complex amplitudes, with convergent normalization and energy
sums. In position space we compute the density by integrating the squared
normalized determinant over the other four particle positions.

## Main results

* `firstShell_groundEnergy` gives the attained variational minimum.
* `firstShell_fourier_eigenstate` verifies the kinetic eigenvalue on the position determinant.
* `firstShell_density` computes the position marginal of the minimizing determinant.
-/

public section

namespace QM.ManyBody.Torus.Square

open MeasureTheory UnitAddTorus Finset Real
open scoped ComplexConjugate InnerProductSpace

/-- Integer Fourier labels for the two coordinates of the unit torus. -/
abbrev Mode := Fin 2 → ℤ

/-- Slater basis of the five-particle spinless sector in momentum space. -/
abbrev Configuration := {s : Finset Mode // s.card = 5}

/-- Orbitals of the first closed shell, in the order used in its determinant. -/
@[expose] def firstModes : Fin 5 ↪ Mode where
  toFun := ![![0, 0], ![1, 0], ![-1, 0], ![0, 1], ![0, -1]]
  inj' := by decide

/-- Configuration occupied by an ordered family of five distinct plane waves. -/
@[expose] def occupation (m : Fin 5 ↪ Mode) : Configuration :=
  ⟨univ.map m, by simp⟩

/-- Squared Euclidean length of a reciprocal lattice vector. -/
@[expose] def radiusSq (k : Mode) : ℤ := k 0 ^ 2 + k 1 ^ 2

/-- Sum of the occupied one-body eigenvalues for the kinetic operator `-Δ`. -/
@[expose] noncomputable def configurationEnergy (s : Configuration) : ℝ :=
  4 * π ^ 2 * ↑(∑ k ∈ s.val, radiusSq k)

/-- Quadratic form in the five-particle Slater basis, including its finite-energy domain. -/
@[expose] def HasEnergy (a : Configuration → ℂ) (E : ℝ) : Prop :=
  HasSum (fun s ↦ configurationEnergy s * ‖a s‖ ^ 2) E

private theorem radius_pos {k : Mode} (hk : k ≠ 0) : 1 ≤ radiusSq k := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hk
  change k i ≠ 0 at hi
  have hsq : 0 < k i ^ 2 := sq_pos_of_ne_zero hi
  have hn0 := sq_nonneg (k 0)
  have hn1 := sq_nonneg (k 1)
  unfold radiusSq
  fin_cases i
  · change 0 < k 0 ^ 2 at hsq
    omega
  · change 0 < k 1 ^ 2 at hsq
    omega

private theorem configurationEnergy_ge (s : Configuration) :
    16 * π ^ 2 ≤ configurationEnergy s := by
  classical
  have hcard : 4 ≤ (s.val.erase 0).card := by
    have := Finset.card_erase_add_one (s := s.val) (a := (0 : Mode))
    by_cases h : (0 : Mode) ∈ s.val
    · have he := this h
      omega
    · simp [erase_eq_of_notMem h, s.property]
  have h := Finset.sum_le_sum (s := s.val.erase 0) (fun k hk ↦ radius_pos (mem_erase.mp hk).1)
  have he : ∑ k ∈ s.val.erase 0, radiusSq k = ∑ k ∈ s.val, radiusSq k :=
    sum_erase _ (by simp [radiusSq])
  simp only [sum_const, nsmul_eq_mul, mul_one, he] at h
  have hfour : (4 : ℤ) ≤ ∑ k ∈ s.val, radiusSq k := by omega
  have hr : (4 : ℝ) ≤ ↑(∑ k ∈ s.val, radiusSq k) := by exact_mod_cast hfour
  unfold configurationEnergy
  nlinarith [mul_le_mul_of_nonneg_left hr (sq_nonneg π)]

private theorem filled_energy : configurationEnergy (occupation firstModes) = 16 * π ^ 2 := by
  have h : ∑ k ∈ (occupation firstModes).val, radiusSq k = 4 := by decide
  simp [configurationEnergy, h]
  ring

/-- The basis determinant with the five specified orbitals attains the lowest energy among
all normalized finite-energy superpositions in the five-fermion sector. -/
theorem firstShell_groundEnergy :
    let a : Configuration → ℂ := Pi.single (occupation firstModes) 1
    HasSum (fun s ↦ ‖a s‖ ^ 2) 1 ∧ HasEnergy a (16 * π ^ 2) ∧
      IsLeast {E | ∃ b : Configuration → ℂ, HasSum (fun s ↦ ‖b s‖ ^ 2) 1 ∧ HasEnergy b E}
        (16 * π ^ 2) := by
  classical
  let c := occupation firstModes
  let a : Configuration → ℂ := Pi.single c 1
  have hnorm : ‖a c‖ ^ 2 = (1 : ℝ) := by
    simp [a]
  have hn : HasSum (fun s ↦ ‖a s‖ ^ 2) 1 := by
    rw [← hnorm]
    exact hasSum_single c (f := fun s ↦ ‖a s‖ ^ 2)
      (fun s hs ↦ by simp [a, Pi.single_eq_of_ne hs])
  have he : HasEnergy a (16 * π ^ 2) := by
    unfold HasEnergy
    have hval : configurationEnergy c * ‖a c‖ ^ 2 = 16 * π ^ 2 := by
      rw [hnorm, mul_one, filled_energy]
    rw [← hval]
    exact hasSum_single c
      (f := fun s ↦ configurationEnergy s * ‖a s‖ ^ 2)
      (fun s hs ↦ by simp [a, Pi.single_eq_of_ne hs])
  refine ⟨hn, he, ⟨⟨a, hn, he⟩, ?_⟩⟩
  rintro E ⟨b, hb, hE⟩
  simpa using hasSum_le (fun s ↦ mul_le_mul_of_nonneg_right (configurationEnergy_ge s)
    (sq_nonneg ‖b s‖)) (hb.mul_left (16 * π ^ 2)) hE

/-- The normalized position-space Slater determinant of the ordered plane waves. -/
@[expose] noncomputable def slaterWave (m : Fin 5 ↪ Mode) (X : Fin 5 → UnitAddTorus (Fin 2)) : ℂ :=
  (Matrix.of fun i j ↦ mFourier (m i) (X j)).det / (Real.sqrt 120 : ℝ)

private abbrev Perm5 := Equiv.Perm (Fin 5)
private abbrev Tail := Fin 4 × Fin 2

/-- After fixing particle zero, the four remaining Fourier labels distinguish the permutations. -/
private def tailMode (m : Fin 5 ↪ Mode) (σ : Perm5) (p : Tail) : ℤ :=
  m (σ p.1.succ) p.2

private theorem tailMode_injective (m : Fin 5 ↪ Mode) : Function.Injective (tailMode m) := by
  intro σ τ h
  have ht (i : Fin 4) : σ i.succ = τ i.succ :=
    m.injective (funext fun j ↦ congrFun h (i, j))
  have hz : σ 0 = τ 0 := by
    obtain ⟨i, hi⟩ := τ.surjective (σ 0)
    cases i using Fin.cases with
    | zero => exact hi.symm
    | succ i =>
      rw [← ht i] at hi
      exact False.elim (Fin.succ_ne_zero i (σ.injective hi))
  exact Equiv.ext (Fin.cases hz ht)

private noncomputable def coefficient (m : Fin 5 ↪ Mode)
    (x : UnitAddTorus (Fin 2)) (σ : Perm5) : ℂ :=
  ((Equiv.Perm.sign σ : ℤ) : ℂ) * mFourier (m (σ 0)) x

private theorem coefficient_norm (m : Fin 5 ↪ Mode) (x : UnitAddTorus (Fin 2)) (σ : Perm5) :
    ‖coefficient m x σ‖ = 1 := by
  have hu : ‖mFourier (m (σ 0)) x‖ = 1 := by
    simp [mFourier, fourier_apply, Circle.norm_coe]
  rcases Int.isUnit_eq_one_or (Equiv.Perm.sign σ).isUnit with h | h <;>
    simp [coefficient, h, hu]

private noncomputable def slice (m : Fin 5 ↪ Mode) (x : UnitAddTorus (Fin 2)) :
    C(UnitAddTorus Tail, ℂ) := ∑ σ : Perm5, coefficient m x σ • mFourier (tailMode m σ)

private theorem det_eq_slice (m : Fin 5 ↪ Mode) (x : UnitAddTorus (Fin 2)) (y : UnitAddTorus Tail) :
    (Matrix.of fun i j ↦ mFourier (m i)
      (Fin.cons (α := fun _ : Fin 5 ↦ UnitAddTorus (Fin 2)) x (fun a b ↦ y (a, b)) j)).det =
      slice m x y := by
  simp only [Matrix.det_apply', Matrix.of_apply, slice, ContinuousMap.sum_apply,
    ContinuousMap.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, coefficient, mul_assoc]
  congr 2
  simp only [mFourier, ContinuousMap.coe_mk, Fintype.prod_prod_type, tailMode]

-- Use the same probability Haar measure on each circle as the torus Fourier basis.
noncomputable local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private abbrev Full := Fin 5 × Fin 2

private def orderedMode (m : Fin 5 ↪ Mode) (σ : Perm5) (p : Full) : ℤ := m (σ p.1) p.2

private noncomputable def expansion (m : Fin 5 ↪ Mode) : C(UnitAddTorus Full, ℂ) :=
  ∑ σ : Perm5, (((Equiv.Perm.sign σ : ℤ) : ℂ) / (Real.sqrt 120 : ℝ)) • mFourier (orderedMode m σ)

private theorem expansion_apply (m : Fin 5 ↪ Mode) (X : UnitAddTorus Full) :
    expansion m X = slaterWave m (fun i j ↦ X (i, j)) := by
  simp only [expansion, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul,
    slaterWave, Matrix.det_apply', Matrix.of_apply, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [orderedMode, mFourier, ContinuousMap.coe_mk, Fintype.prod_prod_type]
  ring

/-- Only orderings of the occupied momenta occur in the position determinant's Fourier series. -/
private theorem fourier_support (m : Fin 5 ↪ Mode) (k : Full → ℤ)
    (hk : mFourierCoeff (expansion m) k ≠ 0) : ∃ σ, k = orderedMode m σ := by
  classical
  by_contra! h
  apply hk
  rw [← mFourierCoeff_toLp, ← mFourierBasis_repr, HilbertBasis.repr_apply_apply]
  simp only [expansion, map_sum, map_smul, inner_sum, inner_smul_right, coe_mFourierBasis]
  apply Finset.sum_eq_zero
  intro σ _
  rw [orthonormal_mFourier.inner_eq_zero (h σ), mul_zero]

/-- In ordered Fourier coordinates the free kinetic multiplier acts on the actual
position determinant by its ground energy. -/
theorem firstShell_fourier_eigenstate (k : Fin 5 × Fin 2 → ℤ) :
    let ψ := fun X : UnitAddTorus (Fin 5 × Fin 2) ↦ slaterWave firstModes (fun i j ↦ X (i, j))
    let E : ℝ := 4 * π ^ 2 * ↑(∑ i : Fin 5, (k (i, 0) ^ 2 + k (i, 1) ^ 2))
    E • mFourierCoeff ψ k = (16 * π ^ 2) • mFourierCoeff ψ k := by
  dsimp only
  simp_rw [← expansion_apply]
  by_cases hk : mFourierCoeff (expansion firstModes) k = 0
  · simp [hk]
  obtain ⟨σ, rfl⟩ := fourier_support firstModes k hk
  have hr : ∑ i, radiusSq (firstModes (σ i)) = 4 := by
    rw [Equiv.sum_comp σ (fun i ↦ radiusSq (firstModes i))]
    decide
  change (4 * π ^ 2 * ((∑ i, radiusSq (firstModes (σ i)) : ℤ) : ℝ)) • _ = _
  rw [hr, show 4 * π ^ 2 * ((4 : ℤ) : ℝ) = 16 * π ^ 2 by push_cast; ring]

private theorem slice_integral (m : Fin 5 ↪ Mode) (x : UnitAddTorus (Fin 2)) :
    (∫ y, ‖slice m x y‖ ^ 2) = 120 := by
  have ho := orthonormal_mFourier.comp (tailMode m) (tailMode_injective m)
  have h := ho.inner_sum (coefficient m x) (coefficient m x) univ
  have he (σ : Perm5) : conj (coefficient m x σ) * coefficient m x σ = 1 := by
    rw [Complex.conj_mul', coefficient_norm]
    norm_num
  have hc : Fintype.card Perm5 = 120 := by rw [Fintype.card_perm, Fintype.card_fin]; decide
  have hinner : inner ℂ (ContinuousMap.toLp 2 volume ℂ (slice m x))
      (ContinuousMap.toLp 2 volume ℂ (slice m x)) = 120 := by
    simp only [slice, map_sum, map_smul]
    simpa only [Function.comp_apply, mFourierLp, he, sum_const, card_univ, hc, nsmul_one,
      Nat.cast_ofNat] using h
  rw [ContinuousMap.inner_toLp] at hinner
  apply Complex.ofReal_injective
  push_cast
  simpa only [Complex.mul_conj', ← Complex.ofReal_pow, integral_complex_ofReal] using hinner

/-- The actual one-body marginal, obtained by integrating the squared normalized
determinant over four particle positions with probability Haar measure. -/
theorem firstShell_density (x : UnitAddTorus (Fin 2)) :
    5 * (∫ y : UnitAddTorus (Fin 4 × Fin 2), ‖slaterWave firstModes
      (Fin.cons x (fun a b ↦ y (a, b)))‖ ^ 2
      ∂Measure.pi (fun _ ↦ AddCircle.haarAddCircle (T := 1))) = 5 := by
  have h := slice_integral firstModes x
  change (∫ y : UnitAddTorus (Fin 4 × Fin 2), ‖slice firstModes x y‖ ^ 2
    ∂Measure.pi (fun _ ↦ AddCircle.haarAddCircle (T := 1))) = 120 at h
  simp only [slaterWave, det_eq_slice, norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 120), integral_div, h]
  norm_num

end QM.ManyBody.Torus.Square
