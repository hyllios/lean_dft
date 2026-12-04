/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Analysis.Fourier.AddCircleMulti

/-!
# Filled Fourier shells for spinless free fermions on a unit torus

The cutoff includes every mode with squared momentum at most `q`. In the Slater
basis each configuration occupies distinct modes, so exchanging occupied modes
across the cutoff can only increase the kinetic energy.

## Main results

* `groundEnergy` gives the minimum over normalized finite-energy superpositions.
* `slater_fourier_eigenstate` computes the free kinetic multiplier of a determinant.
* `shell_density` computes the position marginal of the filled shell.
-/

public section

namespace QM.ManyBody.Torus.FilledShell

open MeasureTheory UnitAddTorus Finset Real
open scoped ComplexConjugate InnerProductSpace

/-- Reciprocal lattice for the unit torus of dimension `d`. -/
abbrev Mode (d : ℕ) := Fin d → ℤ

/-- Occupation basis for `N` spinless fermions. -/
abbrev Configuration (d N : ℕ) := {s : Finset (Mode d) // s.card = N}

variable {d N : ℕ}

/-- Squared reciprocal lattice radius. -/
@[expose] def radiusSq (k : Mode d) : ℤ := ∑ i, k i ^ 2

/-- All occupied momenta through the cutoff, computed inside a finite integer box. -/
@[expose] def shell (d q : ℕ) : Finset (Mode d) :=
  (Fintype.piFinset (fun _ : Fin d ↦ Finset.Icc (-(q : ℤ)) q)).filter (fun k ↦ radiusSq k ≤ q)

@[simp] theorem mem_shell {q : ℕ} {k : Mode d} : k ∈ shell d q ↔ radiusSq k ≤ q := by
  rw [shell, mem_filter]
  refine ⟨And.right, fun h ↦ ⟨?_, h⟩⟩
  apply Fintype.mem_piFinset.mpr
  intro i
  have hi : k i ^ 2 ≤ radiusSq k :=
    single_le_sum (f := fun j ↦ k j ^ 2) (fun j _ ↦ sq_nonneg _) (mem_univ i)
  have hlo := Int.le_self_sq (-k i)
  rw [neg_sq] at hlo
  exact mem_Icc.mpr ⟨by linarith, (Int.le_self_sq _).trans (hi.trans h)⟩

theorem shell_card_pos (d q : ℕ) : 0 < (shell d q).card :=
  card_pos.mpr ⟨0, mem_shell.mpr (by simp [radiusSq])⟩

/-- Free kinetic energy of a Slater basis configuration for the operator `-Δ`. -/
@[expose] noncomputable def energy (s : Finset (Mode d)) : ℝ :=
  4 * π ^ 2 * ↑(∑ k ∈ s, radiusSq k)

/-- Kinetic form and finite-energy domain in occupation coordinates. -/
@[expose] def HasEnergy (a : Configuration d N → ℂ) (E : ℝ) : Prop :=
  HasSum (fun s ↦ energy s.val * ‖a s‖ ^ 2) E

/-- Missing and added modes have equal counts. Each missing mode lies at or below
the cutoff, and each added mode lies above it. -/
theorem energy_le_of_card_eq (q : ℕ) (s : Finset (Mode d)) (hc : (shell d q).card = s.card) :
    energy (shell d q) ≤ energy s := by
  let t := shell d q
  have hl := sum_le_card_nsmul (t \ s) radiusSq (q : ℤ)
    (fun k hk ↦ mem_shell.mp (mem_sdiff.mp hk).1)
  have hr := card_nsmul_le_sum (s \ t) radiusSq (q : ℤ)
    (fun k hk ↦ le_of_lt (lt_of_not_ge (fun h ↦ (mem_sdiff.mp hk).2 (mem_shell.mpr h))))
  have hsum : ∑ k ∈ t, radiusSq k ≤ ∑ k ∈ s, radiusSq k := by
    rw [← sum_inter_add_sum_sdiff t s, ← sum_inter_add_sum_sdiff s t, inter_comm s t]
    exact add_le_add le_rfl (hl.trans ((card_sdiff_comm hc) ▸ hr))
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hsum) (by positivity)

/-- The basis vector for a least-energy configuration minimizes the diagonal quadratic form. -/
theorem groundEnergy_of_min (c : Configuration d N)
    (hmin : ∀ s : Configuration d N, energy c.val ≤ energy s.val) :
    let a : Configuration d N → ℂ := Pi.single c 1
    HasSum (fun s ↦ ‖a s‖ ^ 2) 1 ∧ HasEnergy a (energy c.val) ∧
      IsLeast {E | ∃ b : Configuration d N → ℂ,
        HasSum (fun s ↦ ‖b s‖ ^ 2) 1 ∧ HasEnergy b E} (energy c.val) := by
  let a : Configuration d N → ℂ := Pi.single c 1
  have hc : ‖a c‖ ^ 2 = (1 : ℝ) := by simp [a]
  have hn : HasSum (fun s ↦ ‖a s‖ ^ 2) 1 := by
    rw [← hc]
    exact hasSum_single c (f := fun s ↦ ‖a s‖ ^ 2) (fun s hs ↦ by simp [a, Pi.single_eq_of_ne hs])
  have he : HasEnergy a (energy c.val) := by
    unfold HasEnergy
    have hv : energy c.val * ‖a c‖ ^ 2 = energy c.val := by rw [hc, mul_one]
    rw [← hv]
    exact hasSum_single c (fun s hs ↦ by simp [a, Pi.single_eq_of_ne hs])
  refine ⟨hn, he, ⟨⟨a, hn, he⟩, ?_⟩⟩
  rintro E ⟨b, hb, hE⟩
  simpa using hasSum_le (fun s ↦ mul_le_mul_of_nonneg_right (hmin s) (sq_nonneg ‖b s‖))
    (hb.mul_left (energy c.val)) hE

/-- The normalized basis determinant of the cutoff shell attains the variational minimum. -/
theorem groundEnergy (d q : ℕ) :
    let s := shell d q
    let a : Configuration d s.card → ℂ := Pi.single ⟨s, rfl⟩ 1
    HasSum (fun c ↦ ‖a c‖ ^ 2) 1 ∧ HasEnergy a (energy s) ∧
      IsLeast {E | ∃ b : Configuration d s.card → ℂ,
        HasSum (fun c ↦ ‖b c‖ ^ 2) 1 ∧ HasEnergy b E} (energy s) :=
  groundEnergy_of_min ⟨shell d q, rfl⟩ (fun s ↦ energy_le_of_card_eq q s.val s.property.symm)

/-- The normalized position-space Slater determinant of the ordered plane waves. -/
@[expose] noncomputable def slaterWave (m : Fin N ↪ Mode d)
    (X : Fin N → UnitAddTorus (Fin d)) : ℂ :=
  (Matrix.of fun i j ↦ mFourier (m i) (X j)).det / (Real.sqrt N.factorial : ℝ)

variable {n : ℕ}

/-- After fixing particle zero, the four remaining Fourier labels distinguish the permutations. -/
private def tailMode (m : Fin (n + 1) ↪ Mode d) (σ : Equiv.Perm (Fin (n + 1)))
    (p : Fin n × Fin d) : ℤ :=
  m (σ p.1.succ) p.2

private theorem tailMode_injective (m : Fin (n + 1) ↪ Mode d) :
    Function.Injective (tailMode m) := by
  intro σ τ h
  have ht (i : Fin n) : σ i.succ = τ i.succ :=
    m.injective (funext fun j ↦ congrFun h (i, j))
  have hz : σ 0 = τ 0 := by
    obtain ⟨i, hi⟩ := τ.surjective (σ 0)
    cases i using Fin.cases with
    | zero => exact hi.symm
    | succ i =>
      rw [← ht i] at hi
      exact False.elim (Fin.succ_ne_zero i (σ.injective hi))
  exact Equiv.ext (Fin.cases hz ht)

private noncomputable def coefficient (m : Fin (n + 1) ↪ Mode d)

    (x : UnitAddTorus (Fin d)) (σ : Equiv.Perm (Fin (n + 1))) : ℂ :=
  ((Equiv.Perm.sign σ : ℤ) : ℂ) * mFourier (m (σ 0)) x

private theorem coefficient_norm (m : Fin (n + 1) ↪ Mode d)
    (x : UnitAddTorus (Fin d)) (σ : Equiv.Perm (Fin (n + 1))) :
    ‖coefficient m x σ‖ = 1 := by
  have hu : ‖mFourier (m (σ 0)) x‖ = 1 := by
    simp [mFourier, fourier_apply, Circle.norm_coe]
  rcases Int.isUnit_eq_one_or (Equiv.Perm.sign σ).isUnit with h | h <;>
    simp [coefficient, h, hu]

private noncomputable def slice (m : Fin (n + 1) ↪ Mode d) (x : UnitAddTorus (Fin d)) :
    C(UnitAddTorus (Fin n × Fin d), ℂ) :=
  ∑ σ : Equiv.Perm (Fin (n + 1)), coefficient m x σ • mFourier (tailMode m σ)

private theorem det_eq_slice (m : Fin (n + 1) ↪ Mode d) (x : UnitAddTorus (Fin d))
    (y : UnitAddTorus (Fin n × Fin d)) :
    (Matrix.of fun i j ↦ mFourier (m i)
      (Fin.cons (α := fun _ : Fin (n + 1) ↦ UnitAddTorus (Fin d)) x (fun a b ↦ y (a, b)) j)).det =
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

private def orderedMode (m : Fin N ↪ Mode d) (σ : Equiv.Perm (Fin N)) (p : Fin N × Fin d) : ℤ :=
  m (σ p.1) p.2

private noncomputable def expansion (m : Fin N ↪ Mode d) : C(UnitAddTorus (Fin N × Fin d), ℂ) :=
  ∑ σ : Equiv.Perm (Fin N),
    (((Equiv.Perm.sign σ : ℤ) : ℂ) / (Real.sqrt N.factorial : ℝ)) • mFourier (orderedMode m σ)

private theorem expansion_apply (m : Fin N ↪ Mode d) (X : UnitAddTorus (Fin N × Fin d)) :
    expansion m X = slaterWave m (fun i j ↦ X (i, j)) := by
  simp only [expansion, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul,
    slaterWave, Matrix.det_apply', Matrix.of_apply, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [orderedMode, mFourier, ContinuousMap.coe_mk, Fintype.prod_prod_type]
  ring

/-- Only orderings of the occupied momenta occur in the position determinant's Fourier series. -/
private theorem fourier_support (m : Fin N ↪ Mode d) (k : Fin N × Fin d → ℤ)
    (hk : mFourierCoeff (expansion m) k ≠ 0) : ∃ σ, k = orderedMode m σ := by
  classical
  by_contra! h
  apply hk
  rw [← mFourierCoeff_toLp, ← mFourierBasis_repr, HilbertBasis.repr_apply_apply]
  simp only [expansion, map_sum, map_smul, inner_sum, inner_smul_right, coe_mFourierBasis]
  apply Finset.sum_eq_zero
  intro σ _
  rw [orthonormal_mFourier.inner_eq_zero (h σ), mul_zero]

/-- The determinant's ordered Fourier coefficients solve the free eigenvalue equation. -/
theorem slater_fourier_eigenstate (m : Fin N ↪ Mode d) (k : Fin N × Fin d → ℤ) :
    let ψ := fun X : UnitAddTorus (Fin N × Fin d) ↦ slaterWave m (fun i j ↦ X (i, j))
    let E : ℝ := 4 * π ^ 2 * ↑(∑ i : Fin N, radiusSq (fun j ↦ k (i, j)))
    E • mFourierCoeff ψ k = energy (univ.map m) • mFourierCoeff ψ k := by
  dsimp only
  simp_rw [← expansion_apply]
  by_cases hk : mFourierCoeff (expansion m) k = 0
  · simp [hk]
  obtain ⟨σ, rfl⟩ := fourier_support m k hk
  simp only [energy, sum_map, orderedMode]
  rw [Equiv.sum_comp σ (fun i ↦ radiusSq (m i))]

private theorem slice_integral (m : Fin (n + 1) ↪ Mode d) (x : UnitAddTorus (Fin d)) :
    (∫ y, ‖slice m x y‖ ^ 2) = (n + 1).factorial := by
  have ho := orthonormal_mFourier.comp (tailMode m) (tailMode_injective m)
  have h := ho.inner_sum (coefficient m x) (coefficient m x) univ
  have he (σ : Equiv.Perm (Fin (n + 1))) : conj (coefficient m x σ) * coefficient m x σ = 1 := by
    rw [Complex.conj_mul', coefficient_norm]
    norm_num
  have hc : Fintype.card (Equiv.Perm (Fin (n + 1))) = (n + 1).factorial := by
    rw [Fintype.card_perm, Fintype.card_fin]
  have hinner : inner ℂ (ContinuousMap.toLp 2 volume ℂ (slice m x))
      (ContinuousMap.toLp 2 volume ℂ (slice m x)) = (n + 1).factorial := by
    simp only [slice, map_sum, map_smul]
    simpa only [Function.comp_apply, mFourierLp, he, sum_const, card_univ, hc, nsmul_one] using h
  rw [ContinuousMap.inner_toLp] at hinner
  apply Complex.ofReal_injective
  push_cast
  simpa only [Complex.mul_conj', ← Complex.ofReal_pow, integral_complex_ofReal] using hinner

/-- For distinct occupied plane waves the normalized determinant has unit marginal
per particle, pointwise with respect to probability Haar measure. -/
theorem slater_marginal (m : Fin (n + 1) ↪ Mode d) (x : UnitAddTorus (Fin d)) :
    (∫ y : UnitAddTorus (Fin n × Fin d), ‖slaterWave m
      (Fin.cons x (fun a b ↦ y (a, b)))‖ ^ 2
      ∂Measure.pi (fun _ ↦ AddCircle.haarAddCircle (T := 1))) = 1 := by
  have h := slice_integral m x
  change (∫ y : UnitAddTorus (Fin n × Fin d), ‖slice m x y‖ ^ 2
    ∂Measure.pi (fun _ ↦ AddCircle.haarAddCircle (T := 1))) = (n + 1).factorial at h
  simp only [slaterWave, det_eq_slice, norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, Real.sq_sqrt (Nat.cast_nonneg _), integral_div, h]
  exact div_self (by positivity)

/-- Enumerate exactly the occupied shell, with one distinguished particle for the marginal. -/
noncomputable def shellModes (d q : ℕ) : Fin ((shell d q).card.pred + 1) ↪ Mode d :=
  (Fintype.equivFinOfCardEq (α := ↥(shell d q))
    (by simpa using (Nat.succ_pred_eq_of_pos (shell_card_pos d q)).symm)).symm.toEmbedding.trans
    (Function.Embedding.subtype _)

@[simp] theorem map_shellModes (d q : ℕ) : univ.map (shellModes d q) = shell d q := by
  ext k
  simp only [mem_map, mem_univ, true_and, shellModes, Function.Embedding.trans_apply,
    Equiv.toEmbedding_apply, Function.Embedding.subtype_apply]
  constructor
  · rintro ⟨i, rfl⟩
    exact Subtype.prop _
  · intro hk
    exact ⟨_, congrArg Subtype.val (Equiv.symm_apply_apply _ ⟨k, hk⟩)⟩

/-- The density of the same determinant that fills the cutoff is its particle number. -/
theorem shell_density (d q : ℕ) (x : UnitAddTorus (Fin d)) :
    let N := (shell d q).card
    N * (∫ y : UnitAddTorus (Fin N.pred × Fin d), ‖slaterWave (shellModes d q)
      (Fin.cons x (fun a b ↦ y (a, b)))‖ ^ 2
      ∂Measure.pi (fun _ ↦ AddCircle.haarAddCircle (T := 1))) = (N : ℝ) := by
  dsimp only
  rw [slater_marginal, mul_one]

/-- First nontrivial cutoffs on the square and cube, with `-Δ` kinetic normalization. -/
theorem first_square_and_cube :
    (shell 2 1).card = 5 ∧ energy (shell 2 1) = 16 * π ^ 2 ∧
    (shell 3 1).card = 7 ∧ energy (shell 3 1) = 24 * π ^ 2 := by
  have h₂ : ∑ k ∈ shell 2 1, radiusSq k = 4 := by decide
  have h₃ : ∑ k ∈ shell 3 1, radiusSq k = 6 := by decide
  refine ⟨by decide, ?_, by decide, ?_⟩ <;> simp only [energy, h₂, h₃] <;> push_cast <;> ring

end QM.ManyBody.Torus.FilledShell
