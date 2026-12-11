/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.Finite.DegenerateGroundEnergy
import QM.Finite.DegeneratePerturbation

/-!
# Agreement of the two second-order perturbation coefficients

## Main results

* `thermal_ground_agreement` compares the free-energy and lowest-energy
  coefficients of the same pencil when the first-order ground block is scalar.
-/

namespace QM.Finite

open Matrix Filter Topology
open scoped ComplexOrder

variable {d q : Type*} [Fintype d] [DecidableEq d] [Nonempty d] [Fintype q] [DecidableEq q]

private abbrev levels (e : ℝ) (Δ : q → ℝ) : d ⊕ q → ℝ :=
  Sum.elim (fun _ => e) (fun j => e + Δ j)

private noncomputable abbrev gapMatrix (Δ : q → ℝ) := diagonal (fun j => (Δ j : ℂ))

private noncomputable abbrev perturbation (a : ℝ) (B : Matrix d q ℂ) (V : Matrix q q ℂ) :=
  fromBlocks (a • (1 : Matrix d d ℂ)) B Bᴴ V

omit [DecidableEq d] [Nonempty d] in
private lemma finite_trace (Δ : q → ℝ) (hΔ : ∀ j, 0 < Δ j) (B : Matrix d q ℂ) :
    (-(B * (gapMatrix Δ)⁻¹ * Bᴴ)).trace.re =
      -(∑ i, ∑ j, ‖B i j‖^2 / Δ j) := by
  have hi : (gapMatrix Δ)⁻¹ = diagonal (fun j => ((Δ j : ℂ)⁻¹)) := by
    apply Matrix.inv_eq_right_inv
    rw [gapMatrix, diagonal_mul_diagonal]
    simp [(hΔ _).ne']
  rw [Matrix.trace_neg, Complex.neg_re, neg_inj, hi]
  simp only [trace, diag_apply, Complex.re_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [Matrix.mul_apply, Complex.re_sum]
  apply Finset.sum_congr rfl; intro j _
  rw [Matrix.mul_diagonal, conjTranspose_apply, mul_right_comm, RCLike.star_def,
    Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
  norm_cast

private lemma scalar_thermal (e a : ℝ) (Δ : q → ℝ) (hΔ : ∀ j, 0 < Δ j)
    (B : Matrix d q ℂ) (V : Matrix q q ℂ) (hV : V.IsHermitian) :
    let E := levels (d := d) e Δ
    let W := perturbation a B V
    let H := fun t : ℝ => diagonal (fun i => (E i : ℂ)) + (t : ℂ) • W
    let K := -(B * (gapMatrix Δ)⁻¹ * Bᴴ)
    Tendsto (fun β => deriv (deriv (fun t => freeEnergy (H t) β)) 0 / 2) atTop
      (𝓝 (K.trace.re / Fintype.card d)) := by
  intro E W H K
  let o : d ⊕ q := Sum.inl (Classical.arbitrary d)
  let p := groundWeight E (E o)
  have he (j) : e + Δ j ≠ e := by linarith [hΔ j]
  have pl (i : d) : p (.inl i) = (Fintype.card d : ℝ)⁻¹ := by
    unfold p groundWeight
    rw [Fintype.sum_sum_type]
    simp [E, levels, o, he]
  have pr (j : q) : p (.inr j) = 0 := by simp [p, groundWeight, E, levels, o, he]
  have hg (i) : E o ≤ E i := by cases i <;> simp [E, levels, o, (hΔ _).le]
  have hw : W.IsHermitian :=
    (isHermitian_one.smul (IsSelfAdjoint.all a)).fromBlocks rfl hV
  have hn : (Fintype.card d : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hm : ∑ i, p i * (W i i).re = a := by
    simp [Fintype.sum_sum_type, pl, pr, W, perturbation, Complex.real_smul, hn]
  have hv := (ground_variance_eq_zero_iff E o W hw)
  dsimp only at hv
  have vz := hv.mpr (by
    change ∀ i j, E i = E o → E j = E o → W i j = if i = j then ((∑ k, p k * (W k k).re : ℝ) : ℂ) else 0
    rw [hm]
    rintro (i|i) (j|j) <;> simp [E, levels, o, he, W, perturbation, Matrix.one_apply,
      Complex.real_smul])
  have h := degenerate_curvature_limit E o W hw hg
  dsimp only at h
  simp only [vz, mul_zero, zero_div, add_zero] at h
  have hf := curvature_finite_part E o W hw
  dsimp only at hf
  rw [hf] at h
  convert h using 2
  change K.trace.re / Fintype.card d = -(∑ i, p i * ∑ j, ‖W j i‖^2 / (E j - E o))
  rw [finite_trace Δ hΔ B]
  simp [Fintype.sum_sum_type, pl, pr, E, levels, o, W, perturbation,
    conjTranspose_apply, ← Finset.mul_sum, div_eq_mul_inv, mul_comm]

/-- For a scalar first-order ground block, the two limits for the same Hamiltonian
are the normalized trace and the minimum eigenvalue of the effective operator. They
agree exactly when the effective operator is scalar on the original ground space. -/
theorem thermal_ground_agreement (e a : ℝ) (Δ : q → ℝ) (hΔ : ∀ j, 0 < Δ j)
    (B : Matrix d q ℂ) (V : Matrix q q ℂ) (hV : V.IsHermitian) :
    let E : d ⊕ q → ℝ := Sum.elim (fun _ => e) (fun j => e + Δ j)
    let W := fromBlocks (a • (1 : Matrix d d ℂ)) B Bᴴ V
    let H := fun t : ℝ => diagonal (fun i => (E i : ℂ)) + (t : ℂ) • W
    let K := -(B * (diagonal (fun j => (Δ j : ℂ)))⁻¹ * Bᴴ)
    let c := fun β => deriv (deriv (fun t => freeEnergy (H t) β)) 0 / 2
    Tendsto (fun t => (groundEnergy (H t) - (e+t*a)) / t^2) (𝓝[>] 0) (𝓝 (groundEnergy K)) ∧
      Tendsto c atTop (𝓝 (K.trace.re / Fintype.card d)) ∧
      (Tendsto c atTop (𝓝 (groundEnergy K)) ↔ K = (groundEnergy K : ℂ) • 1) := by
  intro E W H K c
  have ht := scalar_thermal e a Δ hΔ B V hV
  have hD : (gapMatrix Δ).PosDef :=
    posDef_diagonal_iff.mpr fun j => by exact_mod_cast hΔ j
  have hk : K.IsHermitian := (isHermitian_mul_mul_conjTranspose B hD.isHermitian.inv).neg
  refine ⟨?_, ht, ?_⟩
  · let T := (1 : Matrix Empty Empty ℂ)
    let C := (0 : Matrix q Empty ℂ)
    let X := V - a • (1 : Matrix q q ℂ)
    have hX := hV.sub (isHermitian_one.smul (IsSelfAdjoint.all a))
    have hg := degenerate_ground_quadratic e a B C hD hX (PosDef.one (n := Empty))
    apply hg.congr
    intro t
    let P := degenerateGroundPencil e a (gapMatrix Δ) X T B C t
    let U := reindexAlgEquiv ℝ ℂ (Equiv.sumEmpty (d ⊕ q) Empty)
    have he : U P = H t := by
      ext (i|i) (j|j) <;> change P (.inl _) (.inl _) = _ <;>
        simp [P, degenerateGroundPencil, H, E, W, X, T, C, Algebra.algebraMap_eq_smul_one,
          Complex.real_smul, diagonal_apply, Matrix.one_apply] <;> split_ifs <;> simp_all <;> ring
    have hs : groundEnergy P = groundEnergy (H t) := by
      rw [← he, groundEnergy, groundEnergy, AlgEquiv.spectrum_eq]
    change (groundEnergy P - _) / _ = _
    rw [hs]
  · constructor
    · intro h
      exact (mean_eq_groundEnergy_iff_scalar K hk).mp (tendsto_nhds_unique ht h)
    · intro h
      exact (mean_eq_groundEnergy_iff_scalar K hk).mpr h ▸ ht

end QM.Finite
