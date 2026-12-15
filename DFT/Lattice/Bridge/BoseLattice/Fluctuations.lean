/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.BoseLattice.Rotation
import DFT.Lattice.Bridge.BoseLattice.Ground

/-!
# Site data after a real mode rotation

## Main results

* `orthogonal_fluctuations` excludes cross terms between distinct centered modes.
* `rotated_data` computes the site density and amplitude.
-/

namespace DFT.Lattice.Bridge.BoseLattice.Paired

open QM.ManyBody.BoseMode Matrix
open scoped InnerProductSpace ComplexConjugate ComplexOrder
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {t : ι → ℝ} {φ : ι → ℂ} {v : State ι}

/-- Fluctuation of a ladder image about the prescribed amplitude. -/
def fluctuation (v : State ι) (φ : ι → ℂ) (i : ι) := v.y i - φ i • v.x

omit [Fintype ι] in
lemma orthogonal_fluctuations (ht : ∀ i, 0 ≤ t i) (hl : ∀ i, t i < 1)
    (hv : ∀ i, mode t φ v i = 0) {i j : ι} (h : i ≠ j) :
    ⟪fluctuation v φ i, fluctuation v φ j⟫_ℂ = 0 := by
  let c (k : ι) := v.z k - conj (φ k) • v.x
  have he (k : ι) : fluctuation v φ k = (t k : ℂ) • c k := by
    have hh := hv k
    unfold mode offset at hh
    unfold fluctuation c
    rw [sub_smul, mul_smul] at hh
    rw [smul_sub]
    exact sub_eq_zero.mp (by convert hh using 1; abel)
  have hz (k : ι) : ⟪v.x, v.z k⟫_ℂ = ⟪v.y k, v.x⟫_ℂ := by
    rw [← inner_conj_symm v.x (v.z k), v.adjoint, inner_conj_symm]
  have hc : ⟪c i, c j⟫_ℂ = ⟪fluctuation v φ j, fluctuation v φ i⟫_ℂ := by
    simp only [c, fluctuation, inner_sub_left, inner_sub_right, inner_smul_left,
      inner_smul_right, starRingEnd_self_apply, v.normal, h, ite_false, hz, v.adjoint]
    ring
  have hu : ⟪fluctuation v φ i, fluctuation v φ j⟫_ℂ =
      (t i : ℂ) * t j * ⟪fluctuation v φ j, fluctuation v φ i⟫_ℂ := by
    conv_lhs => rw [he i, he j, inner_smul_left, inner_smul_right, hc, Complex.conj_ofReal]
    ring
  have hh := congrArg norm hu
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (ht i),
    Real.norm_of_nonneg (ht j), ← inner_conj_symm (fluctuation v φ j) (fluctuation v φ i),
    RCLike.norm_conj] at hh
  have hl' : t i * t j < 1 := (mul_le_of_le_one_right (ht i) (hl j).le).trans_lt (hl i)
  apply norm_eq_zero.mp
  nlinarith [norm_nonneg ⟪fluctuation v φ i, fluctuation v φ j⟫_ℂ]

omit [Fintype ι] in
lemma splitting (hn : ‖v.x‖ = 1) {i : ι} (ha : ⟪v.x, v.y i⟫_ℂ = φ i) :
    ‖v.y i‖ ^ 2 = ‖φ i‖ ^ 2 + ‖fluctuation v φ i‖ ^ 2 := by
  have hb : ⟪v.x, fluctuation v φ i⟫_ℂ = 0 := by
    simp only [fluctuation, inner_sub_right, inner_smul_right, ha, inner_self_eq_norm_sq_to_K,
      hn, RCLike.ofReal_one, one_pow, mul_one, sub_self]
  have hh := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (φ i • v.x)
    (fluctuation v φ i) (by rw [inner_smul_left, hb, mul_zero])
  simpa [fluctuation, norm_smul, hn, sq] using hh

lemma norm_mix (ρ : Rotation ι) (u : ι → Space ι)
    (hu : ∀ i j, i ≠ j → ⟪u i, u j⟫_ℂ = 0) (i : ι) :
    ‖ρ.mix u i‖ ^ 2 = ∑ j, ‖ρ.R i j‖ ^ 2 * ‖u j‖ ^ 2 := by
  let a (j : ι) := ρ.R i j • ρ.U (u j)
  have he : ⟪ρ.mix u i, ρ.mix u i⟫_ℂ = ∑ j, ⟪a j, a j⟫_ℂ := by
    change ⟪∑ j, a j, ∑ j, a j⟫_ℂ = _
    rw [sum_inner]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_sum, Finset.sum_eq_single j]
    · intro k _ h
      simp only [a, inner_smul_left, inner_smul_right, LinearIsometryEquiv.inner_map_map,
        hu j k (Ne.symm h), mul_zero]
    · simp
  simp only [inner_self_eq_norm_sq_to_K, a, norm_smul, LinearIsometryEquiv.norm_map] at he
  simp_rw [← mul_pow]
  exact_mod_cast he

lemma rotated_data (ρ : Rotation ι) (ht : ∀ i, 0 ≤ t i) (hl : ∀ i, t i < 1)
    (hv : ∀ i, mode t φ v i = 0) (hn : ‖v.x‖ = 1) (i : ι) :
    ⟪(ρ.apply v).x, (ρ.apply v).y i⟫_ℂ = (ρ.R *ᵥ φ) i ∧
    ‖(ρ.apply v).y i‖ ^ 2 = ‖(ρ.R *ᵥ φ) i‖ ^ 2 +
      ∑ j, ‖ρ.R i j‖ ^ 2 * (t j ^ 2 / (1 - t j ^ 2)) := by
  have hd := vacuum_data ht hl hv hn
  have ha : ⟪(ρ.apply v).x, (ρ.apply v).y i⟫_ℂ = (ρ.R *ᵥ φ) i := by
    simp only [Rotation.apply, Rotation.mix, inner_sum, inner_smul_right,
      LinearIsometryEquiv.inner_map_map, fun j ↦ (hd j).1, mulVec, dotProduct]
  have hb (j : ι) : ‖fluctuation v φ j‖ ^ 2 = t j ^ 2 / (1 - t j ^ 2) :=
    add_left_cancel ((splitting (φ := φ) hn (hd j).1).symm.trans (hd j).2)
  have hm : fluctuation (ρ.apply v) (ρ.R *ᵥ φ) i = ρ.mix (fluctuation v φ) i := by
    simp only [fluctuation, Rotation.apply, Rotation.mix, mulVec, dotProduct, Finset.sum_smul,
      map_sub, map_smul, smul_sub, smul_smul, Finset.sum_sub_distrib]
  refine ⟨ha, ?_⟩
  have hu : ‖(ρ.apply v).x‖ = 1 := (ρ.U.norm_map _).trans hn
  rw [splitting (φ := ρ.R *ᵥ φ) hu ha, hm, norm_mix ρ _
    (fun _ _ h ↦ orthogonal_fluctuations ht hl hv h)]
  simp_rw [hb]

end
end DFT.Lattice.Bridge.BoseLattice.Paired
