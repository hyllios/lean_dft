/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Min–max levels on an operator domain

## Main results

* `LinearPMap.minMaxLevel_one` identifies the first min–max level with the variational
  ground energy.
* `LinearPMap.trial_bound_of_orthonormal_approx` bounds the energy on the span of a finite
  orthonormal family of approximate eigenvectors.
-/

open Module Submodule

namespace LinearPMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (A : H →ₗ.[ℂ] H)

/-- Rayleigh expectations on the unit sphere of a trial space inside the operator domain. -/
def trialValues (V : Submodule ℂ A.domain) : Set ℝ :=
  {e | ∃ u ∈ V, ‖(u : H)‖ = 1 ∧ e = (inner ℂ (u : H) (A u)).re}

/-- The infimum of the maximal Rayleigh expectation over complex trial spaces of dimension k. -/
noncomputable def minMaxLevel (k : ℕ) : ℝ :=
  sInf {e | ∃ V : Submodule ℂ A.domain, FiniteDimensional ℂ V ∧ finrank ℂ V = k ∧
    e = sSup (A.trialValues V)}

theorem trialValues_bddAbove (V : Submodule ℂ A.domain) [FiniteDimensional ℂ V] :
    BddAbove (A.trialValues V) := by
  let T : V →L[ℂ] H := (A.toFun.comp V.subtype).toContinuousLinearMap
  refine ⟨‖T‖, ?_⟩
  rintro _ ⟨u, hu, hn, rfl⟩
  have hb := T.le_opNorm ⟨u, hu⟩
  change ‖A u‖ ≤ ‖T‖ * ‖(u : H)‖ at hb
  calc
    _ ≤ ‖inner ℂ (u : H) (A u)‖ := Complex.re_le_norm _
    _ ≤ ‖(u : H)‖ * ‖A u‖ := norm_inner_le_norm _ _
    _ ≤ _ := by simpa [hn] using hb

private theorem trialValues_line (u : A.domain) (hu : ‖(u : H)‖ = 1) :
    A.trialValues (ℂ ∙ u) = {(inner ℂ (u : H) (A u)).re} := by
  ext e
  constructor
  · rintro ⟨v, hv, hn, rfl⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
    rw [Submodule.coe_smul, norm_smul, hu, mul_one] at hn
    change (inner ℂ ((c • u : A.domain) : H) (A (c • u))).re = _
    rw [LinearPMap.map_smul, Submodule.coe_smul, inner_smul_left, inner_smul_right, ← mul_assoc,
      mul_comm ((starRingEnd ℂ) c) c, Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]
    simp
  · rintro rfl
    exact ⟨u, Submodule.mem_span_singleton_self _, hu, rfl⟩

/-- At dimension one, taking the supremum along each line gives precisely the set of
normalized Rayleigh expectations. This also covers a trivial operator domain. -/
theorem minMaxLevel_one : A.minMaxLevel 1 =
    sInf {e | ∃ u : A.domain, ‖(u : H)‖ = 1 ∧ e = (inner ℂ (u : H) (A u)).re} := by
  unfold minMaxLevel
  congr 1
  ext e
  constructor
  · rintro ⟨V, hV, hd, rfl⟩
    obtain ⟨w, hw⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℂ) (M := V)).mp (by omega)
    have hne : (w.val : H) ≠ 0 := by
      intro h
      exact hw (Subtype.ext (Subtype.ext h))
    let u : A.domain := (((‖(w.val : H)‖⁻¹ : ℝ) : ℂ)) • w.val
    have hu : ‖(u : H)‖ = 1 := by simp [u, norm_smul, hne]
    have huv : u ∈ V := V.smul_mem _ w.property
    have hline : ℂ ∙ u = V := by
      apply Submodule.eq_of_le_of_finrank_le
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr huv))
      have hz : u ≠ 0 := by intro h; simp [h] at hu
      rw [hd, finrank_span_singleton hz]
    exact ⟨u, hu, by rw [← hline, A.trialValues_line u hu, csSup_singleton]⟩
  · rintro ⟨u, hu, rfl⟩
    have hz : u ≠ 0 := by intro h; simp [h] at hu
    exact ⟨ℂ ∙ u, inferInstance, finrank_span_singleton hz,
      by rw [A.trialValues_line u hu, csSup_singleton]⟩

end LinearPMap

namespace LinearPMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {A : H →ₗ.[ℂ] H}

theorem exists_unit_orthogonal_in_trial (V : Submodule ℂ A.domain) [FiniteDimensional ℂ V]
    {m : ℕ} (v : Fin m → H) (h : m < finrank ℂ V) :
    ∃ x ∈ V, ‖(x : H)‖ = 1 ∧ ∀ i, inner ℂ (v i) (x : H) = 0 := by
  let T : V →ₗ[ℂ] (Fin m → ℂ) := LinearMap.pi fun i ↦
    ((innerSL ℂ (v i)).toLinearMap.comp A.domain.subtype).comp V.subtype
  have hn : ¬ Function.Injective T := by
    intro hi
    have := LinearMap.finrank_le_finrank_of_injective hi
    simp at this
    omega
  rw [injective_iff_map_eq_zero] at hn
  push Not at hn
  obtain ⟨x, hx, hx0⟩ := hn
  have hne : (x.val : H) ≠ 0 := fun hh ↦ hx0 (Subtype.ext (Subtype.ext hh))
  let c : ℂ := ((‖(x.val : H)‖⁻¹ : ℝ) : ℂ)
  refine ⟨c • x.val, V.smul_mem _ x.property, ?_, fun i ↦ ?_⟩
  · simp [c, norm_smul, hne]
  · have hi : inner ℂ (v i) (x.val : H) = 0 := congrFun hx i
    rw [Submodule.coe_smul, inner_smul_right, hi, mul_zero]

theorem minMaxLevel_le_trial (V : Submodule ℂ A.domain) [FiniteDimensional ℂ V]
    {k : ℕ} (hd : finrank ℂ V = k + 1) {b : ℝ}
    (hb : ∀ u : A.domain, ‖(u : H)‖ = 1 → b ≤ (inner ℂ (u : H) (A u)).re) :
    A.minMaxLevel (k + 1) ≤ sSup (A.trialValues V) := by
  unfold minMaxLevel
  refine csInf_le ?_ ⟨V, inferInstance, hd, rfl⟩
  refine ⟨b, ?_⟩
  rintro _ ⟨W, hW, hdim, rfl⟩
  obtain ⟨x, hx, hn, _⟩ := exists_unit_orthogonal_in_trial W (m := 0) Fin.elim0 (by omega)
  exact (hb x hn).trans (le_csSup (A.trialValues_bddAbove W) ⟨x, hx, hn, rfl⟩)

theorem le_minMaxLevel_of_orthogonal {k m : ℕ} (v : Fin m → H) (hm : m ≤ k)
    (htrial : ∃ V : Submodule ℂ A.domain, FiniteDimensional ℂ V ∧ finrank ℂ V = k + 1) {e : ℝ}
    (h : ∀ x : A.domain, ‖(x : H)‖ = 1 → (∀ i, inner ℂ (v i) (x : H) = 0) →
      e ≤ (inner ℂ (x : H) (A x)).re) : e ≤ A.minMaxLevel (k + 1) := by
  obtain ⟨V, hV, hd⟩ := htrial
  unfold minMaxLevel
  refine le_csInf ⟨_, V, hV, hd, rfl⟩ ?_
  rintro _ ⟨W, hW, hdim, rfl⟩
  obtain ⟨x, hx, hn, ho⟩ := exists_unit_orthogonal_in_trial W v (by omega)
  exact (h x hn ho).trans (le_csSup (A.trialValues_bddAbove W) ⟨x, hx, hn, rfl⟩)

/-- The span of k orthonormal vectors with individual defects at most δ and energies at
most e has every normalized Rayleigh expectation bounded by e + kδ. -/
theorem trial_bound_of_orthonormal_approx {k : ℕ} (v : Fin k → A.domain)
    (hv : Orthonormal ℂ (fun i ↦ (v i : H))) (a : Fin k → ℝ) {e δ : ℝ}
    (ha : ∀ i, a i ≤ e)
    (hd : ∀ i, ‖A (v i) - (a i : ℂ) • (v i : H)‖ ≤ δ) :
    ∃ V : Submodule ℂ A.domain, FiniteDimensional ℂ V ∧ finrank ℂ V = k ∧
      ∀ b ∈ A.trialValues V, b ≤ e + k * δ := by
  classical
  let V := span ℂ (Set.range v)
  have hind := LinearIndependent.of_comp A.domain.subtype hv.linearIndependent
  refine ⟨V, FiniteDimensional.span_of_finite ℂ (Set.finite_range v),
    by simpa [V] using finrank_span_eq_card hind, ?_⟩
  rintro _ ⟨u, hu, hn, rfl⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hu
  have heq : ∑ i, c i • (v i : H) = (u : H) := by simpa using congrArg A.domain.subtype hc
  have hi i : inner ℂ (v i : H) (u : H) = c i := by rw [← heq]; exact hv.inner_right_fintype c i
  have hi' i : inner ℂ (u : H) (v i : H) = (starRingEnd ℂ) (c i) := by rw [← hi, inner_conj_symm]
  have hci i : ‖c i‖ ≤ 1 := by
    simpa [← hi i, hn, hv.norm_eq_one i] using norm_inner_le_norm (v i : H) (u : H)
  have hmass : ∑ i, ‖c i‖ ^ 2 = 1 := by
    have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (u : H)
    conv_lhs at h => rhs; rw [← heq]
    simp only [inner_sum, inner_smul_right, hi', Complex.mul_conj, Complex.normSq_eq_norm_sq,
      hn] at h
    simpa [Complex.re_sum, ← Complex.ofReal_pow] using congrArg Complex.re h
  let d (i : Fin k) := A (v i) - (a i : ℂ) • (v i : H)
  have hs : A u = (∑ i, (a i : ℂ) • c i • (v i : H)) + ∑ i, c i • d i := by
    have ht := congrArg A.toFun hc
    rw [map_sum] at ht
    change A.toFun u = _
    rw [← ht, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp [d, smul_sub, smul_comm (a i : ℂ) (c i)]
  have hediag : (inner ℂ (u : H) (∑ i, (a i : ℂ) • c i • (v i : H))).re ≤ e := by
    simp only [inner_sum, inner_smul_right, hi', Complex.mul_conj, Complex.re_sum,
      Complex.re_ofReal_mul, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    calc ∑ i, a i * ‖c i‖ ^ 2 ≤ ∑ i, e * ‖c i‖ ^ 2 :=
           Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (ha i) (sq_nonneg _)
         _ = _ := by rw [← Finset.mul_sum, hmass, mul_one]
  have herr : ‖∑ i, c i • d i‖ ≤ k * δ := by
    calc _ ≤ ∑ i, ‖c i • d i‖ := norm_sum_le _ _
         _ ≤ ∑ _ : Fin k, 1 * δ := Finset.sum_le_sum fun i _ ↦ by
           rw [norm_smul]; exact mul_le_mul (hci i) (hd i) (norm_nonneg _) zero_le_one
         _ = _ := by simp
  rw [hs, inner_add_right, Complex.add_re]
  apply add_le_add hediag
  exact (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans (by simpa [hn] using herr))

end LinearPMap
