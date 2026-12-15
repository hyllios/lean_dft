/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import ForMathlib.Analysis.Matrix.SpectralTangent
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.Matrix.Order

/-! # Diagonal inversion for decreasing spectral functions

## Main results

* `existsUnique_field` inverts the diagonal at fixed off-diagonal entries.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped Matrix.Norms.L2Operator Topology

namespace Matrix.Spectral

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℂ}
  {f : ℝ → ℝ}

variable {T : Matrix ι ι ℂ}

/-- Matrix after a real diagonal perturbation. -/
def field (T : Matrix ι ι ℂ) (v : ι → ℝ) : Matrix ι ι ℂ :=
  T + diagonal fun i ↦ (v i : ℂ)

omit [Fintype ι] in
lemma hermitian (hT : T.IsHermitian) (v : ι → ℝ) : (field T v).IsHermitian := by
  apply hT.add
  simp [IsHermitian, diagonal_conjTranspose]

/-- Real part of the site diagonal. -/
def site (M : Matrix ι ι ℂ) (i : ι) := (M i i).re

omit [Fintype ι] in
lemma continuous_field (T : Matrix ι ι ℂ) : Continuous (field T) := by
  unfold field
  fun_prop

lemma continuous_response (hT : T.IsHermitian) (hc : Continuous f) :
    Continuous fun v ↦ cfc f (field T v) :=
  Continuous.cfc_of_mem_nhdsSet f (s := univ) univ_mem (continuous_field T)
    (fun v ↦ (hermitian hT v).isSelfAdjoint) hc.continuousOn

/-- Dual objective, including a constant depending on the unperturbed diagonal. -/
def objective (T : Matrix ι ι ℂ) (f : ℝ → ℝ) (d v : ι → ℝ) :=
  (cfc (primitive f) (field T v)).trace.re + ∑ i, d i * site (field T v) i

lemma continuous_objective (hT : T.IsHermitian) (hc : Continuous f) (d : ι → ℝ) :
    Continuous (objective T f d) := by
  have hp := continuous_response hT (continuous_primitive hc)
  have ht := continuous_field T
  unfold objective site
  fun_prop

lemma peierls_site (hc : Continuous f) (hd : StrictAnti f) (hA : A.IsHermitian) (i : ι) :
    primitive f (site A i) ≤ site (cfc (primitive f) A) i := by
  simpa [mean, site, Pi.single_apply, dotProduct, mulVec, apply_ite] using
    peierls hc hd hA (u := EuclideanSpace.single i 1) (by simp)

lemma linear_bound (hc : Continuous f) (hd : StrictAnti f) {r : ℝ}
    (hr : ∃ a b, f b < r ∧ r < f a) :
    ∃ ε c : ℝ, 0 < ε ∧ ∀ x, c + ε * |x| ≤ primitive f x + r * x := by
  obtain ⟨a, b, hb, ha⟩ := hr
  let c := min (primitive f a + f a * a) (primitive f b + f b * b)
  let ε := min (f a - r) (r - f b)
  refine ⟨ε, c, lt_min (sub_pos.mpr ha) (sub_pos.mpr hb), fun x ↦ ?_⟩
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]
    have h₁ : c ≤ primitive f x + f b * x := (min_le_right _ _).trans (tangent hc hd b x)
    linarith only [h₁, mul_le_mul_of_nonneg_right (show ε ≤ r - f b from min_le_right _ _) h]
  · rw [abs_of_nonpos h]
    have h₁ : c ≤ primitive f x + f a * x := (min_le_left _ _).trans (tangent hc hd a x)
    linarith only [h₁, mul_le_mul_of_nonpos_right (show ε ≤ f a - r from min_le_left _ _) h]

lemma increment (T M : Matrix ι ι ℂ) (d v w : ι → ℝ) :
    (∑ i, (site M i - d i) * (v i - w i)) =
      (M * field T v).trace.re - (M * field T w).trace.re +
        ∑ i, d i * site (field T w) i - ∑ i, d i * site (field T v) i := by
  simp only [field, Matrix.mul_add, Complex.add_re, add_sub_add_left_eq_sub,
    trace, diag_apply, mul_diagonal, Complex.re_sum, site, Matrix.add_apply, diagonal_apply_eq,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

lemma estimate (hT : T.IsHermitian) (hc : Continuous f) (hd : StrictAnti f)
    (d v w : ι → ℝ) :
    objective T f d v + ∑ i, (site (cfc f (field T v)) i - d i) * (v i - w i) ≤
      objective T f d w ∧
    (objective T f d w ≤
      objective T f d v + ∑ i, (site (cfc f (field T v)) i - d i) * (v i - w i) → v = w) := by
  obtain ⟨hl, he⟩ := supporting hc hd (hermitian hT v) (hermitian hT w)
  rw [increment T (cfc f (field T v)) d v w]
  unfold objective
  refine ⟨by linarith only [hl], fun h ↦ ?_⟩
  have heq := he (by linarith only [h])
  funext i
  simpa [field] using congrArg (fun M : Matrix ι ι ℂ ↦ M i i) heq

lemma minimum (hT : T.IsHermitian) (hc : Continuous f) (hd : StrictAnti f)
    {d : ι → ℝ} (hr : ∀ i, ∃ a b, f b < d i ∧ d i < f a) :
    ∃ v, ∀ w, objective T f d v ≤ objective T f d w := by
  choose ε c he hb using fun i ↦ linear_bound hc hd (hr i)
  let G := objective T f d
  let R (i : ι) := (G 0 - ∑ j, c j) / ε i + |site T i|
  have bound (v : ι → ℝ) (hv : G v ≤ G 0) : v ∈ Icc (-R) R := by
    let x := site (field T v)
    have hsum : ∑ i, (c i + ε i * |x i|) ≤ G 0 := by
      apply le_trans _ hv
      unfold G objective
      rw [trace, Complex.re_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ ↦
        (hb i (x i)).trans (add_le_add_left (peierls_site hc hd (hermitian hT v) i) _)
    rw [Finset.sum_add_distrib] at hsum
    have hR (i : ι) : |v i| ≤ R i := by
      have hx : |x i| ≤ (G 0 - ∑ j, c j) / ε i := by
        rw [le_div_iff₀ (he i), mul_comm, le_sub_iff_add_le']
        exact (add_le_add_right (Finset.single_le_sum (f := fun j ↦ ε j * |x j|)
          (fun j _ ↦ mul_nonneg (he j).le (abs_nonneg _)) (Finset.mem_univ i)) _).trans hsum
      have hvx : x i - site T i = v i := by simp [x, site, field]
      rw [← hvx]
      exact (abs_sub _ _).trans (add_le_add_left hx _)
    exact ⟨fun i ↦ (abs_le.mp (hR i)).1, fun i ↦ (abs_le.mp (hR i)).2⟩
  obtain ⟨v, _, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, bound 0 le_rfl⟩
    (continuous_objective hT hc d).continuousOn
  refine ⟨v, fun w ↦ ?_⟩
  rcases le_total (G w) (G 0) with h | h
  · exact hmin (bound w h)
  · exact (hmin (bound 0 le_rfl)).trans h

lemma stationarity (hT : T.IsHermitian) (hc : Continuous f) (hd : StrictAnti f)
    {d v : ι → ℝ} (hv : ∀ w, objective T f d v ≤ objective T f d w) :
    site (cfc f (field T v)) = d := by
  let y (i : ι) := site (cfc f (field T v)) i - d i
  let w (t : ℝ) := v + t • y
  let g (t : ℝ) := ∑ i, (site (cfc f (field T (w t))) i - d i) * y i
  have hc' : Continuous g := by
    have hw : Continuous w := by unfold w; fun_prop
    have hr : Continuous fun t ↦ cfc f (field T (w t)) := (continuous_response hT hc).comp hw
    unfold g site
    fun_prop
  have hg (t : ℝ) (ht : 0 < t) : g t ≤ 0 := by
    have hl := (estimate hT hc hd d (w t) v).1.trans (hv (w t))
    rw [← mul_le_mul_iff_right₀ ht, mul_zero]
    unfold g
    rw [Finset.mul_sum]
    simp only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left,
      mul_left_comm t] at hl ⊢
    exact le_of_add_le_add_left (hl.trans (le_of_eq (add_zero _).symm))
  have hz : g 0 ≤ 0 := le_of_tendsto
    (hc'.continuousWithinAt (x := 0) (s := Ioi 0)) (eventually_mem_nhdsWithin.mono hg)
  have hs : ∑ i, y i * y i ≤ 0 := by simpa [g, w, y] using hz
  have hn (i : ι) (_ : i ∈ Finset.univ) := mul_self_nonneg (y i)
  funext i
  exact sub_eq_zero.mp (mul_self_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg hn).mp (le_antisymm hs (Finset.sum_nonneg hn))
      i (Finset.mem_univ _)))

/-- Every diagonal strictly inside the scalar range has a unique inverse. -/
theorem existsUnique_field (hT : T.IsHermitian) (hc : Continuous f) (hd : StrictAnti f)
    {d : ι → ℝ} (hr : ∀ i, ∃ a b, f b < d i ∧ d i < f a) :
    ∃! v, site (cfc f (field T v)) = d := by
  obtain ⟨v, hv⟩ := minimum hT hc hd hr
  refine ⟨v, stationarity hT hc hd hv, fun w hw ↦ (estimate hT hc hd d w v).2 ?_⟩
  simpa [hw] using hv w

end Matrix.Spectral
end
