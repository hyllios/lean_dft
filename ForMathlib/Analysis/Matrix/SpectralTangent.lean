/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import ForMathlib.Analysis.Matrix.HermitianCFC
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# A strict tangent inequality for spectral traces

## Main results

* `supporting` proves the supporting inequality and its equality case in an eigenbasis.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Matrix.Spectral

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℂ}
  {f : ℝ → ℝ}

/-- Primitive with derivative minus the given decreasing function. -/
def primitive (f : ℝ → ℝ) (x : ℝ) := -(∫ t in (0 : ℝ)..x, f t)

lemma slope (hc : Continuous f) (x : ℝ) : HasDerivAt (primitive f) (-f x) x :=
  (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).neg

lemma continuous_primitive (hc : Continuous f) : Continuous (primitive f) :=
  continuous_iff_continuousAt.mpr fun x ↦ (slope hc x).continuousAt

lemma convex (hc : Continuous f) (hd : StrictAnti f) :
    StrictConvexOn ℝ univ (primitive f) := by
  apply StrictMono.strictConvexOn_univ_of_deriv (continuous_primitive hc)
  intro x y h
  rw [(slope hc x).deriv, (slope hc y).deriv]
  exact neg_lt_neg (hd h)

lemma strict (hc : Continuous f) (hd : StrictAnti f) {x y : ℝ} (hne : x ≠ y) :
    primitive f x + f x * x < primitive f y + f x * y := by
  rcases hne.lt_or_gt with h | h
  · obtain ⟨z, hz, he⟩ := exists_hasDerivAt_eq_slope (primitive f) (fun u ↦ -f u) h
      (continuous_primitive hc).continuousOn (fun u _ ↦ slope hc u)
    rw [eq_div_iff (sub_ne_zero.mpr h.ne')] at he
    nlinarith [mul_lt_mul_of_pos_right (hd hz.1) (sub_pos.mpr h)]
  · obtain ⟨z, hz, he⟩ := exists_hasDerivAt_eq_slope (primitive f) (fun u ↦ -f u) h
      (continuous_primitive hc).continuousOn (fun u _ ↦ slope hc u)
    rw [eq_div_iff (sub_ne_zero.mpr h.ne')] at he
    nlinarith [mul_lt_mul_of_pos_right (hd hz.2) (sub_pos.mpr h)]

lemma tangent (hc : Continuous f) (hd : StrictAnti f) (x y : ℝ) :
    primitive f x + f x * x ≤ primitive f y + f x * y := by
  by_cases h : x = y
  · exact h ▸ le_rfl
  · exact (strict hc hd h).le

lemma basis_eigen (hA : A.IsHermitian) (i : ι) :
    A *ᵥ (hA.eigenvectorBasis i).ofLp =
      (hA.eigenvalues i : ℂ) • (hA.eigenvectorBasis i).ofLp := by
  rw [hA.mulVec_eigenvectorBasis, RCLike.real_smul_eq_coe_smul (K := ℂ)]
  rfl

/-- Diagonal matrix element in a normalized direction. -/
def mean (B : Matrix ι ι ℂ) (u : EuclideanSpace ℂ ι) :=
  (star u.ofLp ⬝ᵥ (B *ᵥ u.ofLp)).re

lemma weighted (hA : A.IsHermitian) (B : Matrix ι ι ℂ) (f : ℝ → ℝ) :
    (cfc f A * B).trace.re = ∑ i, f (hA.eigenvalues i) * mean B (hA.eigenvectorBasis i) := by
  rw [hA.cfc_eq_sum hA.eigenvectorBasis (E := hA.eigenvalues) (basis_eigen hA),
    Matrix.sum_mul, trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.smul_mul, trace_smul, trace_mul_comm, mul_vecMulVec, trace_vecMulVec,
    dotProduct_comm]
  change ((f (hA.eigenvalues i) : ℂ) * (star (hA.eigenvectorBasis i).ofLp ⬝ᵥ
    (B *ᵥ (hA.eigenvectorBasis i).ofLp))).re = _
  simp [mean]

lemma sum_mean (hA : A.IsHermitian) (B : Matrix ι ι ℂ) :
    B.trace.re = ∑ i, mean B (hA.eigenvectorBasis i) := by
  simpa only [cfc_const_one ℝ A hA.isSelfAdjoint, Matrix.one_mul, one_mul] using
    weighted hA B (fun _ ↦ 1)

lemma sum_trace (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (cfc f A).trace.re = ∑ i, f (hA.eigenvalues i) := by
  rw [hA.trace_cfc _ (basis_eigen hA), Complex.re_sum]
  rfl

lemma self_mean (hA : A.IsHermitian) (i : ι) :
    mean A (hA.eigenvectorBasis i) = hA.eigenvalues i := by
  rw [mean, basis_eigen hA i, dotProduct_smul, dotProduct_comm,
    ← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K,
    hA.eigenvectorBasis.orthonormal.1]
  simp

lemma peierls (hc : Continuous f) (hd : StrictAnti f) (hB : B.IsHermitian)
    {u : EuclideanSpace ℂ ι} (hu : ‖u‖ = 1) :
    primitive f (mean B u) ≤ mean (cfc (primitive f) B) u :=
  hB.convexOn_le_dotProduct_cfc (convex hc hd).convexOn hu

/-- Klein's inequality with its equality case, for arbitrary Hermitian matrices. -/
theorem supporting (hc : Continuous f) (hd : StrictAnti f)
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (cfc (primitive f) A).trace.re + (cfc f A * A).trace.re ≤
      (cfc (primitive f) B).trace.re + (cfc f A * B).trace.re ∧
    ((cfc (primitive f) B).trace.re + (cfc f A * B).trace.re ≤
      (cfc (primitive f) A).trace.re + (cfc f A * A).trace.re → A = B) := by
  set b := hA.eigenvectorBasis
  set e := hA.eigenvalues
  have hp (i : ι) := peierls hc hd hB (b.orthonormal.1 i)
  have he (i : ι) : primitive f (e i) + f (e i) * e i ≤
      mean (cfc (primitive f) B) (b i) + f (e i) * mean B (b i) :=
    (tangent hc hd _ _).trans (add_le_add_left (hp i) _)
  rw [sum_trace hA, weighted hA A, weighted hA B, sum_mean hA (cfc _ B)]
  simp only [self_mean hA, ← Finset.sum_add_distrib]
  simp only [← show e = hA.eigenvalues from rfl, ← show b = hA.eigenvectorBasis from rfl]
  refine ⟨Finset.sum_le_sum fun i _ ↦ he i, ?_⟩
  intro hl
  have hv (i : ι) : B *ᵥ (b i).ofLp = (e i : ℂ) • (b i).ofLp := by
    have hu := ((Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (fun j _ ↦ he j)).mp
      (le_antisymm (Finset.sum_le_sum (fun j _ ↦ he j)) hl) i (Finset.mem_univ _)).ge
    have ha : e i = mean B (b i) := by
      by_contra hn
      linarith [strict hc hd hn, hp i]
    have hj : primitive f (mean B (b i)) = mean (cfc (primitive f) B) (b i) := by
      rw [ha] at hu
      exact le_antisymm (hp i) (le_of_add_le_add_right hu)
    rw [ha]
    exact hB.mulVec_eq_of_strictConvexOn_eq (convex hc hd) (b.orthonormal.1 i) hj
  exact (Matrix.eq_sum_of_mulVec_eq b (basis_eigen hA)).trans
    (Matrix.eq_sum_of_mulVec_eq b hv).symm

end Matrix.Spectral
end
