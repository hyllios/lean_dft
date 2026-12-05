/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import ForMathlib.Analysis.SpecialFunctions.BoltzmannSeries

/-!
# Comparing two discrete partition sums by their energy moments

## Main results

* `ForMathlib.exp_sum_perturbation` bounds the linearization error using the first
  and second energy moments of the overlaps between two spectra.
-/

namespace ForMathlib

open Real

private lemma exp_two_point (x y : ℝ) :
    exp y ≤ exp x + (y-x) * exp x + (y-x)^2 * (exp x + exp y) := by
  have tan (a b : ℝ) : exp a + (b-a) * exp a ≤ exp b := by
    have H := mul_le_mul_of_nonneg_right (add_one_le_exp (b-a)) (exp_nonneg a)
    rwa [← exp_add, sub_add_cancel, add_mul, one_mul, add_comm] at H
  have h := tan y x
  rcases le_total x y with hxy | hyx
  · have H := mul_le_mul_of_nonneg_left (show exp y - exp x ≤ (y-x) * exp y by linarith)
      (sub_nonneg.mpr hxy)
    nlinarith [mul_nonneg (sq_nonneg (y-x)) (exp_nonneg x)]
  · have H := mul_le_mul_of_nonneg_left (show exp x - exp y ≤ (x-y) * exp x by
      linarith [tan x y]) (sub_nonneg.mpr hyx)
    nlinarith [mul_nonneg (sq_nonneg (y-x)) (exp_nonneg y)]

/-- Sum a nonnegative array first over columns when the column totals are bounded. -/
private lemma column_sums {ι κ : Type*} (d : ι → κ → ℝ) (nn : ∀ i j, 0 ≤ d i j)
    (b : κ → ℝ) (hb : Summable b) (col : ∀ j, Summable (fun i => d i j))
    (cap : ∀ j, ∑' i, d i j ≤ b j) :
    (∀ i, Summable (d i)) ∧ Summable (fun i => ∑' j, d i j) ∧
      ∑' i, ∑' j, d i j ≤ ∑' j, b j := by
  let f (z : κ × ι) := d z.2 z.1
  have sum := hb.of_nonneg_of_le (fun j => tsum_nonneg (fun i => nn i j)) cap
  have hf : Summable f := (summable_prod_of_nonneg (fun z => nn z.2 z.1)).mpr ⟨col,sum⟩
  have hg := hf.prod_symm
  have eq := (Equiv.prodComm ι κ).tsum_eq f
  refine ⟨fun i => hg.prod_factor i, hg.prod, ?_⟩
  exact hg.tsum_prod.symm.le.trans (eq.le.trans (hf.tsum_prod.le.trans (sum.tsum_le_tsum cap hb)))

/-- The nonnegative overlap weights sum to one in each column. Their first and second
moments in each row control the variation of the partition sum. The second-moment
bound applies in both directions. -/
theorem exp_sum_perturbation {ι κ : Type*} (x : ι → ℝ) (y : κ → ℝ)
    (d : ι → κ → ℝ) (nn : ∀ i j, 0 ≤ d i j) (m : ι → ℝ) (B : ℝ)
    (hx : Summable (fun i => exp (x i))) (hy : Summable (fun j => exp (y j)))
    (rows : ∀ i, HasSum (d i) 1) (cols : ∀ j, HasSum (fun i => d i j) 1)
    (first : ∀ i, HasSum (fun j => (y j - x i) * d i j) (m i))
    (moment : ∀ i, Summable (fun j => (y j - x i)^2 * d i j) ∧
      ∑' j, (y j - x i)^2 * d i j ≤ B)
    (moment' : ∀ j, Summable (fun i => (y j - x i)^2 * d i j) ∧
      ∑' i, (y j - x i)^2 * d i j ≤ B)
    (hm : Summable (fun i => exp (x i) * m i)) :
    ∑' j, exp (y j) ≤ (∑' i, exp (x i)) + (∑' i, exp (x i) * m i) +
      B * ((∑' i, exp (x i)) + ∑' j, exp (y j)) := by
  let p i j := exp (y j) * d i j
  let q i j := exp (y j) * ((y j - x i)^2 * d i j)
  have ps j : HasSum (fun i => p i j) (exp (y j)) := by simpa [p] using (cols j).mul_left (exp (y j))
  obtain ⟨hp,hs,_⟩ := column_sums p (fun i j => mul_nonneg (exp_nonneg _) (nn i j))
    _ hy (fun j => (ps j).summable) (fun j => (ps j).tsum_eq.le)
  have total : ∑' i, ∑' j, p i j = ∑' j, exp (y j) := by
    let f (z : ι × κ) := p z.1 z.2
    have hf : Summable f := (summable_prod_of_nonneg (fun z => mul_nonneg (exp_nonneg _) (nn z.1 z.2))).mpr ⟨hp,hs⟩
    have comm : (∑' j, ∑' i, p i j) = ∑' i, ∑' j, p i j :=
      (show Summable (Function.uncurry p) from hf).tsum_comm
    rw [← comm]
    simp only [(ps _).tsum_eq]
  have qs j : Summable (fun i => q i j) := (moment' j).1.mul_left _
  obtain ⟨hq,hQ,cap⟩ := column_sums q (fun i j => mul_nonneg (exp_nonneg _)
    (mul_nonneg (sq_nonneg _) (nn i j))) _ (hy.mul_left B) qs (fun j => by
      dsimp [q]; rw [tsum_mul_left, mul_comm B]; exact mul_le_mul_of_nonneg_left (moment' j).2 (exp_nonneg _))
  have bound (i : ι) : ∑' j, p i j ≤ exp (x i) + exp (x i) * m i + B * exp (x i) + ∑' j, q i j := by
    have H := (((rows i).mul_left (exp (x i))).add ((first i).mul_left (exp (x i)))).add
      (((moment i).1.hasSum.mul_left (exp (x i))).add (hq i).hasSum)
    have h := hasSum_le (f := p i) (fun j => by
      have hh := mul_le_mul_of_nonneg_right (exp_two_point (x i) (y j)) (nn i j)
      dsimp [p,q]; linarith only [hh]) (hp i).hasSum H
    have hB := mul_le_mul_of_nonneg_left (moment i).2 (exp_nonneg (x i))
    linarith
  have H := hs.tsum_le_tsum bound (((hx.add hm).add (hx.mul_left B)).add hQ)
  rw [total] at H
  rw [((hx.add hm).add (hx.mul_left B)).tsum_add hQ, (hx.add hm).tsum_add (hx.mul_left B),
    hx.tsum_add hm, tsum_mul_left] at H
  rw [tsum_mul_left] at cap
  rw [mul_add]
  linarith

end ForMathlib
