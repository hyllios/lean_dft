/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Lattice.Order.Restricted

/-!
# Disjoint supports and tensor products

## Main results

* Factorization passes from restricted heat traces to individual support weights.
-/

namespace QM.ManyBody.XXZ.Order
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
noncomputable section


open scoped Kronecker
variable {α ι κ ν : Type} [DecidableEq α] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]

private def leftEmb : Matrix ι ι ℝ →ₐ[ℝ] Matrix (ι × κ) (ι × κ) ℝ where
  toFun A := A ⊗ₖ 1
  map_zero' := zero_kronecker _
  map_one' := one_kronecker_one
  map_add' _ _ := add_kronecker _ _ _
  map_mul' A B := by rw [← mul_kronecker_mul,Matrix.one_mul]
  commutes' r := by rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one,
    smul_kronecker,one_kronecker_one]

private def rightEmb : Matrix κ κ ℝ →ₐ[ℝ] Matrix (ι × κ) (ι × κ) ℝ where
  toFun B := 1 ⊗ₖ B
  map_zero' := kronecker_zero _
  map_one' := one_kronecker_one
  map_add' _ _ := kronecker_add _ _ _
  map_mul' A B := by rw [← mul_kronecker_mul,Matrix.one_mul]
  commutes' r := by rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one,
    kronecker_smul,one_kronecker_one]

lemma tensor_trace (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ) (C : Matrix ν ν ℝ)
    (e : ι × κ ≃ ν) (h : ∀ i j, C (e i) (e j) =
      (if i.2 = j.2 then A i.1 j.1 else 0) + (if i.1 = j.1 then B i.2 j.2 else 0)) :
    trace (exp C) = trace (exp A) * trace (exp B) := by
  let L := leftEmb (ι := ι) (κ := κ)
  let R := rightEmb (ι := ι) (κ := κ)
  let P := reindexAlgEquiv ℝ ℝ e.symm
  have he : P C = L A + R B := by
    ext i j
    change C (e i) (e j) = A i.1 j.1 * (1 : Matrix κ κ ℝ) i.2 j.2 +
      (1 : Matrix ι ι ℝ) i.1 j.1 * B i.2 j.2
    simp [h,Matrix.one_apply]
  have hc : Commute (L A) (R B) := by
    change (A ⊗ₖ (1 : Matrix κ κ ℝ)) * ((1 : Matrix ι ι ℝ) ⊗ₖ B) = _
    change _ = ((1 : Matrix ι ι ℝ) ⊗ₖ B) * (A ⊗ₖ (1 : Matrix κ κ ℝ))
    rw [← mul_kronecker_mul,← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one,
      Matrix.one_mul,Matrix.mul_one]
  refine (Matrix.trace_map P (exp C)).symm.trans ?_
  change trace (P (exp C)) = _
  have hp := NormedSpace.map_exp P P.toLinearMap.continuous_of_finiteDimensional C
  have hl := NormedSpace.map_exp L L.toLinearMap.continuous_of_finiteDimensional A
  have hr := NormedSpace.map_exp R R.toLinearMap.continuous_of_finiteDimensional B
  refine (congrArg Matrix.trace hp).trans ?_
  rw [he]
  refine (congrArg Matrix.trace (Matrix.exp_add_of_commute _ _ hc)).trans ?_
  refine (congrArg Matrix.trace (congrArg₂ (· * ·) hl.symm hr.symm)).trans ?_
  change trace ((exp A ⊗ₖ (1 : Matrix κ κ ℝ)) * ((1 : Matrix ι ι ℝ) ⊗ₖ exp B)) = _
  rw [← mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul,trace_kronecker]

lemma product_coef (f : Finset α → ℝ) (s t : Finset α) (hd : Disjoint s t)
    (hf : ∀ a ⊆ s, ∀ b ⊆ t, f (a ∪ b) = f a * f b) :
    coef f (s ∪ t) = coef f s * coef f t := by
  have hs : ∀ a ⊆ s, ∀ b ⊆ t, (a ∪ b) ∩ s = a ∧ (a ∪ b) ∩ t = b := by
    intro a ha b hb
    rw [disjoint_left] at hd
    constructor <;> ext x <;> simp only [mem_inter,mem_union] <;> grind
  have hu : ∀ u ⊆ s ∪ t, u ∩ s ∪ u ∩ t = u := by
    intro u h
    rw [← inter_union_distrib_left,inter_eq_left.mpr h]
  let g (u : Finset α) := coef f (u ∩ s) * coef f (u ∩ t)
  have he : coef f (s ∪ t) = g (s ∪ t) := by
    apply identify
    intro u h
    conv_lhs => rw [← hu u h,hf _ inter_subset_right _ inter_subset_right,
      ← recover f (u ∩ s),← recover f (u ∩ t)]
    rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]; rw [← sum_product']
    refine sum_bij' (fun x _ => x.1 ∪ x.2) (fun v _ => (v ∩ s,v ∩ t)) ?_ ?_ ?_ ?_ ?_
    · simp only [mem_product,mem_powerset]
      intro x hx
      exact union_subset (hx.1.trans inter_subset_left) (hx.2.trans inter_subset_left)
    · simp only [mem_product,mem_powerset]
      exact fun v hv => ⟨inter_subset_inter hv (Subset.refl _),
        inter_subset_inter hv (Subset.refl _)⟩
    · simp only [mem_product,mem_powerset]
      intro x hx
      exact Prod.ext (hs _ (hx.1.trans inter_subset_right) _ (hx.2.trans inter_subset_right)).1
        (hs _ (hx.1.trans inter_subset_right) _ (hx.2.trans inter_subset_right)).2
    · exact fun v hv => hu v ((mem_powerset.mp hv).trans h)
    · simp only [mem_product,mem_powerset]
      intro x hx
      obtain ⟨h₁,h₂⟩ := hs _ (hx.1.trans inter_subset_right) _ (hx.2.trans inter_subset_right)
      simp [g,h₁,h₂]
  obtain ⟨h₁,h₂⟩ := hs _ (Subset.refl _) _ (Subset.refl _)
  simpa only [g,h₁,h₂] using he

end
end QM.ManyBody.XXZ.Order
