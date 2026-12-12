/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Lattice.Order.Kernel

/-!
# Heat traces constrained to sets of allowed bonds

## Main results

* The exact support expansion is independent of the diagonal shift.
-/

namespace QM.ManyBody.XXZ.Order
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
noncomputable section


variable {α ι : Type} [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable (w : ι → Finset α) (M K : Matrix ι ι ℝ)

def states (r : ℕ) (u : Finset α) := univ.filter fun i => r ≤ (w i).card ∧ w i ⊆ u

lemma allow_eq (r : ℕ) (u : Finset α) (i : ι) :
    allow w r u i = if i ∈ states w r u then 1 else 0 := by
  simp [allow,states,gate,ite_and]

def sub (S : Finset ι) : Matrix S S ℝ := M.submatrix Subtype.val Subtype.val

def diagHeat (r : ℕ) (u : Finset α) (i : ι) :=
  if h : i ∈ states w r u then exp (sub M (states w r u)) ⟨i,h⟩ ⟨i,h⟩ else 0

def part (r : ℕ) (u : Finset α) := ∑ i, diagHeat w M r u i

lemma part_eq (r : ℕ) (u : Finset α) :
    part w M r u = trace (exp (sub M (states w r u))) := by
  unfold part
  rw [← sum_subset (subset_univ (states w r u)) (by
    intro i _ h; simp [diagHeat,h]),← sum_attach]
  exact sum_congr rfl fun i _ => by simp [diagHeat,i.property]

lemma path_restrict (r n : ℕ) (u : Finset α) (i j : states w r u) :
    path w K r n u i j = (sub K (states w r u) ^ n) i j := by
  induction n generalizing i with
  | zero =>
    simp [path,Matrix.one_apply,allow_eq]
  | succ n ih =>
    rw [path_next,pow_succ',Matrix.mul_apply,allow_eq,ite_eq_left i.property]
    rw [← sum_subset (subset_univ (states w r u)) (by
      intro x _ h
      rw [path_start w K r n u x j (by simp [allow_eq,h])]
      simp),← sum_attach]
    exact sum_congr rfl fun x _ => by rw [ih x,one_mul]; rfl

def fac (n : ℕ) : ℝ := (n.factorial : ℝ)⁻¹

lemma exp_entry (i j : ι) :
    HasSum (fun n => fac n * (M ^ n) i j) (exp M i j) := by
  let L := (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap
  have hh := (NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) M).mapL L
  simp only [expSeries_apply_eq] at hh
  exact hh

lemma path_series (r : ℕ) (u : Finset α) (i : ι) (b : ℝ)
    (h : ∀ i ∈ states w r u, ∀ j, K i j = M i j + if i = j then b else 0) :
    HasSum (fun n => fac n * path w K r n u i i) (Real.exp b * diagHeat w M r u i) := by
  by_cases hi : i ∈ states w r u
  · let S := states w r u
    let x : S := ⟨i,hi⟩
    have he : sub K S = sub M S + b • (1 : Matrix S S ℝ) := by
      ext a c
      simp [sub,h a a.property,Matrix.one_apply]
    have hc : (algebraMap ℝ (Matrix S S ℝ)) (exp b) = exp (algebraMap ℝ (Matrix S S ℝ) b) :=
      NormedSpace.map_exp _ (continuous_algebraMap ℝ (Matrix S S ℝ)) b
    have hx : exp (sub K S) x x = Real.exp b * diagHeat w M r u i := by
      rw [he,Matrix.exp_add_of_commute _ _ ((Commute.one_right _).smul_right b),
        ← Algebra.algebraMap_eq_smul_one,← hc,Algebra.algebraMap_eq_smul_one,
        Matrix.mul_smul,Matrix.mul_one,Matrix.smul_apply,smul_eq_mul,← Real.exp_eq_exp_ℝ,
        diagHeat,dite_eq_left hi]
    rw [← hx]
    exact (exp_entry (sub K S) x x).congr_fun fun n => by rw [path_restrict w K r n u x x]
  · have he (n : ℕ) : path w K r n u i i = 0 := path_start w K r n u i i (by simp [allow_eq,hi])
    simp [he,diagHeat,hi]

end
end QM.ManyBody.XXZ.Order
