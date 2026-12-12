/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Lattice.Order.Kernel

/-!
# Exponential moments of the union of visited supports

## Main results

* A tilted row estimate controls exact support coefficients, with no count of jump locations.
-/

namespace QM.ManyBody.XXZ.Order
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
noncomputable section


variable {α ι : Type} [DecidableEq α] [Fintype ι] [DecidableEq ι]

def moment (U : Finset α) (l : ℝ) (f : Finset α → ℝ) :=
  ∑ s ∈ U.powerset, Real.exp (l * s.card) * coef f s

lemma moment_gate (U t : Finset α) (l : ℝ) (f : Finset α → ℝ) :
    moment U l (fun u => gate t u * f u) =
      ∑ v ∈ U.powerset, if t ∪ v ⊆ U then Real.exp (l * (t ∪ v).card) * coef f v else 0 := by
  have he (s : Finset α) (hs : s ∈ U.powerset) :
      coef (fun u => gate t u * f u) s =
        ∑ v ∈ U.powerset, if t ∪ v = s then coef f v else 0 := by
    rw [coef_gate_mul]
    refine sum_subset (powerset_mono.mpr (mem_powerset.mp hs)) ?_
    intro v _ hv
    exact ite_eq_right fun (h : t ∪ v = s) =>
      hv (mem_powerset.mpr (by rw [← h]; exact subset_union_right))
  unfold moment
  rw [sum_congr rfl fun s hs => congrArg (Real.exp (l * (s : Finset α).card) * ·) (he s hs)]
  simp only [Finset.mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  simp only [sum_ite_eq,mem_powerset]

lemma moment_step (U t v : Finset α) {l : ℝ} (hl : 0 ≤ l)
    (f : Finset α → ℝ) (hf : ∀ s, 0 ≤ coef f s) (hv : ∀ s, ¬ v ⊆ s → f s = 0) :
    moment U l (fun u => gate t u * f u) ≤
      Real.exp (l * (t \ v).card) * moment U l f := by
  rw [moment_gate,moment,Finset.mul_sum]
  refine sum_le_sum fun s _ => ?_
  by_cases h : v ⊆ s
  · split
    · rw [← mul_assoc,← Real.exp_add]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (hf s)
      rw [← mul_add]
      apply mul_le_mul_of_nonneg_left _ hl
      have hh : t ∪ s ⊆ (t \ v) ∪ s := by grind
      exact_mod_cast (card_le_card hh).trans (card_union_le _ _)
    · exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le (hf _))
  · simp [coef_gate_self v f hv s h]

variable (w : ι → Finset α) (K : Matrix ι ι ℝ)

def feeExp (w : ι → Finset α) (l : ℝ) (i j : ι) :=
  Real.exp (l * ((w i ∪ w j).card - (w i).card : ℝ))

omit [Fintype ι] [DecidableEq ι] in
lemma fee_id (l : ℝ) (i j : ι) :
    Real.exp (l * (w i \ w j).card) * Real.exp (l * (w j).card) =
      Real.exp (l * (w i).card) * feeExp w l i j := by
  have hh : (w i \ w j).card + (w j).card = (w i ∪ w j).card := by
    rw [← card_union_of_disjoint disjoint_sdiff_self_left,sdiff_union_self_eq_union]
  unfold feeExp
  rw [← Real.exp_add,← Real.exp_add,← mul_add,← Nat.cast_add,hh]
  congr 1; ring

lemma path_moment (U : Finset α) {l D : ℝ} (hl : 0 ≤ l) (hD : 0 ≤ D)
    (hk : ∀ i j, 0 ≤ K i j) (r : ℕ)
    (hr : ∀ i, r ≤ (w i).card → ∑ j, K i j * feeExp w l i j ≤ D)
    (n : ℕ) (i j : ι) :
    moment U l (fun u => path w K r n u i j) ≤ Real.exp (l * (w i).card) * D^n := by
  induction n generalizing i with
  | zero =>
    by_cases h : i = j ∧ r ≤ (w j).card
    · obtain ⟨rfl,h⟩ := h
      simp only [path,pow_zero,Matrix.one_apply,↓reduceIte,one_mul,mul_one,allow,h,moment,
        coef_gate,mul_ite,mul_zero,sum_ite_eq']
      split <;> first | exact le_rfl | positivity
    · have he (u : Finset α) : path w K r 0 u i j = 0 := by
        by_cases h' : i = j
        · subst j; simp [path,allow,show ¬ r ≤ (w i).card from fun hh => h ⟨rfl,hh⟩]
        · simp [path,h']
      simp only [he,moment,coef_zero,mul_zero,sum_const_zero]
      positivity
  | succ n ih =>
    by_cases hi : r ≤ (w i).card
    · have he (u : Finset α) : path w K r (n+1) u i j =
          ∑ x, K i x * (gate (w i) u * path w K r n u x j) := by
        rw [path_next]; simp only [allow,hi,↓reduceIte]
      simp only [moment,he,coef_sum,coef_scale,Finset.mul_sum]
      rw [sum_comm,pow_succ',← mul_assoc]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hr i hi) (Real.exp_pos _).le) (pow_nonneg hD n))
      rw [Finset.mul_sum,Finset.sum_mul]
      refine sum_le_sum fun x _ => ?_
      let f := fun u => path w K r n u x j
      have hx (s : Finset α) (hs : ¬ w x ⊆ s) : f s = 0 :=
        path_start w K r n s x j (by simp [allow,gate,hs])
      have hu := (moment_step U (w i) (w x) hl f (path_pos w K hk r n x j) hx).trans
        (mul_le_mul_of_nonneg_left (ih x) (Real.exp_pos _).le)
      rw [← mul_assoc,fee_id] at hu
      refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left hu (hk i x)).trans_eq (by ring))
      rw [moment,Finset.mul_sum]
      exact sum_congr rfl fun s _ => mul_left_comm _ _ _
    · have he (u : Finset α) : path w K r (n+1) u i j = 0 :=
        path_start w K r _ u i j (by simp [allow,hi])
      simp only [he,moment,coef_zero,mul_zero,sum_const_zero]
      positivity

end
end QM.ManyBody.XXZ.Order
