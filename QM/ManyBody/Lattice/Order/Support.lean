/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Lattice.XXZThermal

/-!
# Extracting exact supports from restricted partition functions

## Main results

* Inversion of the subset sum and positivity under products.
-/

namespace QM.ManyBody.XXZ.Order
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
noncomputable section


variable {α : Type} [DecidableEq α]

/-- Contribution with exactly the specified support, from cumulative weights. -/
def coef (f : Finset α → ℝ) (s : Finset α) : ℝ :=
  s.strongInductionOn fun u ih => f u -
    ∑ t ∈ u.powerset.erase u, if h : t ⊂ u then ih t h else 0

lemma coef_eq (f : Finset α → ℝ) (s : Finset α) :
    coef f s = f s - ∑ t ∈ s.powerset.erase s, coef f t := by
  conv_lhs => unfold coef; rw [strongInductionOn_eq]
  congr 1
  refine sum_congr rfl fun t ht => ?_
  have h := mem_erase.mp ht
  rw [dite_eq_left (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp h.2,h.1⟩)]
  rfl

lemma recover (f : Finset α → ℝ) (s : Finset α) :
    ∑ t ∈ s.powerset, coef f t = f s := by
  rw [← sum_erase_add _ _ (mem_powerset.mpr (Subset.refl s)),coef_eq f s,add_sub_cancel]

lemma identify (f g : Finset α → ℝ) (s : Finset α)
    (h : ∀ u ⊆ s, f u = ∑ t ∈ u.powerset, g t) : coef f s = g s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rw [coef_eq,h s (Subset.refl _),← sum_erase_add _ _ (mem_powerset.mpr (Subset.refl s))]
    have he : ∑ t ∈ s.powerset.erase s, coef f t = ∑ t ∈ s.powerset.erase s, g t := by
      refine sum_congr rfl fun t ht => ?_
      obtain ⟨hn,hs⟩ := mem_erase.mp ht
      exact ih t (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hs,hn⟩)
        (fun u hu => h u (hu.trans (mem_powerset.mp hs)))
    rw [he]; ring

lemma coef_congr {f g : Finset α → ℝ} {s : Finset α} (h : ∀ u ⊆ s, f u = g u) :
    coef f s = coef g s :=
  identify _ _ _ fun u hu => (h u hu).trans (recover g u).symm

lemma coef_sum {ι : Type} (I : Finset ι) (f : ι → Finset α → ℝ) (s : Finset α) :
    coef (fun u => ∑ i ∈ I, f i u) s = ∑ i ∈ I, coef (f i) s := by
  refine identify _ (fun t => ∑ i ∈ I, coef (f i) t) _ ?_
  intro u _
  rw [sum_comm (s := u.powerset)]
  simp_rw [recover]

lemma coef_sub (f g : Finset α → ℝ) (s : Finset α) :
    coef (fun u => f u - g u) s = coef f s - coef g s := by
  refine identify _ (fun t => coef f t - coef g t) _ ?_
  intro u _
  rw [sum_sub_distrib,recover,recover]

lemma coef_scale (a : ℝ) (f : Finset α → ℝ) (s : Finset α) :
    coef (fun u => a * f u) s = a * coef f s := by
  refine identify _ (fun t => a * coef f t) _ ?_
  intro u _
  rw [← Finset.mul_sum,recover]

lemma coef_series (f : ℕ → Finset α → ℝ) (g : Finset α → ℝ) (s : Finset α)
    (h : ∀ u ⊆ s, HasSum (fun n => f n u) (g u)) :
    HasSum (fun n => coef (f n) s) (coef g s) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    have hh : ∀ t ∈ s.powerset.erase s, HasSum (fun n => coef (f n) t) (coef g t) := by
      intro t ht
      obtain ⟨hn,hs⟩ := mem_erase.mp ht
      exact ih t (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hs,hn⟩)
        (fun u hu => h u (hu.trans (mem_powerset.mp hs)))
    simp_rw [coef_eq _ s]
    exact (h s (Subset.refl _)).sub (hasSum_sum hh)

def gate (t u : Finset α) : ℝ := if t ⊆ u then 1 else 0

lemma coef_gate (t s : Finset α) : coef (gate t) s = if s = t then 1 else 0 := by
  refine identify _ (fun a => if a = t then 1 else 0) _ ?_
  intro u _
  simp [gate]

lemma coef_gate_mul (t : Finset α) (f : Finset α → ℝ) (s : Finset α) :
    coef (fun u => gate t u * f u) s =
      ∑ v ∈ s.powerset, if t ∪ v = s then coef f v else 0 := by
  refine identify _ (fun a => ∑ v ∈ s.powerset, if t ∪ v = a then coef f v else 0) _ ?_
  intro u hu
  rw [sum_comm]
  simp only [sum_ite_eq,mem_powerset,union_subset_iff,gate]
  split
  · rename_i ht
    simp only [ht,true_and,one_mul]
    rw [← sum_filter]
    have he : s.powerset.filter (· ⊆ u) = u.powerset := by
      ext w
      simp only [mem_filter,mem_powerset]
      exact ⟨And.right,fun h => ⟨h.trans hu,h⟩⟩
    rw [he,recover]
  · rename_i ht
    simp [ht]

lemma coef_mul (f g : Finset α → ℝ) (s : Finset α) :
    coef (fun u => f u * g u) s =
      ∑ t ∈ s.powerset, coef f t * coef (fun u => gate t u * g u) s := by
  have he (u : Finset α) (hu : u ⊆ s) :
      f u * g u = ∑ t ∈ s.powerset, coef f t * (gate t u * g u) := by
    simp only [gate,ite_mul,one_mul,zero_mul,mul_ite,mul_zero]
    rw [← sum_filter,← Finset.sum_mul]
    have hh : s.powerset.filter (· ⊆ u) = u.powerset := by
      ext w
      simp only [mem_filter,mem_powerset]
      exact ⟨And.right,fun h => ⟨h.trans hu,h⟩⟩
    rw [hh,recover]
  rw [coef_congr he,coef_sum]
  simp_rw [coef_scale]

lemma coef_zero (s : Finset α) : coef (fun _ => 0) s = 0 := by
  exact identify _ (fun _ => 0) _ (by simp)

lemma coef_add (f g : Finset α → ℝ) (s : Finset α) :
    coef (fun u => f u + g u) s = coef f s + coef g s := by
  refine identify _ (fun t => coef f t + coef g t) _ ?_
  intro u _
  rw [sum_add_distrib,recover,recover]

lemma coef_const (a : ℝ) (s : Finset α) :
    coef (fun _ => a) s = a * (if s = ∅ then 1 else 0) := by
  simpa [gate] using (coef_scale a (gate ∅) s).trans
    (congrArg (a * ·) (coef_gate ∅ s))

lemma prod_pos {f g : Finset α → ℝ} (hf : ∀ s, 0 ≤ coef f s) (hg : ∀ s, 0 ≤ coef g s)
    (s : Finset α) : 0 ≤ coef (fun u => f u * g u) s := by
  rw [coef_mul]
  refine sum_nonneg fun t _ => mul_nonneg (hf _) ?_
  rw [coef_gate_mul]
  exact sum_nonneg fun v _ => ite_nonneg (hg _) le_rfl

lemma coef_gate_self (t : Finset α) (f : Finset α → ℝ)
    (h : ∀ u, ¬ t ⊆ u → f u = 0) (s : Finset α) (hs : ¬ t ⊆ s) :
    coef f s = 0 := by
  rw [← coef_zero s]
  exact coef_congr fun u hu => h u (fun ht => hs (ht.trans hu))

end
end QM.ManyBody.XXZ.Order
