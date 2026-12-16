/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.ManyBody.Bose.Squeezing

/-!
# Products of squeezed oscillator amplitudes

## Main results

* `product_summable` proves square summability on the full occupation basis
  from square summability of the squeeze parameters.
-/

noncomputable section

namespace QM.ManyBody.BoseMode.Squeezing

open Filter Topology Real
open scoped InnerProductSpace ComplexConjugate

variable {ι : Type} {t : ι → ℝ} {κ : ℝ}

/-- The usual Fock basis, with a finite total occupation in each configuration. -/
abbrev Config (ι : Type) := ι →₀ ℕ

/-- Product with amplitude one at the empty configuration. -/
def raw (t : ι → ℝ) (m : Config ι) := m.prod (fun i n ↦ coeff (t i) n)

@[simp] lemma raw_zero (t : ι → ℝ) : raw t 0 = 1 := by simp [raw]

lemma raw_factor (t : ι → ℝ) (i : ι) {m : Config ι} (hm : m i = 0) (n : ℕ) :
    raw t (Finsupp.single i n + m) = coeff (t i) n * raw t m := by
  have hd : Disjoint (Finsupp.single i n).support m.support := by
    refine Finset.disjoint_left.mpr fun j hj hj' ↦ ?_
    have he := Finset.mem_singleton.mp (Finsupp.support_single_subset hj)
    exact (Finsupp.mem_support_iff.mp hj') (he.symm ▸ hm)
  rw [raw, Finsupp.prod_add_index_of_disjoint hd, Finsupp.prod_single_index (by simp [coeff])]
  rfl

private lemma one_bound {s : ℝ} (hs : 0 ≤ s) (hu : s ≤ κ) (hk : κ < 1) (J : Finset ℕ) :
    ∑ n ∈ J, ‖coeff s n‖ ^ 2 ≤ exp (s ^ 2 * (1 - κ)⁻¹) := by
  let f := fun n ↦ ‖coeff s n‖ ^ 2
  have h := (summable_geometric_of_lt_one (hs.trans hu) hk).mul_left (s ^ 2)
  have he (n : ℕ) : f (n+2) ≤ s ^ 2 * κ ^ n := by
    refine (majorize hs (n+2)).trans ?_
    rw [pow_add, mul_comm]
    gcongr
  have hm := h.of_nonneg_of_le (fun n ↦ sq_nonneg _) he
  have ht := hm.tsum_le_tsum he h
  rw [tsum_mul_left, tsum_geometric_of_lt_one (hs.trans hu) hk] at ht
  have hf : Summable f := (summable_nat_add_iff 2).mp hm
  refine (hf.sum_le_tsum J (fun n _ ↦ sq_nonneg _)).trans ?_
  have eq := hf.sum_add_tsum_nat_add 2
  rw [← eq]
  have h0 : ∑ i ∈ Finset.range 2, f i = 1 := by norm_num [Finset.sum_range_succ, f, coeff]
  rw [h0, add_comm]
  exact (add_le_add_left ht 1).trans (add_one_le_exp _)

private lemma partial_bound (t : ι → ℝ) (ht : ∀ i, 0 ≤ t i) (hu : ∀ i, t i ≤ κ)
    (hk : κ < 1) (Q : Finset (Config ι)) (S : Finset ι) (hS : ∀ m ∈ Q, m.support ⊆ S) :
    ∑ m ∈ Q, ‖raw t m‖ ^ 2 ≤ exp (∑ i ∈ S, t i ^ 2 * (1 - κ)⁻¹) := by
  classical
  let J := fun i : S ↦ Q.image (fun m ↦ m i.val)
  let e := fun m : Config ι ↦ fun i : S ↦ m i.val
  let f := fun i : S ↦ fun n ↦ ‖coeff (t i.val) n‖ ^ 2
  have hi : Set.InjOn e Q := by
    intro m hm n hn he
    ext i
    by_cases h : i ∈ S
    · exact congrFun he ⟨i,h⟩
    · rw [Finsupp.notMem_support_iff.mp (mt (@hS m hm i) h),
        Finsupp.notMem_support_iff.mp (mt (@hS n hn i) h)]
  have he : Q.image e ⊆ Fintype.piFinset J := by
    intro a ha
    obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp ha
    exact Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_image_of_mem _ hm
  rw [exp_sum, ← Finset.prod_coe_sort S]
  refine le_trans ?_ (Finset.prod_le_prod₀ (fun i _ ↦
    show 0 ≤ ∑ j ∈ J i, f i j from Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (fun i _ ↦ one_bound (ht i.val) (hu i.val) hk (J i)))
  rw [Finset.prod_univ_sum]
  refine Finset.sum_le_sum_of_injOn e hi he (fun m hm ↦ ?_)
    (fun _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)
  rw [raw, Finsupp.prod_of_support_subset m (hS m hm) _ (by intros; simp [coeff]),
    norm_prod, Finset.prod_pow, ← Finset.prod_coe_sort S]

theorem product_summable (ht : ∀ i, 0 ≤ t i) (hu : ∀ i, t i ≤ κ)
    (hk : κ < 1) (hs : Summable fun i ↦ t i ^ 2) :
    Summable fun m : Config ι ↦ ‖raw t m‖ ^ 2 := by
  classical
  have hb := hs.mul_right (1-κ)⁻¹
  refine summable_of_sum_le (fun m ↦ sq_nonneg _)
    (c := exp (∑' i, t i ^ 2 * (1 - κ)⁻¹)) fun Q ↦ ?_
  exact (partial_bound t ht hu hk Q (Q.biUnion Finsupp.support)
    (fun m hm ↦ Finset.subset_biUnion_of_mem _ hm)).trans
    (exp_le_exp.mpr (hb.sum_le_tsum _ (fun i _ ↦ mul_nonneg (sq_nonneg _)
      (inv_nonneg.mpr (sub_nonneg.mpr hk.le)))))

end QM.ManyBody.BoseMode.Squeezing
