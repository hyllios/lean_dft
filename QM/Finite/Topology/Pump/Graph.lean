/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Finite.Flux.Tree

/-!
# Site rates and circulation on a connected finite graph

The entry at row i and column j counts flow into i from j. We specify
chord values by any current on the graph, ignoring its tree entries.

## Main results

* `tree_current` constructs the unique current on a tree with given zero-sum rates.
* `reconstruct` determines the current from the rates and one value per chord.
-/

namespace QM.Finite.Pump.Graph

open SimpleGraph Finset
noncomputable section

variable {V : Type*} [Fintype V] {T G : SimpleGraph V}

/-- Real oriented bond currents on the allowed edges. -/
structure Current (G : SimpleGraph V) (J : Matrix V V ℝ) : Prop where
  skew : ∀ i j, J i j = -J j i
  support : ∀ i j, ¬ G.Adj i j → J i j = 0

def rate (J : Matrix V V ℝ) (i : V) := ∑ j, J i j

variable {J K : Matrix V V ℝ}

lemma Current.total (h : Current G J) : ∑ i, rate J i = 0 := by
  unfold rate
  have he : (∑ i, ∑ j, J i j) = -(∑ i, ∑ j, J i j) := by
    calc
      _ = ∑ j, ∑ i, J i j := sum_comm
      _ = _ := by
        simp only [← sum_neg_distrib]
        exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => h.skew i j
  linarith

omit [Fintype V] in
lemma Current.sub (h : Current G J) (k : Current G K) : Current G (J - K) := by
  constructor
  · intro i j
    simp only [Matrix.sub_apply]
    rw [h.skew i j, k.skew i j]
    ring
  · intro i j hij
    simp [h.support i j hij, k.support i j hij]

lemma Current.zero (h : Current T J) (ht : T.IsTree) (hz : ∀ i, rate J i = 0) :
    J = 0 := by
  obtain ⟨χ,hχ⟩ := Flux.tree_gauge ht (A := J) (fun {_ _} _ => h.skew _ _)
  have he (i j : V) : J i j ^ 2 = J i j * χ j - J i j * χ i := by
    by_cases hij : T.Adj i j
    · have ha := hχ hij.symm
      change J i j + (χ i - χ j) = 0 at ha
      linear_combination J i j * ha
    · simp [h.support i j hij]
  have hr (i : V) : ∑ j, J i j * χ i = 0 := by
    rw [← sum_mul, show ∑ j, J i j = 0 from hz i, zero_mul]
  have hc (j : V) : ∑ i, J i j * χ j = 0 := by
    calc
      _ = -(∑ i, J j i * χ j) := by
        rw [← sum_neg_distrib]
        exact sum_congr rfl fun i _ => by rw [h.skew i j, neg_mul]
      _ = 0 := by rw [hr, neg_zero]
  have hs : ∑ i, ∑ j, J i j ^ 2 = 0 := by
    simp_rw [he]
    rw [show (∑ i, ∑ j, (J i j * χ j - J i j * χ i)) =
        ∑ i, ∑ j, J i j * χ j by
      exact sum_congr rfl fun i _ => by rw [sum_sub_distrib, hr, sub_zero]]
    rw [sum_comm]
    simp [hc]
  ext i j
  have hi := (sum_eq_zero_iff_of_nonneg
    (fun i _ => sum_nonneg fun j _ => sq_nonneg (J i j))).mp hs i (mem_univ i)
  have hj := (sum_eq_zero_iff_of_nonneg
    (fun j _ => sq_nonneg (J i j))).mp hi j (mem_univ j)
  exact sq_eq_zero_iff.mp hj

private lemma along [DecidableEq V] {s t : V} (p : T.Walk s t) :
    ∃ J : Matrix V V ℝ, Current T J ∧ ∀ i,
      rate J i = (if i = t then 1 else 0) - (if i = s then 1 else 0) := by
  induction p with
  | nil =>
    exact ⟨0, ⟨by simp, by simp⟩, by simp [rate]⟩
  | @cons a b c e p ih =>
    obtain ⟨J,hJ,hb⟩ := ih
    let D : Matrix V V ℝ := fun i j => if i = b ∧ j = a then 1 else 0
    refine ⟨fun i j => J i j + D i j - D j i, ⟨?_, ?_⟩, ?_⟩
    · intro i j
      rw [hJ.skew i j]
      ring
    · intro i j hij
      have aux (x y : V) (hn : ¬ T.Adj x y) : D x y = 0 := by
        unfold D
        split
        · next h => obtain ⟨rfl,rfl⟩ := h; exact (hn e.symm).elim
        · rfl
      rw [hJ.support i j hij, aux i j hij, aux j i (fun h => hij h.symm)]
      ring
    · intro i
      unfold rate at *
      rw [sum_sub_distrib, sum_add_distrib, hb]
      have h₁ : ∑ j, D i j = if i = b then 1 else 0 := by
        by_cases he : i = b <;> simp [D, he]
      have h₂ : ∑ j, D j i = if i = a then 1 else 0 := by
        by_cases he : i = a <;> simp [D, he]
      rw [h₁, h₂]
      ring

theorem tree_current (ht : T.IsTree) (b : V → ℝ) (hb : ∑ i, b i = 0) :
    ∃! J : Matrix V V ℝ, Current T J ∧ rate J = b := by
  classical
  obtain ⟨r⟩ := ht.connected.nonempty
  choose p hp hu using fun v => ht.existsUnique_path r v
  choose D hD hr using fun v => along (p v)
  let J : Matrix V V ℝ := fun i j => ∑ v, b v * D v i j
  have hj : Current T J := by
    constructor
    · intro i j
      simp only [J, ← sum_neg_distrib]
      exact sum_congr rfl fun v _ => by rw [(hD v).skew i j, mul_neg]
    · intro i j hij
      exact sum_eq_zero fun v _ => by rw [(hD v).support i j hij, mul_zero]
  have he : rate J = b := by
    funext i
    change (∑ j, ∑ v, b v * D v i j) = b i
    rw [sum_comm]
    have hr' (v : V) := hr v i
    unfold rate at hr'
    simp_rw [← mul_sum, hr', mul_sub, sum_sub_distrib]
    rw [← sum_mul, hb, zero_mul, sub_zero]
    simp [mul_ite]
  refine ⟨J, ⟨hj, he⟩, ?_⟩
  rintro K ⟨hk,hrk⟩
  apply sub_eq_zero.mp
  apply (hk.sub hj).zero ht
  intro i
  simp only [rate, Matrix.sub_apply, sum_sub_distrib]
  exact sub_eq_zero.mpr (congrFun (hrk.trans he.symm) i)

/-- The input current K prescribes only the off-tree entries.
The rates may be chosen independently, subject to conservation. -/
theorem reconstruct (ht : T.IsTree) (hg : T ≤ G) (hk : Current G K)
    (b : V → ℝ) (hb : ∑ i, b i = 0) :
    ∃! J : Matrix V V ℝ, Current G J ∧ rate J = b ∧
      ∀ i j, ¬ T.Adj i j → J i j = K i j := by
  obtain ⟨D,⟨hd,hr⟩,hu⟩ := tree_current ht (b - rate K)
    (by simp [sum_sub_distrib, hb, hk.total])
  refine ⟨D + K, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · intro i j
    simp only [Matrix.add_apply]
    rw [hd.skew i j, hk.skew i j]
    ring
  · intro i j hij
    simp [hd.support i j (fun h => hij (hg h)), hk.support i j hij]
  · funext i
    simp only [rate, Matrix.add_apply, sum_add_distrib]
    exact (sub_eq_iff_eq_add.mp (congrFun hr i).symm).symm
  · intro i j hij
    simp [hd.support i j hij]
  · rintro J ⟨hj,hb',hc⟩
    apply sub_eq_iff_eq_add.mp
    apply hu
    refine ⟨⟨(hj.sub hk).skew, ?_⟩, ?_⟩
    · intro i j hij
      exact sub_eq_zero.mpr (hc i j hij)
    · funext i
      rw [← hb']
      simp [rate, sum_sub_distrib]

end

end QM.Finite.Pump.Graph
