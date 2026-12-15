/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Continuum.General.Transport

/-! # Optimal finite couplings and two-edge exchanges -/

open Set Filter Finset
open scoped Topology

namespace DFT.Continuum.General.Scaling.Recovery
noncomputable section

variable {I : Type*} [Fintype I] {m : I → ℝ} {A : I → I → ℝ}

/-- A finite self-coupling with prescribed weights on both sides. -/
structure Coupled (m : I → ℝ) (A : I → I → ℝ) : Prop where
  nn : ∀ i j, 0 ≤ A i j
  row : ∀ i, ∑ j, A i j = m i
  col : ∀ j, ∑ i, A i j = m j

/-- Cost of a matrix of joint weights. -/
def bill (C A : I → I → ℝ) : ℝ := ∑ i, ∑ j, C i j * A i j

theorem Coupled.minimum (h : Coupled m A) (C : I → I → ℝ) :
    ∃ B, Coupled m B ∧ ∀ D, Coupled m D → bill C B ≤ bill C D := by
  let S := {D | Coupled m D}
  have closed : IsClosed S := by
    have eq : S = {D : I → I → ℝ | ∀ i j, 0 ≤ D i j} ∩
        {D | ∀ i, ∑ j, D i j = m i} ∩ {D | ∀ j, ∑ i, D i j = m j} := by
      ext D
      exact ⟨fun g ↦ ⟨⟨g.nn, g.row⟩, g.col⟩, fun g ↦ ⟨g.1.1, g.1.2, g.2⟩⟩
    simp only [eq, ofPred_forall]
    exact ((isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
      isClosed_le continuous_const (by fun_prop)).inter (isClosed_iInter fun i ↦
        isClosed_eq (by fun_prop) continuous_const)).inter
        (isClosed_iInter fun j ↦ isClosed_eq (by fun_prop) continuous_const)
  have hc : IsCompact S := by
    refine (isCompact_Icc (a := (0 : I → I → ℝ)) (b := fun i _ ↦ m i)).of_isClosed_subset
      closed fun D g ↦ ⟨g.nn, fun i j ↦ ?_⟩
    exact (single_le_sum (f := D i) (fun k _ ↦ g.nn i k) (mem_univ j)).trans_eq (g.row i)
  obtain ⟨B, g, hg⟩ := hc.exists_isMinOn ⟨A, h⟩ (f := bill C) (by unfold bill; fun_prop)
  exact ⟨B, g, fun _ hd ↦ hg hd⟩

section
variable [DecidableEq I]

private def cell (i j a b : I) : ℝ :=
  if a = i then if b = j then 1 else 0 else 0

private theorem cellBill (C : I → I → ℝ) (i j : I) :
    ∑ a, ∑ b, C a b * cell i j a b = C i j := by
  simp [cell, mul_ite, sum_ite_irrel]


omit [DecidableEq I] in
private theorem perturb {C : I → I → ℝ} (h : Coupled m A)
    (opt : ∀ D, Coupled m D → bill C A ≤ bill C D)
    {i j k l : I} (hij : 0 < A i j) (hkl : 0 < A k l) (hik : i ≠ k) :
    C i j + C k l ≤ C i l + C k j := by
  classical
  let t := min (A i j) (A k l)
  have ht : 0 < t := lt_min hij hkl
  let D := fun a b ↦ A a b + t * cell i l a b + t * cell k j a b -
    t * cell i j a b - t * cell k l a b
  have hd : Coupled m D := by
    constructor
    · intro a b
      have hi : t ≤ A i j := min_le_left _ _
      have hk : t ≤ A k l := min_le_right _ _
      by_cases ha : a = i
      · subst a
        by_cases hb : b = j
        · subst b
          simp [D, cell, hik]
          split <;> linarith
        · simp [D, cell, hik, hb]
          split <;> linarith [h.nn i b]
      by_cases ha' : a = k
      · subst a
        by_cases hb : b = l
        · subst b
          simp [D, cell, ha]
          split <;> linarith
        · simp [D, cell, ha, hb]
          split <;> linarith [h.nn k b]
      simpa [D, cell, ha, ha'] using h.nn a b
    · intro a
      simp only [D, sum_sub_distrib, sum_add_distrib, ← mul_sum, h.row]
      simp [cell, sum_ite_irrel]
      ring
    · intro b
      simp only [D, sum_sub_distrib, sum_add_distrib, ← mul_sum, h.col]
      simp [cell]
  have hb := opt D hd
  simp only [bill, D, mul_sub, mul_add, mul_left_comm (C _ _) t, sum_add_distrib,
    sum_sub_distrib, ← mul_sum, cellBill] at hb
  apply le_of_mul_le_mul_left _ ht
  linarith

omit [DecidableEq I] in
theorem Coupled.swap {C : I → I → ℝ} (h : Coupled m A)
    (opt : ∀ D, Coupled m D → bill C A ≤ bill C D)
    {i j k l : I} (hij : 0 < A i j) (hkl : 0 < A k l) :
    C i j + C k l ≤ C i l + C k j := by
  classical
  by_cases e : i = k
  · subst k
    exact le_of_eq (add_comm _ _)
  exact perturb h opt hij hkl e

end

/-- Each row and column has a strict majority of cheap partners. -/
structure Cheap (m : I → ℝ) (C : I → I → ℝ) (M : ℝ) : Prop where
  row : ∀ i, ∑ j, (if M / 3 < C i j then m j else 0) < 1 / 2
  col : ∀ j, ∑ i, (if M / 3 < C i j then m i else 0) < 1 / 2

variable {C : I → I → ℝ} {M : ℝ}

private theorem partner (h : Coupled m A) (hm : ∑ i, m i = 1) (hc : Cheap m C M)
    (i j : I) : ∃ k l, 0 < A k l ∧ C i l ≤ M / 3 ∧ C k j ≤ M / 3 := by
  by_contra! hbad
  have bound : ∑ k, ∑ l, A k l ≤
      ∑ k, ∑ l, ((if M / 3 < C i l then A k l else 0) +
                  (if M / 3 < C k j then A k l else 0)) := by
    refine sum_le_sum fun k _ ↦ sum_le_sum fun l _ ↦ ?_
    have hn := h.nn k l
    split_ifs with a b <;> try linarith
    exact le_of_not_gt fun hp ↦ a (by
      by_contra! hl
      exact (by assumption : ¬ M / 3 < C k j) (hbad k l (by simpa using hp) hl))
  simp only [sum_add_distrib, h.row, hm] at bound
  rw [sum_comm (f := fun k l ↦ if M / 3 < C i l then A k l else 0)] at bound
  simp only [sum_ite_irrel, sum_const_zero, h.col, h.row] at bound
  linarith [hc.row i, hc.col j]

theorem Coupled.improve (h : Coupled m A) (hm : ∑ i, m i = 1) (hc : Cheap m C M)
    (hM : 0 < M) (hn : ∀ i j, 0 ≤ C i j) :
    ∃ B, Coupled m B ∧ bill C B ≤ bill C A ∧ ∀ i j, B i j ≠ 0 → C i j < M := by
  obtain ⟨B, hb, ho⟩ := h.minimum C
  refine ⟨B, hb, ho A h, fun i j hij ↦ ?_⟩
  obtain ⟨k, l, hp, hil, hkj⟩ := partner hb hm hc i j
  linarith [hb.swap ho ((hb.nn i j).lt_of_ne hij.symm) hp, hn k l]

theorem Coupled.symmetric (h : Coupled m A) (hm : ∑ i, m i = 1) (hc : Cheap m C M)
    (hM : 0 < M) (hn : ∀ i j, 0 ≤ C i j) (hs : ∀ i j, C i j = C j i) :
    ∃ B, Coupled m B ∧ bill C B ≤ bill C A ∧ (∀ i j, B i j ≠ 0 → C i j < M) ∧
      ∀ i j, B i j = B j i := by
  obtain ⟨B, hb, ho, hp⟩ := h.improve hm hc hM hn
  refine ⟨fun i j ↦ (B i j + B j i) / 2, ⟨fun i j ↦
    div_nonneg (add_nonneg (hb.nn i j) (hb.nn j i)) (by norm_num), ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro i
    rw [← sum_div, sum_add_distrib, hb.row, hb.col, add_self_div_two]
  · intro j
    rw [← sum_div, sum_add_distrib, hb.row, hb.col, add_self_div_two]
  · have eq : ∑ i, ∑ j, C i j * B j i = bill C B := by
      rw [sum_comm]
      exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by rw [hs]
    simp only [bill, mul_div_assoc', mul_add, sum_add_distrib, ← sum_div]
    rw [eq, ← show bill C B = ∑ i, ∑ j, C i j * B i j from rfl, add_self_div_two]
    exact ho
  · intro i j hij
    by_cases h₁ : B i j = 0
    · rw [hs]
      exact hp j i fun h₂ ↦ hij (by simp [h₁, h₂])
    exact hp i j h₁
  · intro i j
    exact congrArg (· / 2) (add_comm _ _)

end
end DFT.Continuum.General.Scaling.Recovery
