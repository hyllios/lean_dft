/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tilting the energy of three particles on two triples

## Main results

* `population_floor` minimizes the cost at a given mean group population.
* `tilt_contacts` gives the complete set of populations at every applied bias.
-/

namespace QM.ManyBody.PairDensity
noncomputable section

/-- Weights of the sectors with zero, one, two or three particles in group A. -/
def PopulationData (m u : ℝ) : Prop :=
  ∃ a b c d : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧ a+b+c+d = 1 ∧
    b+2*c+3*d = m ∧ 3*a+b+c+3*d = u

def floorCost (m : ℝ) := max (3-2*m) (max 1 (2*m-3))

lemma PopulationData.bounds {m u : ℝ} (h : PopulationData m u) :
    0 ≤ m ∧ m ≤ 3 ∧ 3-2*m ≤ u ∧ 1 ≤ u ∧ 2*m-3 ≤ u := by
  obtain ⟨a,b,c,d,ha,hb,hc,hd,hs,rfl,rfl⟩ := h
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem population_floor {m : ℝ} (h0 : 0 ≤ m) (h3 : m ≤ 3) :
    IsLeast {u | PopulationData m u} (floorCost m) := by
  constructor
  · change PopulationData m (max (3-2*m) (max 1 (2*m-3)))
    rcases le_total m 1 with h | h
    · rw [max_eq_left (max_le (by linarith) (by linarith))]
      exact ⟨1-m,m,0,0,by linarith,h0,le_rfl,le_rfl,by linarith,by linarith,by linarith⟩
    rw [max_eq_right (le_max_of_le_left (by linarith))]
    rcases le_total m 2 with k | k
    · rw [max_eq_left (by linarith)]
      exact ⟨0,2-m,m-1,0,le_rfl,by linarith,by linarith,le_rfl,by linarith,by linarith,by linarith⟩
    · rw [max_eq_right (by linarith)]
      exact ⟨0,0,3-m,m-2,le_rfl,le_rfl,by linarith,by linarith,by linarith,by linarith,by linarith⟩
  · intro u hu
    obtain ⟨_,_,hl,hc,hr⟩ := PopulationData.bounds hu
    exact max_le hl (max_le hc hr)

/-- The population m of a minimizing state, including arbitrary mixtures at a crossing. -/
def AtBias (v m : ℝ) : Prop :=
  ∃ u, PopulationData m u ∧ ∀ x y, PopulationData x y → u + v*m ≤ y + v*x

theorem tilt_contacts (v m : ℝ) :
    AtBias v m ↔ 0 ≤ m ∧ m ≤ 3 ∧
      (0 < m → v ≤ 2) ∧ (m < 1 → 2 ≤ v) ∧
      (1 < m → v ≤ 0) ∧ (m < 2 → 0 ≤ v) ∧
      (2 < m → v ≤ -2) ∧ (m < 3 → -2 ≤ v) := by
  constructor
  · rintro ⟨u,h,lo⟩
    obtain ⟨a,b,c,d,e⟩ := h.bounds
    have test (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 3) :=
      lo x _ (population_floor hx hx').1
    have p := test 0 (by norm_num) (by norm_num)
    have q := test 1 (by norm_num) (by norm_num)
    have r := test 2 (by norm_num) (by norm_num)
    have s := test 3 (by norm_num) (by norm_num)
    norm_num [floorCost, max_def] at p q r s
    refine ⟨a,b,?_,?_,?_,?_,?_,?_⟩ <;> intro k <;> by_contra! w
    · linarith only [c,p,mul_pos (sub_pos.mpr w) k]
    · linarith only [c,q,mul_pos (sub_pos.mpr w) (sub_pos.mpr k)]
    · linarith only [d,q,mul_pos w (sub_pos.mpr k)]
    · linarith only [d,r,mul_pos (neg_pos.mpr w) (sub_pos.mpr k)]
    · linarith only [e,r,mul_pos (sub_pos.mpr w) (sub_pos.mpr k)]
    · linarith only [e,s,mul_pos (sub_pos.mpr w) (sub_pos.mpr k)]
  · rintro ⟨a,b,p,q,r,s,t,w⟩
    refine ⟨_,(population_floor a b).1,?_⟩
    intro x y h
    obtain ⟨hx,hx',hl,hc,hr⟩ := h.bounds
    unfold floorCost
    rw [← sub_le_iff_le_add, add_sub_assoc, ← mul_sub, ← le_sub_iff_add_le, max_le_iff, max_le_iff]
    rcases le_total x m with k | k
    · have h0 : v*(m-x) ≤ 2*(m-x) := by
        rcases a.eq_or_lt with he | he
        · rw [show m-x = 0 by linarith]; simp
        exact mul_le_mul_of_nonneg_right (p he) (sub_nonneg.mpr k)
      have h1 : 1 ≤ y - v*(m-x) := by
        rcases le_or_gt m 1 with hm | hm
        · linarith
        linarith [mul_nonpos_of_nonpos_of_nonneg (r hm) (sub_nonneg.mpr k)]
      refine ⟨by linarith,h1,?_⟩
      rcases le_or_gt m 2 with hm | hm
      · linarith
      linarith [mul_le_mul_of_nonneg_right (t hm) (sub_nonneg.mpr k)]
    · have h3 : -2*(m-x) ≥ v*(m-x) := by
        rcases b.eq_or_lt with he | he
        · rw [show m-x = 0 by linarith]; simp
        exact mul_le_mul_of_nonpos_right (w he) (sub_nonpos.mpr k)
      have h1 : 1 ≤ y - v*(m-x) := by
        rcases le_or_gt 2 m with hm | hm
        · linarith
        linarith [mul_nonpos_of_nonneg_of_nonpos (s hm) (sub_nonpos.mpr k)]
      refine ⟨?_,h1,by linarith⟩
      rcases le_or_gt 1 m with hm | hm
      · linarith
      linarith [mul_le_mul_of_nonpos_right (q hm) (sub_nonpos.mpr k)]

end
end QM.ManyBody.PairDensity
