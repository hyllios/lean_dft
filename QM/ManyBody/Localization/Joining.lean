/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Localization.Kernel

/-! # Kinetic cost of joining two families of localized orbitals -/

noncomputable section

open MeasureTheory Set Filter
open scoped Real ENNReal

namespace QM.ManyBody.Localization.Interface

/-- Space of centres. -/
abbrev X := EuclideanSpace ℝ (Fin 3)
abbrev Config (n : ℕ) := Fin n → X

variable {n m k : ℕ}

/-- Total cross term for an ordered kernel. -/
def cross (w : X → X → ℝ) (a : Config n) (b : Config m) := ∑ i, ∑ j, w (a i) (b j)

/-- Kinetic price of readjusting all localization radii after joining the cells. -/
def change (a : Config n) (b : Config m) :=
  kineticSum (Fin.append a b) - (kineticSum a + kineticSum b)

lemma clearance_cases (a : Config n) (i : Fin n) :
    clearance a i = 1 ∨ ∃ j, j ≠ i ∧ dist (a i) (a j) = clearance a i := by
  simpa only [admissibleLengths, Finset.mem_insert, Finset.mem_image, Finset.mem_erase,
    Finset.mem_univ, and_true] using clearance_mem a i

lemma shrinks (a : Config n) (u : Config k) (p : Fin n → Fin k) (hp : Function.Injective p)
    (hu : ∀ i, u (p i) = a i) (i : Fin n) :
    clearance u (p i) ≤ clearance a i := by
  rcases clearance_cases a i with h | ⟨j, hj, h⟩
  · rw [h]
    exact clearance_le_one _ _
  rw [← h, ← hu, ← hu j]
  exact clearance_le_dist _ _ _ (hp.ne hj.symm)

lemma closer (a : Config n) (b : Config m) (u : Config k)
    (p : Fin n → Fin k) (q : Fin m → Fin k)
    (ha : ∀ i, u (p i) = a i) (hb : ∀ j, u (q j) = b j)
    (cover : ∀ l, (∃ i, p i = l) ∨ ∃ j, q j = l) (i : Fin n)
    (h : clearance u (p i) < clearance a i) :
    ∃ j, dist (a i) (b j) = clearance u (p i) := by
  rcases clearance_cases u (p i) with e | ⟨l, hl, e⟩
  · exact False.elim ((not_lt_of_ge (clearance_le_one a i)) (e ▸ h))
  rcases cover l with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [ha, ha] at e
    have hn : i ≠ j := fun hij ↦ hl (congrArg p hij.symm)
    exact False.elim ((not_lt_of_ge (clearance_le_dist a i j hn)) (e.symm ▸ h))
  rw [ha, hb] at e
  exact ⟨j, e⟩

private lemma cost_formula (a : Config n) (i : Fin n) :
    (π / radius a i) ^ 2 = 4 * π ^ 2 * (clearance a i)⁻¹ ^ 2 := by
  simp only [radius, div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

lemma point_charge (a : Config n) (b : Config m) (u : Config k)
    (p : Fin n → Fin k) (q : Fin m → Fin k)
    (ha : ∀ i, u (p i) = a i) (hb : ∀ j, u (q j) = b j)
    (cover : ∀ l, (∃ i, p i = l) ∨ ∃ j, q j = l) (hp : Function.Injective p) (i : Fin n) :
    (π / radius u (p i)) ^ 2 ≤ (π / radius a i) ^ 2 + (∑ j, w (a i) (b j)) / 2 := by
  have hn := Finset.sum_nonneg (s := Finset.univ) (fun j _ ↦ w_nonneg (a i) (b j))
  by_cases h : clearance u (p i) = clearance a i
  · rw [cost_formula, h, ← cost_formula]
    exact le_add_of_nonneg_right (by positivity)
  have he := lt_of_le_of_ne (shrinks a u p hp ha i) h
  obtain ⟨j, hj⟩ := closer a b u p q ha hb cover i he
  have hs := Finset.single_le_sum (f := fun l ↦ w (a i) (b l))
    (fun l _ ↦ w_nonneg _ _) (Finset.mem_univ j)
  have hd : ‖a i - b j‖ = clearance u (p i) := by rwa [← dist_eq_norm]
  rw [w, kernel, radialProfile, hd, ite_eq_left (clearance_le_one _ _)] at hs
  rw [cost_formula]
  linarith [sq_nonneg (π / radius a i)]

lemma cross_comm (a : Config n) (b : Config m) : cross w a b = cross w b a := by
  unfold cross
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
    rw [w, w, kernel, kernel, norm_sub_rev]

lemma change_le (a : Config n) (b : Config m) : change a b ≤ cross w a b := by
  have hc : ∀ l : Fin (n + m), (∃ i, Fin.castAdd m i = l) ∨ ∃ j, Fin.natAdd n j = l :=
    Fin.addCases (fun i ↦ Or.inl ⟨i, rfl⟩) (fun j ↦ Or.inr ⟨j, rfl⟩)
  have hl := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
    point_charge a b (Fin.append a b) _ _ (Fin.append_left a b) (Fin.append_right a b)
      hc (Fin.castAdd_injective _ _) i
  have hr := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦
    point_charge b a (Fin.append a b) _ _ (Fin.append_right a b) (Fin.append_left a b)
      (fun l ↦ (hc l).symm) (Fin.natAdd_injective _ _) j
  rw [Finset.sum_add_distrib, ← Finset.sum_div] at hl hr
  have he := cross_comm a b
  unfold cross at he ⊢
  rw [change, kineticSum, kineticSum, kineticSum, Fin.sum_univ_add]
  linarith

lemma change_nonneg {a : Config n} {b : Config m} (hu : Function.Injective (Fin.append a b)) :
    0 ≤ change a b := by
  rw [change, sub_nonneg, kineticSum, kineticSum, kineticSum, Fin.sum_univ_add]
  have h {l : ℕ} (d : Config l) (p : Fin l → Fin (n + m))
      (hp : Function.Injective p) (hd : ∀ i, Fin.append a b (p i) = d i) (i : Fin l) :
      (π / radius d i) ^ 2 ≤ (π / radius (Fin.append a b) (p i)) ^ 2 := by
    have hpos := radius_pos _ hu (p i)
    have hle : radius (Fin.append a b) (p i) ≤ radius d i :=
      div_le_div_of_nonneg_right (shrinks d _ p hp hd i) (by norm_num)
    exact pow_le_pow_left₀ (div_nonneg Real.pi_pos.le (hpos.le.trans hle))
      (div_le_div_of_nonneg_left Real.pi_pos.le hpos hle) _
  exact add_le_add
    (Finset.sum_le_sum fun i _ ↦ h a _ (Fin.castAdd_injective _ _) (Fin.append_left a b) i)
    (Finset.sum_le_sum fun i _ ↦ h b _ (Fin.natAdd_injective _ _) (Fin.append_right a b) i)

end QM.ManyBody.Localization.Interface
end
