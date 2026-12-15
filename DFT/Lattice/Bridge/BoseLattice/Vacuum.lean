/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.BoseLattice.Domain
import DFT.Lattice.Bridge.BoseLattice.Modes
import DFT.Lattice.Bridge.BoseSqueezing

/-!
# A joint displaced squeezed vacuum on any finite lattice

## Main results

* `exists_vacuum` constructs a product in the common ladder domain.
* `unique_vacuum` rules out any independent joint vacuum.
-/

namespace DFT.Lattice.Bridge.BoseLattice.Paired

open QM.ManyBody.BoseMode
open scoped InnerProductSpace ComplexConjugate ComplexOrder
noncomputable section

variable {ι : Type*} [DecidableEq ι]

omit [DecidableEq ι] in
lemma tensor_mem [Fintype ι] (u : ι → Ladder) :
    Memℓp (fun m : ι → ℕ ↦ ∏ i, u i (m i)) 2 := by
  apply (memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)).mpr
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, norm_prod, Finset.prod_pow] using
    (product_sum (fun i n ↦ sq_nonneg ‖u i n‖) (fun i ↦ Actions.norm_sum (u i))).summable

/-- Product of one-mode amplitudes. -/
def tensor [Fintype ι] (u : ι → Ladder) : Space ι := ⟨_, tensor_mem u⟩

omit [DecidableEq ι] in
lemma tensor_unit [Fintype ι] {u : ι → Ladder} (hu : ∀ i, ‖u i‖ = 1) : ‖tensor u‖ = 1 := by
  have he : ‖tensor u‖ ^ 2 = 1 := by
    apply (norm_sum _).unique
    simpa [tensor, norm_prod, Finset.prod_pow, hu] using
      product_sum (fun i n ↦ sq_nonneg ‖u i n‖) (fun i ↦ Actions.norm_sum (u i))
  nlinarith [norm_nonneg (tensor u)]

section
variable [Fintype ι]

lemma insert_factor (u : ι → Ladder) (i : ι) (a : Ladder) (m : ι → ℕ) :
    tensor (Function.update u i a) m =
      a (m i) * ∏ j ∈ Finset.univ.erase i, u j (m j) := by
  change (∏ j, Function.update u i a j (m j)) = _
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

lemma factor (u : ι → Ladder) (i : ι) (m : ι → ℕ) :
    tensor u (inc i m) = u i (m i + 1) * ∏ j ∈ Finset.univ.erase i, u j (m j) := by
  change (∏ j, u j (inc i m j)) = _
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), inc_self]
  congr 1
  exact Finset.prod_congr rfl fun j hj ↦ by rw [inc_other (Finset.ne_of_mem_erase hj)]

end

/-- Source before multiplying by the positive weight matrix. -/
def offset (t : ι → ℝ) (φ : ι → ℂ) (i : ι) := φ i - t i * conj (φ i)

/-- The shifted mode, with normalization absorbed into the energy matrix. -/
def mode (t : ι → ℝ) (φ : ι → ℂ) (v : State ι) (i : ι) : Space ι :=
  v.y i - (t i : ℂ) • v.z i - offset t φ i • v.x

variable {t : ι → ℝ} {φ : ι → ℂ}

/-- Product of shifted squeezed states in the original site number basis. -/
theorem exists_vacuum [Finite ι] (ht : ∀ i, 0 ≤ t i) (hl : ∀ i, t i < 1) (φ : ι → ℂ) :
    ∃ v : State ι, ‖v.x‖ = 1 ∧ ∀ i, mode t φ v i = 0 := by
  let := Fintype.ofFinite ι
  choose x y z hg he using fun i ↦ BoseMode.Squeezed.exists_ground (ht i) (hl i) (φ i)
  have ha (i : ι) := (hg i).1
  let v : State ι := {
    x := tensor x
    y := fun i ↦ tensor (Function.update x i (y i))
    z := fun i ↦ tensor (Function.update x i (z i))
    down := by
      intro i m
      rw [insert_factor, (ha i).lower_entry, factor, mul_assoc]
    up := by
      intro i m
      rw [factor, Function.update_self, (ha i).raise_entry, Nat.add_sub_cancel,
        Nat.cast_add, Nat.cast_one, mul_assoc]
      have h := insert_factor x i (x i) m
      rw [Function.update_eq_self] at h
      rw [h]
      congr 2
      exact Finset.prod_congr rfl fun j hj ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    empty := by
      intro i m hm
      simp [insert_factor, (ha i).raise_entry, hm] }
  refine ⟨v, tensor_unit (fun i ↦ (hg i).2.1), fun i ↦ ?_⟩
  have h := he i
  rw [BoseMode.Squeezed.energy, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at h
  have hh := insert_factor x i (x i)
  rw [Function.update_eq_self] at hh
  apply lp.ext
  funext m
  have hk := congrArg (fun a : Ladder ↦ a (m i)) h
  simp only [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at hk
  simp only [mode, v, offset, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul, insert_factor, hh, lp.coeFn_zero, Pi.zero_apply]
  linear_combination (∏ j ∈ Finset.univ.erase i, x j (m j)) * hk

private lemma total_inc [Fintype ι] (i : ι) (m : ι → ℕ) :
    ∑ j, inc i m j = (∑ j, m j) + 1 := by
  simp [inc, Finset.sum_add_distrib, Pi.single_apply]

private lemma recurrence {v : State ι} (hv : ∀ i, mode t φ v i = 0)
    (i : ι) (m : ι → ℕ) :
    (Real.sqrt (m i + 1 : ℝ) : ℂ) * v.x (inc i m) =
      (t i : ℂ) * v.z i m + offset t φ i * v.x m := by
  have he := congrArg (fun a : Space ι ↦ a m) (hv i)
  simp only [mode, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    lp.coeFn_zero, Pi.zero_apply, v.down] at he
  linear_combination he

private lemma determined [Finite ι] {v w : State ι} (hv : ∀ i, mode t φ v i = 0)
    (hw : ∀ i, mode t φ w i = 0) {a : ℂ} (ha : w.x 0 = a * v.x 0) :
    w.x = a • v.x := by
  let := Fintype.ofFinite ι
  have hu (N : ℕ) (m : ι → ℕ) (hm : ∑ j, m j ≤ N) : w.x m = a * v.x m := by
    induction N using Nat.strong_induction_on generalizing m with
    | ind N ih =>
      by_cases hz : m = 0
      · exact hz.symm ▸ ha
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
      obtain ⟨n, rfl⟩ := predecessor i m hi
      rw [total_inc] at hm
      have hn := ih _ hm n le_rfl
      have hc : w.z i n = a * v.z i n := by
        by_cases he : n i = 0
        · rw [w.empty i n he, v.empty i n he, mul_zero]
        obtain ⟨l, rfl⟩ := predecessor i n he
        rw [total_inc] at hm
        rw [w.up, v.up, ih _ (by omega : ∑ j, l j < N) l le_rfl, mul_left_comm]
      apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr
        (Real.sqrt_pos_of_pos (by positivity : 0 < (n i + 1 : ℝ))).ne')
      rw [recurrence hw, mul_left_comm _ a, recurrence hv, hn, hc]
      ring
  exact lp.ext (funext fun m ↦ hu _ m le_rfl)

theorem unique_vacuum [Finite ι] {v w : State ι} (hv : ∀ i, mode t φ v i = 0) (hn : ‖v.x‖ = 1)
    (hw : ∀ i, mode t φ w i = 0) (hm : ‖w.x‖ = 1) :
    ∃ a : ℂ, ‖a‖ = 1 ∧ w.x = a • v.x := by
  have h0 : v.x 0 ≠ 0 := by
    intro he
    have hh := determined hv hv (a := 0) (by simp [he])
    rw [zero_smul] at hh
    simp [hh] at hn
  have he := determined hv hw (a := w.x 0 / v.x 0) (div_mul_cancel₀ _ h0).symm
  exact ⟨_, by simpa [norm_smul, hn, hm] using congrArg norm he.symm, he⟩

end
end DFT.Lattice.Bridge.BoseLattice.Paired
