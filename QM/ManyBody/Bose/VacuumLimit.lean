/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.ManyBody.Bose.Cutoff
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Fock norm convergence of finite-mode squeezed vacua

## Main results

* `vacuum_limit` gives convergence over the directed set of finite mode sets.
-/

noncomputable section

namespace QM.ManyBody.BoseMode.Squeezing

open Filter Topology Real
open scoped InnerProductSpace ComplexConjugate

variable {ι : Type} {t : ι → ℝ} {κ : ℝ}

abbrev Fock (ι : Type) := lp (fun _ : Config ι ↦ ℂ) 2

def vector {ψ : Config ι → ℂ} (h : UnitState ψ) : Fock ι :=
  ⟨ψ, (memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)).mpr
    (by simpa using HasSum.summable h)⟩

open Classical in
private lemma raw_cut (S : Finset ι) (m : Config ι) :
    raw (cut t S) m = if m.support ⊆ S then raw t m else 0 := by
  classical
  split
  next h =>
    exact Finset.prod_congr rfl fun i hi ↦ by simp [cut, h hi]
  next h =>
    obtain ⟨i, hi, hn⟩ := Finset.not_subset.mp h
    refine Finset.prod_eq_zero hi ?_
    have hm := Finsupp.mem_support_iff.mp hi
    simp only [cut, ite_eq_right hn]
    cases hh : m i with
    | zero => contradiction
    | succ n => cases n <;> simp [coeff]

private lemma norm_state_le (t : ι → ℝ) (m : Config ι) : ‖state t m‖ ≤ ‖raw t m‖ := by
  rw [state, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (sqrt_nonneg _)]
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  by_cases hs : Summable (fun m ↦ ‖raw t m‖ ^ 2)
  · have h : 1 ≤ weight t := by
      simpa [weight] using hs.le_tsum 0 (fun _ _ ↦ sq_nonneg _)
    exact inv_le_one_of_one_le₀ (one_le_sqrt.mpr h)
  · simp [weight, tsum_eq_zero_of_not_summable hs]

theorem vacuum_limit (ht : ∀ i, 0 ≤ t i) (hu : ∀ i, t i ≤ κ)
    (hk : κ < 1) (hs : Summable fun i ↦ t i ^ 2) :
    Tendsto (fun S ↦ vector (cut_vacuum ht hu hk S).2) atTop
      (𝓝 (vector (state_vacuum ht hu hk hs).2)) := by
  classical
  have hr := product_summable ht hu hk hs
  have he (m : Config ι) : ∀ᶠ S : Finset ι in atTop, raw (cut t S) m = raw t m := by
    filter_upwards [eventually_ge_atTop m.support] with S hS
    rw [raw_cut, ite_eq_left hS]
  have hb (S : Finset ι) (m : Config ι) : ‖raw (cut t S) m‖ ≤ ‖raw t m‖ := by
    rw [raw_cut]
    split <;> simp
  have hw : Tendsto (fun S ↦ weight (cut t S)) atTop (𝓝 (weight t)) := by
    apply tendsto_tsum_of_dominated_convergence hr
    · exact fun m ↦ tendsto_const_nhds.congr' ((he m).mono fun _ e ↦ by simp only [e])
    · exact Eventually.of_forall fun S m ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hb S m) 2
  have hp : 0 < weight t := hr.tsum_pos (fun _ ↦ sq_nonneg _) 0 (by simp)
  have hc (m) : Tendsto (fun S ↦ state (cut t S) m) atTop (𝓝 (state t m)) :=
    (hw.sqrt.ofReal.inv₀ (by exact_mod_cast (sqrt_pos.2 hp).ne')).mul
      (tendsto_const_nhds.congr' ((he m).mono fun _ e ↦ e.symm))
  let f := fun S m ↦ ‖state (cut t S) m - state t m‖ ^ 2
  have hf : Tendsto (fun S ↦ ∑' m, f S m) atTop (𝓝 (∑' _ : Config ι, (0 : ℝ))) := by
    apply tendsto_tsum_of_dominated_convergence (hr.mul_left 4)
    · intro m
      simpa [f] using (((hc m).sub_const (state t m)).norm.pow 2)
    · refine Eventually.of_forall fun S m ↦ ?_
      unfold f
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h := (norm_sub_le (state (cut t S) m) (state t m)).trans
        (add_le_add ((norm_state_le _ _).trans (hb S m)) (norm_state_le _ _))
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) h 2]
  rw [tsum_zero] at hf
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  rw [← sqrt_zero]
  refine hf.sqrt.congr' (Eventually.of_forall fun S ↦ ?_)
  let v := vector (cut_vacuum ht hu hk S).2 - vector (state_vacuum ht hu hk hs).2
  have hv : ‖v‖ ^ 2 = ∑' m, f S m := by
    change ‖v‖ ^ 2 = ∑' m, ‖v m‖ ^ 2
    simpa using lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ENNReal).toReal) v
  rw [← hv, sqrt_sq (norm_nonneg _)]

end QM.ManyBody.BoseMode.Squeezing
