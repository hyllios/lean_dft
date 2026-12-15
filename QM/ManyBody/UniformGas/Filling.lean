/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.UniformGas.Search
import QM.ManyBody.UniformGas.Uniform

/-! # Exact filling at integer mass with nonpositive indirect energy -/

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Real
open QM.ManyBody.Localization.Interface

namespace QM.ManyBody.UniformGas

variable {μ ν : Measure X} {M : ℝ}

/-- The intensity can be realized without increasing an upper bound. -/
def Free (μ : Measure X) := ∃ G : Gas, G.density = μ ∧ G.energy ≤ 0

lemma Free.available (h : Free μ) : Available μ := by
  obtain ⟨G, rfl, _⟩ := h
  exact G.available

lemma Free.nonpos (h : Free μ) : search μ ≤ 0 := by
  obtain ⟨G, rfl, hG⟩ := h
  exact G.upper.trans hG

lemma Free.add (h : Free μ) (k : Free ν) : Free (μ + ν) := by
  obtain ⟨G, rfl, hG⟩ := h
  obtain ⟨H, rfl, hH⟩ := k
  exact ⟨G.join H, G.density_join H, by rw [Gas.energy_join]; exact add_nonpos hG hH⟩

lemma free_zero : Free 0 := by
  refine ⟨vacuum.gas, vacuum.uniform.trans Measure.restrict_empty, vacuum_energy.le⟩

lemma Free.copies (h : Free μ) (n : ℕ) : Free ((n : ℝ≥0∞) • μ) := by
  induction n with
  | zero => simpa using free_zero
  | succ n ih => simpa [add_smul] using ih.add h

private lemma one (h : μ univ = 1) (hm : 0 ≤ M) (hb : BoundedBy μ M) : Free μ := by
  let P : Measure (Config 1) := μ.map fun x _ ↦ x
  have he : intensity P = μ := by
    unfold P
    rw [intensity, Measure.sum_fintype, Fintype.sum_unique, Measure.map_map
      (measurable_pi_apply _) (by fun_prop)]
    exact Measure.map_id
  have hc : (cost (n := 1)) = 0 := by funext a; simp [cost, cross, coulomb]
  let G : Gas := {
    n := 1
    P := P
    prob := ⟨by
      unfold P
      rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ, h]⟩
    distinct := ae_of_all _ fun _ ↦ Function.injective_of_subsingleton _
    finite := by rw [hc]; exact integrable_zero _ _ _
    bound := ⟨M, hm, he.symm ▸ hb⟩ }
  refine ⟨G, he, ?_⟩
  have hd : 0 ≤ direct P P := integral_nonneg fun _ ↦ inv_nonneg.mpr (norm_nonneg _)
  change (∫ a, cost a ∂P) / 2 - direct P P / 2 ≤ 0
  rw [hc, integral_zero']
  linarith

/-- Any bounded nonnegative density with integer mass can be filled independently. -/
theorem fill (hm : 0 ≤ M) (hb : BoundedBy μ M) {n : ℕ} (hn : μ univ = n) :
    Free μ := by
  by_cases hz : n = 0
  · have he : μ = 0 := Measure.measure_univ_eq_zero.mp (by simpa [hz] using hn)
    exact he.symm ▸ free_zero
  have hp : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hz
  have hf : (n : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  have hu : ((n : ℝ≥0∞)⁻¹ • μ) univ = 1 := by
    rw [smul_apply, smul_eq_mul, hn, ENNReal.inv_mul_cancel hp hf]
  have hc : BoundedBy ((n : ℝ≥0∞)⁻¹ • μ) M := by
    intro s
    rw [smul_apply, smul_eq_mul]
    refine le_trans (mul_le_of_le_one_left' ?_) (hb s)
    exact ENNReal.inv_le_one.mpr (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz)
  have he := (one hu hm hc).copies n
  rwa [smul_smul, ENNReal.mul_inv_cancel hp hf, one_smul] at he

lemma Available.nonpos (h : Available μ) : search μ ≤ 0 := by
  obtain ⟨G, rfl⟩ := h
  obtain ⟨_, hm, hb⟩ := G.bound
  exact (fill hm hb G.mass).nonpos

/-- Adding an arbitrary admissible residual density can only lower the energy. -/
theorem antitone (h : Available μ) (k : Available ν) (hle : μ ≤ ν) :
    search ν ≤ search μ := by
  obtain ⟨G, rfl⟩ := h
  obtain ⟨H, rfl⟩ := k
  obtain ⟨M, hm, hb⟩ := H.bound
  have hh : Free (H.density - G.density) := by
    refine fill hm (Measure.sub_le.trans hb) (n := H.n - G.n) ?_
    rw [Measure.sub_apply MeasurableSet.univ hle, H.mass, G.mass, ENNReal.natCast_sub]
  have he := subadditive hh.available G.available
  rw [Measure.sub_add_cancel_of_le hle] at he
  exact he.trans (add_le_of_nonpos_left hh.nonpos)

end QM.ManyBody.UniformGas
end
