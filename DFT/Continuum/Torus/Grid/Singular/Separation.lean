/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Continuum.Torus.Grid.Singular.Integral
import DFT.Continuum.Torus.Grid.Singular.Limit

/-!
# Inverse separation on the ring

The positive softening length is sent to zero. Coincidences
give an infinite multiplication potential in the limit.

## Main results

* `repulsion` computes the extended limit everywhere.
* `soft_limit` gives a simultaneous mesh and softening limit.
-/

namespace DFT.Continuum.Torus.Grid.Singular

noncomputable section
open Filter Topology MeasureTheory ForMathlib UnitAddTorus
open DFT.Continuum.Torus.GroundState QM.ManyBody.Torus.Ring
open scoped ENNReal

variable {n : ℕ} (i l : Fin (n + 1))

def soft (j : ℕ) : Potential (n + 1) where
  value := ⟨fun x => 1 / (dist (x i) (x l) + 1 / ((j : ℝ) + 1)), by
    have h : Continuous (fun x : UnitAddTorus (Fin (n + 1)) =>
        dist (x i) (x l) + 1 / ((j : ℝ) + 1)) :=
      ((continuous_apply i).dist (continuous_apply l)).add continuous_const
    exact continuous_const.div h (fun x => (show 0 < dist (x i) (x l) +
      1 / ((j : ℝ) + 1) by positivity).ne')⟩
  nn := fun x => by
    change 0 ≤ 1 / (dist (x i) (x l) + 1 / ((j : ℝ) + 1))
    positivity

lemma soft_value (j : ℕ) (x : UnitAddTorus (Fin (n + 1))) :
    (soft i l j).value x = 1 / (dist (x i) (x l) + 1 / ((j : ℝ) + 1)) := rfl

theorem soft_inc : Increasing (soft i l) := by
  intro x a b h
  simp only [soft_value]
  exact one_div_le_one_div_of_le (by positivity)
    (add_le_add le_rfl (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right h 1)))

theorem repulsion (x : UnitAddTorus (Fin (n + 1))) :
    potential (soft i l) x = (ENNReal.ofReal (dist (x i) (x l)))⁻¹ := by
  refine tendsto_nhds_unique
    (tendsto_atTop_iSup (f := fun j => ENNReal.ofReal ((soft i l j).value x))
      (fun _ _ h => ENNReal.ofReal_le_ofReal (soft_inc i l x h))) ?_
  simp only [soft_value]
  by_cases h : x i = x l
  · simp only [h, dist_self, zero_add, ENNReal.ofReal_zero, ENNReal.inv_zero,
      one_div, inv_inv]
    exact ENNReal.tendsto_ofReal_atTop.comp
      (tendsto_atTop_mono (f := fun j : ℕ => (j : ℝ)) (fun j => by simp)
        tendsto_natCast_atTop_atTop)
  have hd := dist_pos.mpr h
  have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add (dist (x i) (x l))
  rw [add_zero] at ht
  simpa only [one_div, ENNReal.ofReal_inv_of_pos hd] using
    ENNReal.tendsto_ofReal (ht.inv₀ hd.ne')

theorem soft_limit (spin : ℕ) :
    ∃ J : ℕ → ℕ, Tendsto J atTop atTop ∧ ∀ k : ℕ → ℕ,
      Tendsto k atTop atTop → k ≤ᶠ[atTop] J →
      Inverse.Approximation (mesh (soft i l) spin k) (search (soft i l) spin) :=
  ring_limit (soft_inc i l) spin

end

end DFT.Continuum.Torus.Grid.Singular
