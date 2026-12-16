/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Continuum.Torus.Grid.Singular.Rate

/-!
# Many-particle inverse-separation repulsion

A finite family of pairs can carry arbitrary nonnegative
couplings. The resolution requirement does not depend on
these couplings or the density.

## Main results

* `pair_sum` computes the extended pointwise limit.
* `pair_limit` gives the strong L¹ Γ-limit.
-/

namespace DFT.Continuum.Torus.Grid.Singular

noncomputable section
open Filter Topology MeasureTheory ForMathlib UnitAddTorus
open DFT.Continuum.Torus.GroundState QM.ManyBody.Torus.Ring
open Finset
open scoped ENNReal Real ComplexConjugate InnerProductSpace

variable {N n spin b : ℕ}

variable {E : Type*} [Fintype E] (i l : E → Fin (n + 1))
    (w : E → ℝ) (hw : ∀ e, 0 ≤ w e)

def pairs (hw : ∀ e, 0 ≤ w e) (j : ℕ) : Potential (n + 1) where
  value := ⟨fun x => ∑ e, w e * (soft (i e) (l e) j).value x,
    continuous_finsetSum _ fun e _ => continuous_const.mul (soft (i e) (l e) j).value.continuous⟩
  nn := fun x => sum_nonneg fun e _ => mul_nonneg (hw e) ((soft (i e) (l e) j).nn x)

lemma pairs_value (j : ℕ) (x : UnitAddTorus (Fin (n + 1))) :
    (pairs i l w hw j).value x = ∑ e, w e * (soft (i e) (l e) j).value x := rfl

lemma pairs_inc : Increasing (pairs i l w hw) := by
  intro x a b h
  simp only [pairs_value]
  exact sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (soft_inc (i e) (l e) x h) (hw e)

theorem pair_sum (x : UnitAddTorus (Fin (n + 1))) :
    potential (pairs i l w hw) x =
      ∑ e, ENNReal.ofReal (w e) * (ENNReal.ofReal (dist (x (i e)) (x (l e))))⁻¹ := by
  have he (e) : Tendsto (fun j => ENNReal.ofReal (w e * (soft (i e) (l e) j).value x))
      atTop (𝓝 (ENNReal.ofReal (w e) * (ENNReal.ofReal (dist (x (i e)) (x (l e))))⁻¹)) := by
    simp_rw [ENNReal.ofReal_mul (hw e), ← repulsion (i e) (l e) x]
    exact ((ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).tendsto _).comp
      (tendsto_atTop_iSup (f := fun j => ENNReal.ofReal ((soft (i e) (l e) j).value x))
        (fun _ _ h => ENNReal.ofReal_le_ofReal (soft_inc (i e) (l e) x h)))
  refine tendsto_nhds_unique
    (tendsto_atTop_iSup (f := fun j => ENNReal.ofReal ((pairs i l w hw j).value x))
      (fun _ _ h => ENNReal.ofReal_le_ofReal (pairs_inc i l w hw x h))) ?_
  refine (tendsto_finsetSum univ fun e _ => he e).congr fun j => ?_
  rw [pairs_value, ENNReal.ofReal_sum_of_nonneg fun e _ =>
    mul_nonneg (hw e) ((soft (i e) (l e) j).nn x)]

lemma pairs_dominated {k : ℕ} (hk : k + 1 < sites b) :
    Dominated (pairs i l w hw) ((∑ e, w e) * 2) k b := by
  refine ⟨mul_nonneg (sum_nonneg fun e _ => hw e) (by norm_num), fun x => ?_, fun x => ?_⟩
  · simp only [pairs_value]
    exact sum_le_sum fun e _ =>
      mul_le_mul_of_nonneg_left (dominates (i e) (l e) hk x) (hw e)
  rw [pairs_value, mul_assoc, sum_mul]
  exact sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (cap (i e) (l e) hk x) (hw e)

theorem pair_limit (spin : ℕ) {k : ℕ → ℕ} (ht : Tendsto k atTop atTop)
    (hk : ∀ᶠ b in atTop, k b + 1 < sites b) :
    Inverse.Approximation (mesh (pairs i l w hw) spin k) (search (pairs i l w hw) spin) :=
  controlled spin (pairs_inc i l w hw) ht (hk.mono fun _ hb => pairs_dominated i l w hw hb)

end

end DFT.Continuum.Torus.Grid.Singular
