/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Lattice.Boundary.Variation

/-!
# Finite-range hopping around the end of the chain

At separation s the final s sites wrap to the first s sites.
The fixed-range estimate is independent of the sector and bulk.

## Main results

* `per_site` gives the explicit first absolute moment of the hopping.
* `vanishing` proves that the difference per site goes to zero.
-/

namespace QM.ManyBody.Lattice.Boundary

noncomputable section
open Matrix Real QM.ManyBody.Exchange
open scoped InnerProductSpace

variable {M : ℕ}
open Filter Topology

variable {R : ℕ}

abbrev Wrap (R : ℕ) := Σ k : Fin R, Fin (k.val+1)

def left (h : R < M) (b : Wrap R) : Fin M :=
  ⟨M-(b.1.val+1)+b.2.val,by have := b.2.isLt; have := b.1.isLt; omega⟩

def right (h : R < M) (b : Wrap R) : Fin M :=
  ⟨b.2.val,by have := b.2.isLt; have := b.1.isLt; omega⟩

theorem distinct (h : R < M) (b : Wrap R) : left h b ≠ right h b := by
  intro he
  have he' := congrArg Fin.val he
  simp only [left,right] at he'
  have := b.1.isLt
  omega

def wrap (h : R < M) (t : Fin R → ℝ) :=
  links (left h) (right h) fun b => t b.1

def cost (t : Fin R → ℝ) : ℝ := 2*∑ k, (k.val+1 : ℝ)*|t k|

theorem per_site (h : R < M) {H : Op M} {E F : ℝ} {S : Submodule ℂ (State M)}
    {t : Fin R → ℝ} (he : IsGroundEnergyOn H S E) (hf : IsGroundEnergyOn (H + wrap h t) S F) :
    |F/M-E/M| ≤ cost t/M := by
  unfold wrap at hf
  have hb := closing (i := left h) (j := right h) (t := fun b => t b.1) (distinct h) he hf
  rw [← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  simpa [cost,Wrap,Fintype.sum_sigma] using hb

theorem vanishing (t : Fin R → ℝ) (H : ∀ L, Op L)
    (S : ∀ L, Submodule ℂ (State L)) (E F : ℕ → ℝ)
    (he : ∀ L, R < L → IsGroundEnergyOn (H L) (S L) (E L))
    (hf : ∀ L (h : R < L), IsGroundEnergyOn (H L + wrap h t) (S L) (F L)) :
    Tendsto (fun L => F L/L-E L/L) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (tendsto_const_div_atTop_nhds_zero_nat (cost t))
  filter_upwards [eventually_gt_atTop R] with L hl
  rw [Real.norm_eq_abs]
  exact per_site (t := t) hl (he L hl) (hf L hl)

end

end QM.ManyBody.Lattice.Boundary
