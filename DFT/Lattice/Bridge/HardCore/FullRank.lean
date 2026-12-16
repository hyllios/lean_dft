/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.HardCore.Domain

/-!
# Full-rank representatives of local hard-core data

Full rank descends to each local reduction and tensor products of
invertible site matrices have an explicit inverse. This identifies
the strict inequalities needed for finite-temperature inversion.

## Main results

* `local_strict` is the single-site determinant test.
* `full_rank` gives the exact simultaneous criterion.
-/

namespace DFT.Lattice.Bridge.HardCore

noncomputable section
open Matrix QM.ManyBody Finset DFT.Scope
open scoped ComplexOrder

variable {L : ℕ}

theorem local_strict (m : ℝ) (z : ℂ) :
    (site m z).PosDef ↔ ‖z‖^2 < m*(1-m) := by
  constructor
  · intro h
    have hh := ((local_iff m z).mp h.posSemidef).2.2
    apply lt_of_le_of_ne hh
    intro he
    have hn := h.posSemidef.posDef_iff_det_ne_zero.mp h
    exact hn (by rw [site_det, he, sub_self, Complex.ofReal_zero])
  · intro h
    have hp := (local_iff m z).mpr ⟨by nlinarith [sq_nonneg ‖z‖],
      by nlinarith [sq_nonneg ‖z‖],h.le⟩
    rw [hp.posDef_iff_det_ne_zero, site_det]
    exact Complex.ofReal_ne_zero.mpr (sub_pos.mpr h).ne'

lemma reduced_definite {ρ : FockOp L} (h : ρ.PosDef) (i : Fin L) :
    (reduced ρ i).PosDef := by
  apply posDef_sum (s := emptyAt i) ⟨∅,by simp [emptyAt]⟩
  intro u hu
  have hn : i ∉ u := (mem_filter.mp hu).2
  have he : u ≠ insert i u := fun h => hn (h.symm ▸ mem_insert_self i u)
  apply h.submatrix
  intro j k
  fin_cases j <;> fin_cases k <;> simp [he, Ne.symm he]

lemma tensor_one (L : ℕ) : tensor (fun _ : Fin L => 1) = 1 := by
  ext u v
  by_cases h : u = v
  · subst v
    simp [tensor]
  · have hn := (bits L).injective.ne h
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
    simp only [tensor, Matrix.of_apply, Matrix.one_apply, h, ↓reduceIte]
    exact prod_eq_zero (mem_univ i) (by simp [hi])

lemma tensor_definite {R : Fin L → Local} (h : ∀ i, (R i).PosDef) :
    (tensor R).PosDef := by
  have he : tensor R * tensor (fun i => (R i)⁻¹) = 1 := by
    rw [tensor_mul]
    have hi (i : Fin L) : R i * (R i)⁻¹ = 1 := Matrix.mul_nonsing_inv _
      (isUnit_iff_ne_zero.mpr ((h i).posSemidef.posDef_iff_det_ne_zero.mp (h i)))
    simp only [hi, tensor_one]
  rw [(tensor_pos (fun i => (h i).posSemidef)).posDef_iff_det_ne_zero]
  exact det_ne_zero_of_right_inverse he

theorem full_rank (m : Fin L → ℝ) (Φ : Fin L → ℂ) :
    (∃ ρ ∈ densMats, ρ.PosDef ∧ data ρ m Φ) ↔ ∀ i, ‖Φ i‖ ^ 2 < m i * (1 - m i) := by
  constructor
  · rintro ⟨ρ,hρ,hp,hd⟩ i
    rw [← local_strict, reduced_site hρ hd]
    exact reduced_definite hp i
  · intro h
    have hp : (productState m Φ).PosDef :=
      tensor_definite fun i => (local_strict _ _).mpr (h i)
    exact ⟨_,⟨hp.posSemidef,tensor_trace (fun i => site_trace _ _)⟩,hp,product_data m Φ⟩

end

end DFT.Lattice.Bridge.HardCore
