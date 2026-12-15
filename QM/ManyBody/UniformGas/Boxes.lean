/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.UniformGas.Translation

/-! # Half-open boxes and splitting off a translated slab -/

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Real
open QM.ManyBody.Localization.Interface

namespace QM.ManyBody.UniformGas

/-- Axis-parallel boxes, allowing zero widths. -/
def box (d : Fin 3 → ℕ) : Set X := {x | ∀ i, x i ∈ Ioc 0 (d i : ℝ)}

def cube (n : ℕ) := box (fun _ ↦ n)

private lemma as_pi (d : Fin 3 → ℕ) :
    box d = WithLp.ofLp ⁻¹' (univ.pi fun i ↦ Ioc 0 (d i : ℝ)) := by
  ext x
  simp [box, Set.mem_pi]

lemma box_measurable (d : Fin 3 → ℕ) : MeasurableSet (box d) := by
  rw [as_pi]
  exact (MeasurableSet.pi (to_countable _) fun i _ ↦ measurableSet_Ioc).preimage
    (PiLp.volume_preserving_ofLp _).measurable

lemma volume_box (d : Fin 3 → ℕ) : volume (box d) = ∏ i, (d i : ℝ≥0∞) := by
  have hm : MeasurableSet (univ.pi fun i ↦ Ioc 0 (d i : ℝ)) :=
    MeasurableSet.pi (to_countable _) fun i _ ↦ measurableSet_Ioc
  rw [as_pi, (PiLp.volume_preserving_ofLp _).measure_preimage hm.nullMeasurableSet,
    volume_pi_pi]
  simp [Real.volume_Ioc]

lemma volume_cube (n : ℕ) : volume (cube n) = (n : ℝ≥0∞) ^ 3 := by
  simp [cube, volume_box]

lemma particle_count (n : ℕ) (L : Law (cube n)) : L.n = n ^ 3 := by
  have he := L.particles.symm.trans (volume_cube n)
  exact_mod_cast he

variable (d : Fin 3 → ℕ) (i : Fin 3) (k l : ℕ)

/-- Region with a chosen width in one direction. -/
def slab := box (Function.update d i k)

def offset : X := EuclideanSpace.single i (k : ℝ)

lemma mem_slab (x : X) : x ∈ slab d i k ↔
    x i ∈ Ioc 0 (k : ℝ) ∧ ∀ j, j ≠ i → x j ∈ Ioc 0 (d j : ℝ) := by
  constructor
  · intro hx
    exact ⟨by simpa using hx i, fun j hj ↦ by simpa [hj] using hx j⟩
  · rintro ⟨hx, h⟩ j
    by_cases hj : j = i
    · simpa [hj] using hx
    · simpa [hj] using h j hj

lemma mem_translated (x : X) : x ∈ translate (offset i k) (slab d i l) ↔
    x i ∈ Ioc (k : ℝ) ((k : ℝ) + l) ∧ ∀ j, j ≠ i → x j ∈ Ioc 0 (d j : ℝ) := by
  rw [translate, mem_preimage, mem_slab]
  simp only [offset, PiLp.sub_apply, PiLp.single_apply, ↓reduceIte, mem_Ioc]
  refine and_congr (by constructor <;> rintro ⟨_, _⟩ <;> constructor <;> linarith) ?_
  exact forall_congr' fun j ↦ imp_congr_right fun hj ↦ by simp [hj]

lemma split : slab d i (k + l) =
    slab d i k ∪ translate (offset i k) (slab d i l) := by
  ext x
  rw [mem_union, mem_translated, mem_slab, mem_slab, Nat.cast_add, ← or_and_right]
  refine and_congr ?_ Iff.rfl
  simp only [mem_Ioc]
  constructor
  · intro h
    exact (le_or_gt (x i) k).imp (fun hx ↦ ⟨h.1, hx⟩) (fun hx ↦ ⟨hx, h.2⟩)
  · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
    · exact ⟨hx, hy.trans (le_add_of_nonneg_right (by positivity))⟩
    · exact ⟨lt_of_le_of_lt (by positivity) hx, hy⟩

lemma separate : Disjoint (slab d i k) (translate (offset i k) (slab d i l)) := by
  refine Set.disjoint_left.mpr fun x hx hy ↦ ?_
  rw [mem_slab] at hx
  rw [mem_translated] at hy
  exact hy.1.1.not_ge hx.1.2

lemma zero_slab : slab d i 0 = ∅ := by
  ext x
  simp [mem_slab]

end QM.ManyBody.UniformGas
end
