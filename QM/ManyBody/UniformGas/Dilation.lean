/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.UniformGas.Similarity
import QM.ManyBody.UniformGas.Limit

/-! # The uniform gas at general density -/

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Real
open QM.ManyBody.Localization.Interface

namespace QM.ManyBody.UniformGas

open scoped Topology

/-- A physical cube of side length r and lower corner v. -/
def cell (v : X) (r : ℝ) : Set X := {x | ∀ i, (x - v) i ∈ Ioc 0 r}

/-- Constant density s³ on a cube of side length n/s. -/
def block (v : X) (s : ℝ) (n : ℕ) :=
  ENNReal.ofReal (s ^ 3) • volume.restrict (cell v (n / s))

variable (v : X) {s : ℝ} (n : ℕ)

lemma cell_measurable (r : ℝ) : MeasurableSet (cell v r) := by
  simp only [cell, Set.ofPred_forall]
  exact MeasurableSet.iInter fun i ↦ measurableSet_Ioc.preimage
    (show Measurable (fun x : X ↦ (x - v) i) by fun_prop)

lemma cell_volume {r : ℝ} (hr : 0 ≤ r) : volume (cell v r) = ENNReal.ofReal (r ^ 3) := by
  have he : (fun x ↦ x + v) ⁻¹' cell v r = WithLp.ofLp ⁻¹'
      (univ.pi fun _ : Fin 3 ↦ Ioc 0 r) := by
    ext x
    simp [cell, Set.mem_pi]
  have hm : MeasurableSet (univ.pi fun _ : Fin 3 ↦ Ioc 0 r) :=
    MeasurableSet.pi (to_countable _) fun i _ ↦ measurableSet_Ioc
  rw [← (measurePreserving_add_right volume v).measure_preimage
    (cell_measurable v r).nullMeasurableSet, he,
    (PiLp.volume_preserving_ofLp _).measure_preimage hm.nullMeasurableSet, volume_pi_pi]
  simp [Real.volume_Ioc, ENNReal.ofReal_pow hr]

lemma block_map (hs : 0 < s) :
    (volume.restrict (cube n)).map (move s v) = block v s n := by
  have he : (move s v) ⁻¹' cell v (n / s) = cube n := by
    ext x
    simp only [mem_preimage, cell, move, add_sub_cancel_right, PiLp.smul_apply, smul_eq_mul,
      mem_ofPred_eq, cube, box, mem_Ioc]
    exact forall_congr' fun i ↦ by
      rw [inv_mul_eq_div, div_le_div_iff_of_pos_right hs, lt_div_iff₀ hs, zero_mul]
  rw [← he, ← Measure.restrict_map (move_measurable v s) (cell_measurable _ _),
    move_volume v hs, Measure.restrict_smul]
  rfl

lemma cube_available : Available (volume.restrict (cube n)) := by
  obtain ⟨L⟩ := admissible n
  exact ⟨L.gas, L.uniform⟩

lemma block_available (hs : 0 < s) : Available (block v s n) :=
  (block_map v n hs) ▸ (cube_available n).push v hs

lemma block_energy (hs : 0 < s) : search (block v s n) = s * energy (cube n) := by
  rw [← block_map v n hs, similarity v (cube_available n) hs,
    search_uniform (A := cube n) (box_measurable _)]

lemma four_thirds (hs : 0 ≤ s) : (s ^ 3) ^ (4 / 3 : ℝ) = s ^ 4 := by
  rw [← Real.rpow_natCast_mul hs, show (↑(3 : ℕ) : ℝ) * (4 / 3) = ↑(4 : ℕ) by norm_num,
    Real.rpow_natCast]

/-- Divide by the physical volume, allowing the corner to vary arbitrarily. -/
lemma block_identity (hs : 0 < s) :
    search (block v s n) / volume.real (cell v (n / s)) =
      (s ^ 3) ^ (4 / 3 : ℝ) * perVolume n := by
  rw [block_energy v n hs, Measure.real, cell_volume v (by positivity),
    ENNReal.toReal_ofReal (by positivity), four_thirds hs.le, perVolume, div_pow,
    div_div_eq_mul_div]
  ring

theorem general_density (vs : ℕ → X) (hs : 0 < s) :
    (∀ m : ℕ, 0 < m → (s ^ 3) ^ (4 / 3 : ℝ) * bulk ≤
      search (block (vs m) s m) / volume.real (cell (vs m) (m / s))) ∧
    Tendsto (fun m ↦ search (block (vs m) s m) / volume.real (cell (vs m) (m / s)))
      atTop (𝓝 ((s ^ 3) ^ (4 / 3 : ℝ) * bulk)) := by
  simp only [block_identity _ _ hs]
  exact ⟨fun _ hm ↦ mul_le_mul_of_nonneg_left (bulk_le hm) (by positivity),
    thermodynamic.2.2.const_mul _⟩

end QM.ManyBody.UniformGas
end
