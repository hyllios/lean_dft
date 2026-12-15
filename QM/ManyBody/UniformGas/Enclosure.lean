/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.UniformGas.Region
import QM.ManyBody.UniformGas.Dilation

/-! # Enclosing a bounded sample by a cube of integer mass -/

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Real
open QM.ManyBody.Localization.Interface

namespace QM.ManyBody.UniformGas

open scoped Topology

variable {A B : Set X} {c : ℝ} {m : ℕ}

private def core (v : X) (r : ℝ) : Set X := {x | ∀ i, (x - v) i ∈ Ioo 0 r}

private lemma open_core (v : X) (r : ℝ) : IsOpen (core v r) := by
  simp only [core, Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage
    (show Continuous (fun x : X ↦ (x - v) i) by fun_prop)

private lemma core_volume (v : X) {r : ℝ} (hr : 0 ≤ r) :
    volume (core v r) = ENNReal.ofReal (r ^ 3) := by
  have he : (fun x ↦ x + v) ⁻¹' core v r = WithLp.ofLp ⁻¹'
      (univ.pi fun _ : Fin 3 ↦ Ioo 0 r) := by
    ext x
    simp [core, Set.mem_pi]
  have hm : MeasurableSet (univ.pi fun _ : Fin 3 ↦ Ioo 0 r) :=
    MeasurableSet.pi (to_countable _) fun i _ ↦ measurableSet_Ioo
  rw [← (measurePreserving_add_right volume v).measure_preimage
    (open_core v r).measurableSet.nullMeasurableSet, he,
    (PiLp.volume_preserving_ofLp _).measure_preimage hm.nullMeasurableSet, volume_pi_pi]
  simp [Real.volume_Ioo, ENNReal.ofReal_pow hr]

lemma cell_full (v : X) {r : ℝ} (hr : 0 ≤ r) : FullInterior (cell v r) := by
  have hi : core v r ⊆ cell v r := fun _ h i ↦ ⟨(h i).1, (h i).2.le⟩
  have he : volume (cell v r \ core v r) = 0 := by
    rw [measure_sdiff hi (open_core v r).measurableSet.nullMeasurableSet
      (by rw [core_volume v hr]; exact ENNReal.ofReal_ne_top), cell_volume v hr,
      core_volume v hr, tsub_self]
  have hh : ∀ᵐ x, x ∉ cell v r \ core v r := by
    rw [ae_iff]
    simp only [not_not, Set.ofPred_mem_eq]
    exact he
  filter_upwards [hh] with x hx h
  have hx' : x ∈ core v r := by by_contra hn; exact hx ⟨h, hn⟩
  exact mem_of_superset ((open_core v r).mem_nhds hx') hi

lemma enclose (ha : Bornology.IsBounded A) {s : ℝ} (hs : 0 < s) :
    ∃ (v : X) (k : ℕ), 0 < k ∧ A ⊆ cell v (k / s) := by
  obtain ⟨R, hr⟩ := ha.subset_closedBall 0
  obtain ⟨k, hk⟩ := exists_nat_gt ((2 * |R| + 2) * s)
  have hkp : 0 < (k : ℝ) := lt_trans (by positivity) hk
  let v : X := WithLp.toLp 2 fun _ ↦ -(|R| + 1)
  refine ⟨v, k, by exact_mod_cast hkp, ?_⟩
  intro x hx i
  have hx' := hr hx
  rw [Metric.mem_closedBall, dist_zero_right] at hx'
  have hu := (PiLp.norm_apply_le x i).trans (hx'.trans (le_abs_self R))
  rw [Real.norm_eq_abs, abs_le] at hu
  have hb := (lt_div_iff₀ hs).mpr hk
  change x i - -(|R| + 1) ∈ Ioc 0 (k / s)
  constructor <;> linarith

lemma cell_mass (v : X) (k : ℕ) {s : ℝ} (hs : 0 < s) :
    volume.real (cell v (k / s)) * s ^ 3 = k ^ 3 := by
  rw [Measure.real, cell_volume _ (by positivity), ENNReal.toReal_ofReal (by positivity),
    div_pow, div_mul_cancel₀ _ (by positivity)]

lemma complement_profile (ha : MeasurableSet A) (hn : volume (frontier A) = 0)
    {s : ℝ} (hs : 0 < s) (hm : volume.real A * s ^ 3 = m)
    {v : X} {k : ℕ} (hi : A ⊆ cell v (k / s)) :
    Profile (flat (s ^ 3) (cell v (k / s) \ A)) := by
  have hf : volume (cell v (k / s)) ≠ ∞ := by
    rw [cell_volume _ (by positivity)]
    exact ENNReal.ofReal_ne_top
  have hl : m ≤ k ^ 3 := by
    have hu := mul_le_mul_of_nonneg_right (measureReal_mono hi hf) (pow_nonneg hs.le 3)
    rw [hm, cell_mass v k hs] at hu
    exact_mod_cast hu
  refine flat_profile ((cell_measurable _ _).diff ha)
    (ne_top_of_le_ne_top hf (measure_mono sdiff_subset))
    ((cell_full _ (by positivity)).diff hn) (by positivity) (m := k ^ 3 - m) ?_
  rw [measureReal_sdiff hi ha hf, sub_mul, hm, cell_mass v k hs,
    Nat.cast_sub hl, Nat.cast_pow]

end QM.ManyBody.UniformGas
end
