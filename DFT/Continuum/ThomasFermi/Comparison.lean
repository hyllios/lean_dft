/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Continuum.ThomasFermi.MinimumPrinciple

/-!
# Comparison for screened molecular potentials

Temporarily cap each nuclear singularity. For sufficiently small
caps a negative value can occur only where all kernels are unchanged.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology
open QM.ManyBody.LiebOxford (X)

namespace DFT.Continuum.ThomasFermi
noncomputable section

open ForMathlib

variable {ρ σ : X → ℝ} {x : X} {r : ℝ} {K : ℕ} {Z : Fin K → ℝ} {Y : Fin K → X}

variable {a : ℝ}

private def capped (a : ℝ) (Z : Fin K → ℝ) (Y : Fin K → X) (x : X) :=
  ∑ k, Z k * cap a (x - Y k)

private theorem capped_cont (ha : 0 < a) : Continuous (capped a Z Y) := by
  have hc := cap_cont ha
  unfold capped
  fun_prop

private theorem capped_zero (a : ℝ) : Tendsto (capped a Z Y) (cocompact X) (𝓝 0) := by
  have he (k : Fin K) : Tendsto (fun x => Z k * cap a (x - Y k)) (cocompact X) (𝓝 0) := by
    have hu := tendsto_atTop_mono (fun x => le_max_right a ‖Y k - x‖) (far (Y k))
    simpa only [cap, norm_sub_rev (Y k), Pi.inv_apply, mul_zero] using
      hu.inv_tendsto_atTop.const_mul (Z k)
  unfold capped
  simpa only [Finset.sum_const_zero] using
    tendsto_finsetSum Finset.univ (fun k _ => he k)

private theorem capped_eq (hx : ∀ k, a < ‖x - Y k‖) :
    capped a Z Y x = nuclear Z Y x :=
  Finset.sum_congr rfl fun k _ => by rw [cap, max_eq_right (hx k).le, point]

private theorem shell_cap (ha : 0 < a) (hr : 0 < r) (hx : ∀ k, r < ‖x - Y k‖ - a) :
    sphericalAvg (capped a Z Y) x r = capped a Z Y x := by
  have hc := cap_cont ha
  unfold sphericalAvg capped
  rw [integral_finsetSum _ (fun k _ => integrable_of_continuous_sphere (by fun_prop))]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hd : a < ‖x - Y k‖ := by linarith [hx k]
  have hu : r < ‖x - Y k‖ := by linarith [hx k]
  have he (ω : Dir) : cap a (x + r • (ω : X) - Y k) = point (x - Y k + r • (ω : X)) := by
    have hh := norm_sub_norm_le (x - Y k) (-(r • (ω : X)))
    rw [sub_neg_eq_add, norm_neg, norm_smul, unit_norm, Real.norm_of_nonneg hr.le] at hh
    rw [add_sub_right_comm, cap, max_eq_right (by linarith [hx k]), point]
  rw [integral_const_mul, cap, max_eq_right hd.le]
  simp_rw [he]
  exact congrArg (Z k * ·) (exterior hr hu)

private theorem combined (ha : 0 < a) (h : Trial ρ) (k : Trial σ) (hr : 0 < r)
    (hx : ∀ i, r < ‖x - Y i‖ - a)
    (hl : ∀ᵐ y ∂volume, ‖x - y‖ < r → ρ y ≤ σ y) :
    sphericalAvg (fun y => capped a Z Y y + field σ y - field ρ y) x r ≤
      capped a Z Y x + field σ x - field ρ x := by
  have hi (f : X → ℝ) (hf : Continuous f) :
      Integrable (fun ω : Dir => f (x + r • (ω : X))) (sphereMeasure X) :=
    integrable_of_continuous_sphere (by fun_prop)
  have hn := hi (capped a Z Y) (capped_cont ha)
  have he := shell_cap (Z := Z) ha hr hx
  have hu := field_compare h k hr hl
  unfold sphericalAvg at *
  rw [integral_sub (f := fun ω : Dir => capped a Z Y (x + r • (ω : X)) +
    field σ (x + r • (ω : X))) (hn.add (hi _ k.field_cont)) (hi _ h.field_cont),
    integral_add hn (hi _ k.field_cont), he]
  linarith

/-- Screened potentials are ordered if the density order reverses
wherever the proposed potential order fails. -/
theorem comparison (hZ : ∀ i, 0 < Z i) (h : Trial ρ) (k : Trial σ)
    (hs : ∀ᵐ y ∂volume, (∀ i, y ≠ Y i) →
      nuclear Z Y y + field σ y < field ρ y → ρ y ≤ σ y)
    (hx : ∀ i, x ≠ Y i) :
    field ρ x ≤ nuclear Z Y x + field σ x := by
  obtain ⟨C, hC⟩ := h.field_bdd
  have he : ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ i, C < Z i * a⁻¹ :=
    eventually_all.mpr fun i =>
      ((tendsto_inv_nhdsGT_zero.const_mul_atTop (hZ i))).eventually (eventually_gt_atTop C)
  have hd : ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ i, a < ‖x - Y i‖ :=
    eventually_all.mpr fun i => Iio_mem_nhds (norm_sub_pos_iff.mpr (hx i)) |>
      eventually_mem_set.mpr |>.filter_mono nhdsWithin_le_nhds
  obtain ⟨a, ha, he, hd⟩ := (eventually_mem_nhdsWithin.and (he.and hd)).exists
  have ha' : 0 < a := ha
  let F (z : X) := capped a Z Y z + field σ z - field ρ z
  have hf : Continuous F := ((capped_cont ha').add k.field_cont).sub h.field_cont
  have ht : Tendsto F (cocompact X) (𝓝 0) := by
    simpa only [add_zero, sub_zero, F] using
      (((capped_zero (Z := Z) (Y := Y) a).add k.field_zero).sub h.field_zero)
  have away (z : X) (hz : F z < 0) (i : Fin K) : a < ‖z - Y i‖ := by
    by_contra! hle
    have hu : Z i * cap a (z - Y i) ≤ capped a Z Y z :=
      Finset.single_le_sum (f := fun j => Z j * cap a (z - Y j))
        (fun j _ => mul_nonneg (hZ j).le (cap_nn ha' _)) (Finset.mem_univ _)
    rw [cap, max_eq_left hle] at hu
    unfold F at hz
    linarith only [hu, he i, hC z, k.field_nn z, hz]
  suffices 0 ≤ F x by
    unfold F at this
    rw [capped_eq hd] at this
    exact sub_nonneg.mp this
  refine minimum_principle hf ht (fun z hz => ?_) x
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.mp
    ((hf.tendsto z).eventually (gt_mem_nhds hz))
  have hr : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ i, r < ‖z - Y i‖ - a :=
    eventually_all.mpr fun i => nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.mpr (away z hz i)))
  obtain ⟨r, hr', hr⟩ := ((Ioo_mem_nhdsGT hδ : Ioo 0 δ ∈ 𝓝[>] 0) |> eventually_mem_set.mpr
    |>.and hr).exists
  refine ⟨r, hr'.1, combined ha' h k hr'.1 hr ?_⟩
  filter_upwards [hs] with y hy
  intro hdist
  have hfy : F y < 0 := hδ' (by rw [dist_eq_norm, norm_sub_rev]; exact hdist.trans hr'.2)
  have hu := away y hfy
  apply hy (fun i => norm_sub_pos_iff.mp (ha'.trans (hu i)))
  unfold F at hfy
  rw [capped_eq hu] at hfy
  exact sub_neg.mp hfy

end
end DFT.Continuum.ThomasFermi
