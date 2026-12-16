/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.UniformGas.Shape
import QM.ManyBody.UniformGas.Completion

/-!
# Comparison with nearly uniform densities

## Main results

* `sandwich` proves the bulk limit for arbitrary oscillations of vanishing amplitude.
* `boundary_layers` also allows a moving boundary with asymptotically negligible volume.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Real Topology
open QM.ManyBody.Localization.Interface

namespace QM.ManyBody.UniformGas

/-- A positive-volume sample for the shape theorem. -/
structure Sample (A : Set X) : Prop where
  measurable : MeasurableSet A
  bounded : Bornology.IsBounded A
  boundary : volume (frontier A) = 0
  pos : 0 < volume.real A

variable {A : Set X} {ρ : ℕ → X → ℝ} {a b : ℕ → ℝ} {c : ℝ}

private def reference (A : Set X) (m : ℕ) := dense (flat (volume.real A)⁻¹ A) m

private lemma Sample.available (h : Sample A) (m : ℕ) : Available (reference A m) :=
  (flat_profile h.measurable h.bounded.measure_lt_top.ne (interior_full h.boundary)
    (inv_pos.mpr h.pos).le (m := 1) (by rw [mul_inv_cancel₀ h.pos.ne', Nat.cast_one])).available m

private lemma Sample.rounded (h : Sample A) (ha : Tendsto a atTop (𝓝 c)) (hc : 0 < c)
    (q : ℝ → ℕ) (hq : Tendsto q atTop atTop)
    (hr : Tendsto (fun x ↦ (q x : ℝ) / x) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ ↦ search (reference A (q (a n * volume.real A * n))) /
      (n : ℝ) ^ (4 / 3 : ℝ)) atTop (𝓝 (bulk * (volume.real A * c ^ (4 / 3 : ℝ)))) := by
  have hp := h.pos
  have hu := ha.mul_const (volume.real A)
  have ht := hu.pos_mul_atTop (mul_pos hc hp) tendsto_natCast_atTop_atTop
  have hm := hq.comp ht
  have hl := ((shape h.measurable h.bounded h.boundary (inv_pos.mpr hp)
    (m := 1) (by rw [mul_inv_cancel₀ hp.ne', Nat.cast_one])).1.comp hm)
  have he := (hr.comp ht).mul hu
  rw [one_mul] at he
  have hz := hl.mul (he.rpow_const (p := 4 / 3) (.inr (by norm_num)))
  rw [Real.mul_rpow hc.le hp.le, Real.inv_rpow hp.le, show
    bulk * (volume.real A * (volume.real A ^ (4 / 3 : ℝ))⁻¹) *
      (c ^ (4 / 3 : ℝ) * volume.real A ^ (4 / 3 : ℝ)) =
    bulk * (volume.real A * c ^ (4 / 3 : ℝ)) by field_simp] at hz
  apply hz.congr'
  filter_upwards [ha.eventually_const_lt hc, hm.eventually (eventually_gt_atTop 0),
    eventually_gt_atTop 0] with n hn hq' hn'
  let k := q (a n * volume.real A * n)
  change 0 < k at hq'
  change search (reference A k) / (k : ℝ) ^ (4 / 3 : ℝ) *
    ((k : ℝ) / (a n * volume.real A * n) * (a n * volume.real A)) ^ (4 / 3 : ℝ) = _
  rw [show (k : ℝ) / (a n * volume.real A * n) * (a n * volume.real A) = k / (n : ℝ) by
        field_simp, Real.div_rpow (by positivity) (by positivity)]
  change _ = search (reference A k) / (n : ℝ) ^ (4 / 3 : ℝ)
  field_simp

private lemma dense_mono {f g : X → ℝ} (h : f ≤ᵐ[volume] g) (n : ℕ) :
    dense f n ≤ dense g n := by
  have hu : measure f ≤ measure g :=
    withDensity_mono (h.mono fun _ hx ↦ ENNReal.ofReal_le_ofReal hx)
  intro s
  simp only [dense, smul_apply, smul_eq_mul]
  exact mul_le_mul_right (hu s) _

private lemma weight (A : Set X) (ha : MeasurableSet A) (x : ℝ) (n : ℕ) :
    dense (flat x A) n = ENNReal.ofReal (n * x) • volume.restrict A := by
  rw [dense, flat_measure ha, smul_smul, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]

private lemma rounded_le (h : Sample A) (n : ℕ) {x : ℝ} (hx : 0 < x) :
    reference A ⌊x * volume.real A * n⌋₊ ≤ dense (flat x A) n ∧
    dense (flat x A) n ≤ reference A ⌈x * volume.real A * n⌉₊ := by
  have hp := h.pos
  have he : x * volume.real A * n = n * x * volume.real A := by ring
  unfold reference
  simp only [weight A h.measurable]
  have hl := (div_le_iff₀ hp).mpr ((Nat.floor_le
    (by positivity : 0 ≤ x * volume.real A * n)).trans_eq he)
  have hu := (le_div_iff₀ hp).mpr (he.symm.le.trans (Nat.le_ceil _))
  rw [div_eq_mul_inv] at hl hu
  constructor <;> intro s <;> simp only [smul_apply, smul_eq_mul]
  · exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hl) _
  · exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hu) _

private lemma Sample.upper (h : Sample A) (ha : Tendsto a atTop (𝓝 c)) (hc : 0 < c)
    (hg : ∀ᶠ n in atTop, Available (dense (ρ n) n))
    (hf : ∀ᶠ n in atTop, flat (a n) A ≤ᵐ[volume] ρ n)
    {r : ℝ} (hr : bulk * (volume.real A * c ^ (4 / 3 : ℝ)) < r) :
    ∀ᶠ n in atTop, normalized (ρ n) n < r := by
  have ht := h.rounded ha hc _ tendsto_nat_floor_atTop tendsto_nat_floor_div_atTop
  filter_upwards [hg, hf, ha.eventually_const_lt hc, ht.eventually (gt_mem_nhds hr)]
    with n hn hu hp hq
  have he := antitone (h.available _) hn ((rounded_le h n hp).1.trans (dense_mono hu n))
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right he (by positivity)) hq

private lemma Sample.lower (h : Sample A) (hb : Tendsto b atTop (𝓝 c)) (hc : 0 < c)
    (hg : ∀ᶠ n in atTop, Available (dense (ρ n) n))
    (hf : ∀ᶠ n in atTop, ρ n ≤ᵐ[volume] flat (b n) A)
    {r : ℝ} (hr : r < bulk * (volume.real A * c ^ (4 / 3 : ℝ))) :
    ∀ᶠ n in atTop, r < normalized (ρ n) n := by
  have ht := h.rounded hb hc _ tendsto_nat_ceil_atTop tendsto_nat_ceil_div_atTop
  filter_upwards [hg, hf, hb.eventually_const_lt hc, ht.eventually (lt_mem_nhds hr)]
    with n hn hu hp hq
  have he := antitone hn (h.available _) ((dense_mono hu n).trans (rounded_le h n hp).2)
  exact lt_of_lt_of_le hq (div_le_div_of_nonneg_right he (by positivity))

/-- The order bounds can hold on different samples. The index j may be fixed
before taking the large-particle limit, and the density may vary with n. -/
theorem boundary_layers {I O : ℕ → Set X} {V : ℝ}
    (hi : ∀ j, Sample (I j)) (ho : ∀ j, Sample (O j))
    (hI : Tendsto (fun j ↦ volume.real (I j)) atTop (𝓝 V))
    (hO : Tendsto (fun j ↦ volume.real (O j)) atTop (𝓝 V))
    (ha : Tendsto a atTop (𝓝 c)) (hb : Tendsto b atTop (𝓝 c)) (hc : 0 < c)
    (hg : ∀ᶠ n in atTop, Available (dense (ρ n) n))
    (hl : ∀ j, ∀ᶠ n in atTop, flat (a n) (I j) ≤ᵐ[volume] ρ n)
    (hu : ∀ j, ∀ᶠ n in atTop, ρ n ≤ᵐ[volume] flat (b n) (O j)) :
    Tendsto (fun n ↦ normalized (ρ n) n) atTop (𝓝 (bulk * (V * c ^ (4 / 3 : ℝ)))) := by
  apply tendsto_order.mpr
  constructor
  · intro r hr
    have ht := (hO.mul_const (c ^ (4 / 3 : ℝ))).const_mul bulk
    obtain ⟨j, hj⟩ := (ht.eventually (lt_mem_nhds hr)).exists
    exact (ho j).lower hb hc hg (hu j) hj
  · intro r hr
    have ht := (hI.mul_const (c ^ (4 / 3 : ℝ))).const_mul bulk
    obtain ⟨j, hj⟩ := (ht.eventually (gt_mem_nhds hr)).exists
    exact (hi j).upper ha hc hg (hl j) hj

/-- No regularity of the oscillations is required between the two constant bounds. -/
theorem sandwich (h : Sample A) (ha : Tendsto a atTop (𝓝 c)) (hb : Tendsto b atTop (𝓝 c))
    (hc : 0 < c) (hg : ∀ᶠ n in atTop, Available (dense (ρ n) n))
    (hl : ∀ᶠ n in atTop, flat (a n) A ≤ᵐ[volume] ρ n)
    (hu : ∀ᶠ n in atTop, ρ n ≤ᵐ[volume] flat (b n) A) :
    Tendsto (fun n ↦ normalized (ρ n) n) atTop
      (𝓝 (bulk * (volume.real A * c ^ (4 / 3 : ℝ)))) :=
  boundary_layers (I := fun _ ↦ A) (O := fun _ ↦ A) (fun _ ↦ h) (fun _ ↦ h)
    tendsto_const_nhds tendsto_const_nhds ha hb hc hg (fun _ ↦ hl) (fun _ ↦ hu)

end QM.ManyBody.UniformGas
end
