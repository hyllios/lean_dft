/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.BoseMode

/-!
# Removing a source before and after the volume limit

Keep the mean particle density of a single macroscopic Bose mode fixed.
The physical source is the volume square root times a field of magnitude
`h` and fixed phase. The gap is adjusted to enforce the mean density.

## Main results

* `exists_unique_gap` solves the Gibbs number equation at finite volume.
* `source_first` and `volume_first` give the distinct inner limits.
* `order_of_limits` compares the two iterated limits.
-/

namespace DFT.Lattice.Bridge.BoseMode

open QM.ManyBody.BoseMode Filter Topology Set
noncomputable section

/-- Density of the macroscopic mode. -/
def density (β V h ε : ℝ) := (h / ε) ^ 2 + depletion β ε / V

variable {β V h ρ x y : ℝ}

private lemma decreasing (hb : 0 < β) (hv : 0 < V) (hh : 0 ≤ h) :
    StrictAntiOn (density β V h) (Ioi 0) := by
  intro x hx y _ hxy
  exact add_lt_add_of_le_of_lt (pow_le_pow_left₀ (div_nonneg hh (le_trans hx.le hxy.le))
    (div_le_div_of_nonneg_left hh hx hxy.le) 2)
    (div_lt_div_of_pos_right (depletion_lt hb hx hxy) hv)

private lemma density_to_zero (hb : 0 < β) (V h : ℝ) :
    Tendsto (density β V h) atTop (𝓝 0) := by
  have hd := depletion_decay hb
  unfold density
  simpa using ((tendsto_id.const_div_atTop h).pow 2).add (hd.div_const V)

/-- The applied source and target density pick out one stable gap. -/
theorem exists_unique_gap (hb : 0 < β) (hv : 0 < V) (hr : 0 < ρ) (hh : 0 ≤ h) :
    ∃! ε, 0 < ε ∧ density β V h ε = ρ := by
  let a := gap β (V * ρ)
  have ha : 0 < a := gap_pos hb (mul_pos hv hr)
  have hl : ρ ≤ density β V h a := by
    have hd : V * ρ = depletion β a := (inverse_depletion hb (mul_pos hv hr)).mpr rfl
    rw [density, ← hd, mul_div_cancel_left₀ _ hv.ne']
    exact le_add_of_nonneg_left (sq_nonneg _)
  obtain ⟨b, hab, hu⟩ := ((eventually_ge_atTop a).and
    ((density_to_zero hb V h).eventually (gt_mem_nhds hr))).exists
  have hc : ContinuousOn (density β V h) (Icc a b) := by
    intro x hx
    have hp := ha.trans_le hx.1
    have hn := (depletion_den_pos hb hp).ne'
    unfold density depletion
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  obtain ⟨ε, hε, he⟩ := intermediate_value_Icc' hab hc (show ρ ∈ _ from ⟨hu.le, hl⟩)
  have hp := ha.trans_le hε.1
  refine ⟨ε, ⟨hp, he⟩, ?_⟩
  rintro y ⟨hy, he'⟩
  exact (decreasing hb hv hh).injOn hy hp (he'.trans he.symm)

/-- Positive solution on the physical parameter range, zero elsewhere. -/
def modeGap (β ρ V h : ℝ) : ℝ :=
  if H : 0 < β ∧ 0 < V ∧ 0 < ρ ∧ 0 ≤ h then
    (exists_unique_gap H.1 H.2.1 H.2.2.1 H.2.2.2).exists.choose
  else 0

/-- Condensate amplitude per square root of volume, along the source phase. -/
def amplitude (β ρ V h : ℝ) := h / modeGap β ρ V h

lemma number_equation (hb : 0 < β) (hv : 0 < V) (hr : 0 < ρ) (hh : 0 ≤ h) :
    0 < modeGap β ρ V h ∧
    amplitude β ρ V h ^ 2 + depletion β (modeGap β ρ V h) / V = ρ := by
  unfold amplitude modeGap
  rw [dite_eq_left (show 0 < β ∧ 0 < V ∧ 0 < ρ ∧ 0 ≤ h from ⟨hb, hv, hr, hh⟩)]
  exact (exists_unique_gap hb hv hr hh).exists.choose_spec

/-- The intensive number equation is realized by the original untruncated Gibbs sums. -/
theorem thermal_mode (hb : 0 < β) (hv : 0 < V) (hr : 0 < ρ) (hh : 0 ≤ h)
    {u : ℂ} (hu : ‖u‖ = 1) :
    Thermal β (modeGap β ρ V h) ((Real.sqrt V * h : ℝ) • u) (V * ρ)
      ((Real.sqrt V * amplitude β ρ V h : ℝ) • u) := by
  obtain ⟨he, hn⟩ := number_equation hb hv hr hh
  apply (thermal_iff hb he).mpr
  constructor
  · rw [norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt hv.le]
    field_simp at hn
    linarith
  · rw [← smul_eq_mul (modeGap β ρ V h : ℂ), Complex.coe_smul, smul_smul]
    congr 1
    unfold amplitude
    field_simp

lemma zero_field (hb : 0 < β) (hv : 0 < V) (hr : 0 < ρ) :
    modeGap β ρ V 0 = gap β (V * ρ) ∧ amplitude β ρ V 0 = 0 := by
  obtain ⟨_, hn⟩ := number_equation hb hv hr (le_refl 0)
  have hz : amplitude β ρ V 0 = 0 := zero_div _
  rw [hz, zero_pow (by decide : 2 ≠ 0), zero_add, div_eq_iff hv.ne', mul_comm ρ] at hn
  exact ⟨(inverse_depletion hb (mul_pos hv hr)).mp hn.symm, hz⟩

private lemma gap_floor (hb : 0 < β) (hv : 0 < V) (hr : 0 < ρ) (hh : 0 ≤ h) :
    gap β (V * ρ) ≤ modeGap β ρ V h := by
  obtain ⟨he, hn⟩ := number_equation hb hv hr hh
  by_contra! hc
  have hd := depletion_lt hb he hc
  rw [← (inverse_depletion hb (mul_pos hv hr)).mpr rfl] at hd
  have hlt : ρ < depletion β (modeGap β ρ V h) / V := (lt_div_iff₀' hv).mpr hd
  linarith [sq_nonneg (amplitude β ρ V h)]

/-- At fixed volume the amplitude vanishes when the applied field is removed. -/
theorem source_first (hb : 0 < β) (hv : 0 < V) (hr : 0 < ρ) :
    Tendsto (amplitude β ρ V) (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun h => h / gap β (V * ρ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (tendsto_id.mono_left
      (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi 0))).div_const (gap β (V * ρ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · filter_upwards [self_mem_nhdsWithin] with h hh
    exact div_nonneg (le_of_lt hh) (number_equation hb hv hr (le_of_lt hh)).1.le
  · filter_upwards [self_mem_nhdsWithin] with h hh
    exact div_le_div_of_nonneg_left (le_of_lt hh) (gap_pos hb (mul_pos hv hr))
      (gap_floor hb hv hr (le_of_lt hh))

private lemma gap_source (hb : 0 < β) (hv : 0 < V) (hr : 0 < ρ) (hh : 0 < h) :
    h / Real.sqrt ρ ≤ modeGap β ρ V h := by
  obtain ⟨he, hn⟩ := number_equation hb hv hr hh.le
  have hd : 0 < depletion β (modeGap β ρ V h) / V :=
    div_pos (inv_pos.mpr (depletion_den_pos hb he)) hv
  have ha : amplitude β ρ V h ≤ Real.sqrt ρ :=
    (Real.le_sqrt (show 0 ≤ amplitude β ρ V h from (div_pos hh he).le) hr.le).mpr (by linarith)
  exact (div_le_iff₀ (Real.sqrt_pos_of_pos hr)).mpr ((div_le_iff₀' he).mp ha)

/-- For fixed positive source, only a vanishing density is outside the coherent mode. -/
theorem volume_first (hb : 0 < β) (hr : 0 < ρ) (hh : 0 < h) :
    Tendsto (fun V => amplitude β ρ V h) atTop (𝓝 (Real.sqrt ρ)) := by
  have ht : Tendsto (fun V => depletion β (modeGap β ρ V h) / V) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_id.const_div_atTop (depletion β (h / Real.sqrt ρ)))
    · filter_upwards [eventually_gt_atTop 0] with V hv
      have he := (number_equation hb hv hr hh.le).1
      exact (div_pos (inv_pos.mpr (depletion_den_pos hb he)) hv).le
    · filter_upwards [eventually_gt_atTop 0] with V hv
      have hx := div_pos hh (Real.sqrt_pos_of_pos hr)
      apply div_le_div_of_nonneg_right _ hv.le
      rcases (gap_source hb hv hr hh).eq_or_lt with he | he
      · exact le_of_eq (congrArg (depletion β) he.symm)
      · exact (depletion_lt hb hx he).le
  have hs := ((tendsto_const_nhds (x := ρ)).sub ht).sqrt
  rw [sub_zero] at hs
  apply hs.congr'
  filter_upwards [eventually_gt_atTop 0] with V hv
  obtain ⟨he, hn⟩ := number_equation hb hv hr hh.le
  rw [← eq_sub_iff_add_eq.mpr hn]
  exact Real.sqrt_sq (div_pos hh he).le

theorem gap_limit (hb : 0 < β) (hr : 0 < ρ) (hh : 0 < h) :
    Tendsto (fun V => modeGap β ρ V h) atTop (𝓝 (h / Real.sqrt ρ)) := by
  apply ((tendsto_const_nhds (x := h)).div (volume_first hb hr hh)
    (Real.sqrt_pos_of_pos hr).ne').congr'
  filter_upwards with V
  change h / (h / modeGap β ρ V h) = _
  rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ hh.ne']

/-- At fixed positive density the two orders give distinct amplitudes. -/
theorem order_of_limits (hb : 0 < β) (hr : 0 < ρ) :
    Tendsto (fun V => limUnder (𝓝[>] 0) (amplitude β ρ V)) atTop (𝓝 0) ∧
    Tendsto (fun h => limUnder atTop (fun V => amplitude β ρ V h))
      (𝓝[>] 0) (𝓝 (Real.sqrt ρ)) ∧ 0 < Real.sqrt ρ := by
  refine ⟨tendsto_const_nhds.congr' ?_, tendsto_const_nhds.congr' ?_, Real.sqrt_pos_of_pos hr⟩
  · filter_upwards [eventually_gt_atTop 0] with V hv
    exact (source_first hb hv hr).limUnder_eq.symm
  · filter_upwards [self_mem_nhdsWithin] with h hh
    exact (volume_first hb hr hh).limUnder_eq.symm

private lemma intensive_diff (hv : 0 < V) (ρ : ℝ) (z : ℂ) :
    V * ρ - ‖Real.sqrt V • z‖ ^ 2 = V * (ρ - ‖z‖ ^ 2) := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg V), mul_pow,
    Real.sq_sqrt hv.le, mul_sub]

/-- Invert the total density and amplitude per square root of volume. -/
theorem intensive_inverse (hb : 0 < β) (hv : 0 < V) {ε : ℝ} {j z : ℂ} :
    Thermal β ε (Real.sqrt V • j) (V * ρ) (Real.sqrt V • z) ↔
      0 < ρ - ‖z‖ ^ 2 ∧ ε = gap β (V * (ρ - ‖z‖ ^ 2)) ∧ j = ε • z := by
  rw [thermal_inverse hb, intensive_diff hv, mul_pos_iff_of_pos_left hv,
    ← smul_eq_mul (ε : ℂ), Complex.coe_smul, smul_comm ε (Real.sqrt V),
    (smul_right_injective ℂ (Real.sqrt_pos_of_pos hv).ne').eq_iff]

/-- At the ordered endpoint there is a stable ground representation and
no stable finite-volume Gibbs representation. -/
theorem endpoint (hb : 0 < β) (hv : 0 < V) {z : ℂ} (hz : ‖z‖ ^ 2 = ρ) :
    (∃ ε η, Ground ε η (V * ρ) (Real.sqrt V • z)) ∧
    ¬ ∃ ε η, Thermal β ε η (V * ρ) (Real.sqrt V • z) := by
  have he := intensive_diff hv ρ z
  rw [hz, sub_self, mul_zero, sub_eq_zero] at he
  rw [ground_range, thermal_range hb]
  exact ⟨he, he.le.not_gt⟩

private lemma scaled_log {d : ℝ} (hd : 0 < d) :
    Tendsto (fun V : ℝ => V * Real.log (1 + (V * d)⁻¹)) atTop (𝓝 d⁻¹) := by
  have ht : Tendsto (fun V : ℝ => (d + V⁻¹)⁻¹) atTop (𝓝 d⁻¹) := by
    simpa using ((tendsto_inv_atTop_zero (𝕜 := ℝ)).const_add d).inv₀
      (by simpa using hd.ne')
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop 0] with V hv
    have hp : 0 < 1 + (V * d)⁻¹ := by positivity
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
      (Real.one_sub_inv_le_log_of_pos hp) hv.le)
    field_simp
    ring
  · filter_upwards [eventually_gt_atTop 0] with V hv
    have hp : 0 < 1 + (V * d)⁻¹ := by positivity
    refine le_trans (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hp) hv.le) ?_
    rw [add_sub_cancel_left]
    exact le_of_eq (by field_simp)

/-- At fixed intensive data with positive depletion, both inverse fields
are of order inverse volume, with explicit coefficients. -/
theorem inverse_limits (hb : 0 < β) {z : ℂ} {ε : ℝ → ℝ} {j : ℝ → ℂ}
    (h : ∀ V : ℝ, 0 < V →
      Thermal β (ε V) (Real.sqrt V • j V) (V * ρ) (Real.sqrt V • z)) :
    let d := ρ - ‖z‖ ^ 2
    0 < d ∧ Tendsto (fun V => V * ε V) atTop (𝓝 (β * d)⁻¹) ∧
      Tendsto (fun V => V • j V) atTop (𝓝 ((β * d)⁻¹ • z)) := by
  intro d
  have hd : 0 < d := ((intensive_inverse hb one_pos).mp (h 1 one_pos)).1
  have hg : Tendsto (fun V => V * ε V) atTop (𝓝 (β * d)⁻¹) := by
    rw [mul_inv_rev, ← div_eq_mul_inv]
    apply ((scaled_log hd).div_const β).congr'
    filter_upwards [eventually_gt_atTop 0] with V hv
    rw [((intensive_inverse hb hv).mp (h V hv)).2.1, gap, ← mul_div_assoc]
  refine ⟨hd, hg, (hg.smul (tendsto_const_nhds (x := z))).congr' ?_⟩
  filter_upwards [eventually_gt_atTop 0] with V hv
  rw [((intensive_inverse hb hv).mp (h V hv)).2.2, smul_smul]

end

end DFT.Lattice.Bridge.BoseMode
