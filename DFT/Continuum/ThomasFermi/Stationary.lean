/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Continuum.ThomasFermi.Gradient
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# Chemical potential and complementary slackness
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology
open QM.ManyBody.LiebOxford (X)

namespace DFT.Continuum.ThomasFermi
noncomputable section

variable {c N : ℝ} {V ρ σ : X → ℝ}

/-- Chemical potential from the mass-constrained radial variation. -/
def chemical (c : ℝ) (V : X → ℝ) (N : ℝ) (ρ : X → ℝ) := action c V ρ ρ / N

theorem Minimizer.nonpos (h : Minimizer c V N ρ) (hc : 0 < c) (hv : Controlled V)
    (hN : 0 < N) : chemical c V N ρ ≤ 0 := by
  apply div_nonpos_of_nonpos_of_nonneg _ hN.le
  have he := h.variation hc hv (Admissible.zero hN.le)
  simpa [action] using he

theorem Minimizer.test (h : Minimizer c V N ρ) (hc : 0 < c) (hv : Controlled V)
    (hN : 0 < N) (k : Trial σ) :
    chemical c V N ρ * (∫ x, σ x) ≤ action c V ρ σ := by
  rcases (show 0 ≤ ∫ x, σ x from integral_nonneg k.nn).eq_or_lt with he | hp
  · have hs := (integral_eq_zero_iff_of_nonneg k.nn k.mass).mp he.symm
    rw [← he, mul_zero, action]
    refine integral_nonneg_of_ae ?_
    filter_upwards [hs] with x hx
    simp [hx]
  let t := N / ∫ x, σ x
  have ht : 0 < t := by unfold t; positivity
  have hk : Admissible N (fun x => t * σ x) := by
    refine ⟨k.scale ht.le, ?_⟩
    rw [integral_const_mul, div_mul_cancel₀ _ hp.ne']
  have hu := h.variation hc hv hk
  have he : action c V ρ (fun x => t * σ x) = t * action c V ρ σ := by
    unfold action
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun x => by ring)
  rw [he] at hu
  unfold t at hu
  unfold chemical
  field_simp at hu ⊢
  linarith

theorem Minimizer.slack (h : Minimizer c V N ρ) (hc : 0 < c) (hv : Controlled V)
    (hN : 0 < N) : chemical c V N ρ * ((∫ x, ρ x) - N) = 0 := by
  have hu := h.test hc hv hN h.toTrial
  have he : chemical c V N ρ * N = action c V ρ ρ := div_mul_cancel₀ _ hN.ne'
  exact le_antisymm (by linarith) (mul_nonneg_of_nonpos_of_nonpos
    (h.nonpos hc hv hN) (sub_nonpos.mpr h.bound))

theorem trial_indicator {s : Set X} (hs : MeasurableSet s) (hf : volume s < ∞) :
    Trial (s.indicator fun _ => (1 : ℝ)) := by
  have hi : Integrable (s.indicator fun _ => (1 : ℝ)) :=
    (integrable_indicator_iff hs).mpr (integrableOn_const hf.ne)
  refine ⟨measurable_const.indicator hs, fun x => indicator_nonneg (fun _ _ => zero_le_one) x,
    hi, hi.congr (.of_forall fun x => ?_)⟩
  by_cases hx : x ∈ s <;> simp [hx, power, Real.zero_rpow (by norm_num : (5 / 3 : ℝ) ≠ 0)]

private theorem sub_int (hv : Controlled V) (h : Trial ρ) (k : Trial σ) (c μ : ℝ) :
    Integrable fun x => (gradient c V ρ x - μ) * σ x := by
  simp only [sub_mul]
  exact (action_int hv h k c).sub (k.mass.const_mul μ)

private theorem sub_eq (hv : Controlled V) (h : Trial ρ) (k : Trial σ) (c μ : ℝ) :
    (∫ x, (gradient c V ρ x - μ) * σ x) = action c V ρ σ - μ * ∫ x, σ x := by
  simp only [sub_mul]
  rw [integral_sub (action_int hv h k c) (k.mass.const_mul μ), integral_const_mul]
  rfl

/-- Variational conditions including the inactive mass constraint. -/
structure Stationary (c : ℝ) (V : X → ℝ) (N : ℝ) (ρ : X → ℝ) (μ : ℝ) : Prop where
  sign : μ ≤ 0
  slack : μ * ((∫ x, ρ x) - N) = 0
  lower : ∀ᵐ x ∂volume, μ ≤ gradient c V ρ x
  contact : ∀ᵐ x ∂volume, (gradient c V ρ x - μ) * ρ x = 0

theorem Minimizer.stationary (h : Minimizer c V N ρ) (hc : 0 < c) (hv : Controlled V)
    (hN : 0 < N) : Stationary c V N ρ (chemical c V N ρ) := by
  let μ := chemical c V N ρ
  let F := fun x => gradient c V ρ x - μ
  have he (s : Set X) : s.indicator F = fun x => F x * s.indicator (fun _ => 1) x := by
    funext x
    by_cases hx : x ∈ s <;> simp [hx]
  have hl : 0 ≤ᵐ[volume] F := by
    apply ae_nonneg_of_forall_setIntegral_nonneg_of_sigmaFinite
    · intro s hs hf
      rw [← integrable_indicator_iff hs, he]
      exact sub_int hv h.toTrial (trial_indicator hs hf) c μ
    · intro s hs hf
      rw [← integral_indicator hs, he]
      unfold F
      rw [sub_eq hv h.toTrial (trial_indicator hs hf)]
      exact sub_nonneg.mpr (h.test hc hv hN (trial_indicator hs hf))
  refine ⟨h.nonpos hc hv hN, h.slack hc hv hN, hl.mono fun _ hx => sub_nonneg.mp hx, ?_⟩
  have hf : 0 ≤ᵐ[volume] fun x => (gradient c V ρ x - μ) * ρ x :=
    hl.mono fun x hx => mul_nonneg hx (h.nn x)
  apply (integral_eq_zero_iff_of_nonneg_ae hf (sub_int hv h.toTrial h.toTrial c μ)).mp
  rw [sub_eq hv h.toTrial h.toTrial]
  have hm : μ * N = action c V ρ ρ := div_mul_cancel₀ _ hN.ne'
  have hs : μ * ((∫ x, ρ x) - N) = 0 := h.slack hc hv hN
  linarith

theorem Stationary.minimizes {μ : ℝ} (s : Stationary c V N ρ μ)
    (hc : 0 < c) (hv : Controlled V) (h : Admissible N ρ) : Minimizer c V N ρ := by
  refine ⟨h, le_antisymm (le_csInf ⟨_, ρ, h, rfl⟩ ?_) (h.lower hc hv)⟩
  rintro _ ⟨σ, k, rfl⟩
  have he : (∫ x, (gradient c V ρ x - μ) * ρ x) = 0 := by
    rw [integral_congr_ae (g := fun _ => 0) s.contact, integral_zero]
  have hl : 0 ≤ ∫ x, (gradient c V ρ x - μ) * σ x :=
    integral_nonneg_of_ae (s.lower.mono fun x hx => mul_nonneg (sub_nonneg.mpr hx) (k.nn x))
  rw [sub_eq hv h.toTrial h.toTrial] at he
  rw [sub_eq hv h.toTrial k.toTrial] at hl
  linarith only [s.slack, he, hl, mul_le_mul_of_nonpos_left k.bound s.sign,
    support hc hv h.toTrial k.toTrial]

/-- Density obtained by filling the positive part of the screened potential. -/
def filling (c v : ℝ) := (3 / (5 * c) * max v 0) ^ (3 / 2 : ℝ)

private theorem local_eq (hc : 0 < c) {a v : ℝ} (ha : 0 ≤ a) :
    a = filling c v ↔ v ≤ c * slope a ∧ (c * slope a - v) * a = 0 := by
  have he : c * slope (filling c v) = max v 0 := by
    unfold filling slope
    rw [← Real.rpow_mul (by positivity), show (3 / 2 : ℝ) * (2 / 3) = 1 by norm_num,
      Real.rpow_one]
    field_simp
  constructor
  · rintro rfl
    rw [he]
    refine ⟨le_max_left _ _, ?_⟩
    rcases le_total 0 v with hv | hv
    · rw [max_eq_left hv, sub_self, zero_mul]
    · simp [filling, max_eq_right hv, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]
  · rintro ⟨hl, hs⟩
    have hu : c * slope a = max v 0 := by
      rcases mul_eq_zero.mp hs with h | rfl
      · rw [← sub_eq_zero.mp h]
        exact (max_eq_left (by unfold slope; positivity)).symm
      · simpa [slope] using hl
    have hh := mul_left_cancel₀ hc.ne' (hu.trans he.symm)
    exact (Real.rpow_left_inj ha (by unfold filling; positivity)
      (by norm_num : (2 / 3 : ℝ) ≠ 0)).mp (mul_left_cancel₀ (by norm_num : (5 / 3 : ℝ) ≠ 0) hh)

theorem euler_iff (hc : 0 < c) (h : Trial ρ) (N μ : ℝ) :
    Stationary c V N ρ μ ↔ μ ≤ 0 ∧ μ * ((∫ x, ρ x) - N) = 0 ∧
      ∀ᵐ x ∂volume, ρ x = filling c (V x - field ρ x + μ) := by
  constructor
  · intro s
    refine ⟨s.sign, s.slack, ?_⟩
    filter_upwards [s.lower, s.contact] with x hl hs
    rw [local_eq hc (h.nn x)]
    unfold gradient at hl hs
    constructor <;> linarith
  · rintro ⟨hs, he, hf⟩
    refine ⟨hs, he, ?_, ?_⟩ <;> filter_upwards [hf] with x hx <;>
      rw [local_eq hc (h.nn x)] at hx <;> unfold gradient <;> linarith [hx.1, hx.2]

theorem Minimizer.euler (h : Minimizer c V N ρ) (hc : 0 < c) (hv : Controlled V)
    (hN : 0 < N) : ∀ᵐ x ∂volume,
      ρ x = filling c (V x - field ρ x + chemical c V N ρ) :=
  ((euler_iff hc h.toTrial N _).mp (h.stationary hc hv hN)).2.2

end
end DFT.Continuum.ThomasFermi
