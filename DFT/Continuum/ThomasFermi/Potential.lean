/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Continuum.ThomasFermi.Kinetic

/-!
# Control of nuclear attraction

Split a Coulomb potential at finite radius and use the conjugate
exponents 5/3 and 5/2 on the singular part.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology
open QM.ManyBody.LiebOxford (X)

namespace DFT.Continuum.ThomasFermi
noncomputable section

/-- Unit point charge at the origin. -/
def point (x : X) := ‖x‖⁻¹

/-- A local majorant of the short-range contribution. -/
def core (c ε : ℝ) : X → ℝ :=
  (ball (0 : X) ε⁻¹).indicator (fun x => c * (point x / c) ^ (5 / 2 : ℝ))

variable {c ε : ℝ}

theorem core_int (hc : 0 < c) (ε : ℝ) : Integrable (core c ε) := by
  apply (integrable_indicator_iff measurableSet_ball).mpr
  refine integrableOn_ball_of_norm_le_rpow (by simp)
    (C := c / c ^ (5 / 2 : ℝ)) (α := 5 / 2) (by norm_num)
    (.of_forall fun x => ?_) (by unfold point; fun_prop)
  unfold point
  rw [Real.norm_of_nonneg (by positivity), Real.div_rpow (by positivity) hc.le,
    Real.inv_rpow (norm_nonneg _), Real.rpow_neg (norm_nonneg _)]
  exact le_of_eq (by ring)

theorem core_bound (hc : 0 < c) (he : 0 < ε) (x : X) {a : ℝ} (ha : 0 ≤ a) :
    point x * a ≤ c * power a + ε * a + core c ε x := by
  have hp : 0 ≤ point x := by unfold point; positivity
  by_cases hx : x ∈ ball (0 : X) ε⁻¹
  · rw [core, indicator_of_mem hx]
    have h := Real.young_inequality_of_nonneg ha (div_nonneg hp hc.le)
      (show Real.HolderConjugate (5 / 3) (5 / 2) by rw [Real.holderConjugate_iff]; norm_num)
    have h' := mul_le_mul_of_nonneg_left h hc.le
    rw [show c * (a * (point x / c)) = point x * a by field_simp] at h'
    unfold power
    linarith only [h', mul_nonneg he.le ha, mul_nonneg hc.le (Real.rpow_nonneg ha (5 / 3)),
      mul_nonneg hc.le (Real.rpow_nonneg (div_nonneg hp hc.le) (5 / 2))]
  · rw [core, indicator_of_notMem hx]
    have h : point x ≤ ε := by
      simp only [mem_ball, dist_zero_right, not_lt] at hx
      exact (inv_le_comm₀ (lt_of_lt_of_le (by positivity) hx) he).mpr hx
    linarith only [mul_le_mul_of_nonneg_right h ha, mul_nonneg hc.le (power_nonneg ha)]

/-- Nonnegative attraction controlled by arbitrarily small multiples
of the mass and the kinetic energy, up to an integrable function. -/
structure Controlled (V : X → ℝ) : Prop where
  meas : Measurable V
  nn : ∀ x, 0 ≤ V x
  majorant : ∀ c ε : ℝ, 0 < c → 0 < ε → ∃ w : X → ℝ, Integrable w ∧
    ∀ x a, 0 ≤ a → V x * a ≤ c * power a + ε * a + w x

theorem unit_charge (y : X) : Controlled (fun x => point (x - y)) := by
  refine ⟨by unfold point; fun_prop, fun _ => by unfold point; positivity, ?_⟩
  intro c ε hc he
  exact ⟨fun x => core c ε (x - y),
    (measurePreserving_sub_right volume y).integrable_comp_of_integrable (core_int hc ε),
    fun x _ ha => core_bound hc he (x - y) ha⟩

variable {V U : X → ℝ} {K : ℕ}

theorem Controlled.zero : Controlled (fun _ => 0) := by
  refine ⟨measurable_const, fun _ => le_rfl, ?_⟩
  intro c ε hc he
  refine ⟨fun _ => 0, integrable_zero _ _ _, fun x a ha => ?_⟩
  rw [zero_mul, add_zero]
  exact add_nonneg (mul_nonneg hc.le (power_nonneg ha)) (mul_nonneg he.le ha)

theorem Controlled.add (h : Controlled V) (k : Controlled U) :
    Controlled (fun x => V x + U x) := by
  refine ⟨h.meas.add k.meas, fun x => add_nonneg (h.nn x) (k.nn x), ?_⟩
  intro c ε hc he
  obtain ⟨w, hw, hw'⟩ := h.majorant (c / 2) (ε / 2) (by positivity) (by positivity)
  obtain ⟨v, hv, hv'⟩ := k.majorant (c / 2) (ε / 2) (by positivity) (by positivity)
  refine ⟨fun x => w x + v x, hw.add hv, fun x a ha => ?_⟩
  linarith only [hw' x a ha, hv' x a ha]

theorem Controlled.scale (h : Controlled V) {Z : ℝ} (hz : 0 ≤ Z) :
    Controlled (fun x => Z * V x) := by
  rcases hz.eq_or_lt with rfl | hz
  · simpa using Controlled.zero
  refine ⟨measurable_const.mul h.meas, fun x => mul_nonneg hz.le (h.nn x), ?_⟩
  intro c ε hc he
  obtain ⟨w, hw, hw'⟩ := h.majorant (c / Z) (ε / Z) (by positivity) (by positivity)
  refine ⟨fun x => Z * w x, hw.const_mul Z, fun x a ha => ?_⟩
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left (hw' x a ha) hz.le).trans_eq ?_
  field_simp

/-- Molecular attraction with charge and position indexed by nucleus. -/
def nuclear (Z : Fin K → ℝ) (R : Fin K → X) (x : X) := ∑ k, Z k * point (x - R k)

theorem molecule {Z : Fin K → ℝ} (hz : ∀ k, 0 ≤ Z k) (R : Fin K → X) :
    Controlled (nuclear Z R) := by
  suffices ∀ s : Finset (Fin K), Controlled (fun x => ∑ k ∈ s, Z k * point (x - R k)) from
    this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using Controlled.zero
  | @insert k s hk ih =>
    simp_rw [Finset.sum_insert hk]
    exact ((unit_charge (R k)).scale (hz k)).add ih

theorem Controlled.attraction (h : Controlled V) {ρ : X → ℝ} (hρ : Trial ρ) :
    Integrable fun x => V x * ρ x := by
  obtain ⟨w, hw, hw'⟩ := h.majorant 1 1 one_pos one_pos
  exact (((hρ.kin.const_mul 1).add (hρ.mass.const_mul 1)).add hw).mono_nonneg
    (h.meas.mul hρ.meas).aestronglyMeasurable
    (.of_forall fun x => mul_nonneg (h.nn x) (hρ.nn x))
    (.of_forall fun x => hw' _ _ (hρ.nn x))

end
end DFT.Continuum.ThomasFermi
