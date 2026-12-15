/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Continuum.ThomasFermi.Equilibrium

/-!
# Splitting the neutral Thomas–Fermi energy

Keep the first fragment at its isolated minimizing density and assign
the excess to the second fragment. The kinetic cost absorbs the
screened electronic cross term.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology
open QM.ManyBody.LiebOxford (X)

namespace DFT.Continuum.ThomasFermi
noncomputable section

variable {c : ℝ} {V U ρ σ : X → ℝ} {K L : ℕ} {Z : Fin K → ℝ} {Y : Fin K → X}
  {W : Fin L → ℝ} {P : Fin L → X}

private theorem cube {a : ℝ} (ha : 0 ≤ a) : (a ^ (1 / 3 : ℝ)) ^ 3 = a := by
  rw [← Real.rpow_mul_natCast ha]
  norm_num

private theorem two_thirds {a : ℝ} (ha : 0 ≤ a) :
    a ^ (2 / 3 : ℝ) = (a ^ (1 / 3 : ℝ)) ^ 2 := by
  rw [← Real.rpow_mul_natCast ha]
  norm_num

private theorem five_thirds {a : ℝ} (ha : 0 ≤ a) : power a = a * a ^ (2 / 3 : ℝ) := by
  unfold power
  rw [show (5 / 3 : ℝ) = 1 + 2 / 3 by norm_num,
    Real.rpow_add_of_nonneg ha (by norm_num) (by norm_num), Real.rpow_one]

theorem kinetic_split {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * (slope (a + b) - slope a) ≤ power (a + b) - power a - power b := by
  rcases (add_nonneg ha hb).eq_or_lt with he | hp
  · rw [show a = 0 by linarith, show b = 0 by linarith]
    simp [power]
  let u := a ^ (1 / 3 : ℝ)
  let v := b ^ (1 / 3 : ℝ)
  let s := (a + b) ^ (1 / 3 : ℝ)
  have hs : 0 < s := by unfold s; positivity
  have hv : 0 ≤ v := Real.rpow_nonneg hb _
  have hu : u ≤ s := Real.rpow_le_rpow ha (le_add_of_nonneg_right hb) (by norm_num)
  have he : s ^ 3 = a + b := cube hp.le
  have h₁ : s * (s ^ 2 - u ^ 2) ≤ b := by
    linarith only [he, show u ^ 3 = a from cube ha,
      mul_le_mul_of_nonneg_right hu (sq_nonneg u)]
  have h₂ : 2 * a ≤ 3 * s * (s ^ 2 - v ^ 2) := by
    linarith only [he, show v ^ 3 = b from cube hb,
      mul_nonneg (sq_nonneg (s - v)) (add_nonneg hs.le (mul_nonneg zero_le_two hv))]
  unfold slope
  rw [five_thirds hp.le, five_thirds ha, five_thirds hb,
    two_thirds hp.le, two_thirds ha, two_thirds hb]
  apply le_of_mul_le_mul_left _ hs
  unfold u v s at *
  linarith only [mul_le_mul_of_nonneg_right h₁ ha, mul_le_mul_of_nonneg_right h₂ hb]

theorem field_add (h : Trial ρ) (k : Trial σ) (x : X) :
    field (ρ + σ) x = field ρ x + field σ x := by
  simp only [field, Pi.add_apply, mul_add]
  exact integral_add ((unit_charge x).attraction h) ((unit_charge x).attraction k)

theorem coul_add (h : Trial ρ) (k : Trial σ) : coul (ρ + σ) (ρ + σ) =
    coul ρ ρ + 2 * coul σ ρ + coul σ σ := by
  have ha : Trial (ρ + σ) := h.add k
  have hu {τ : X → ℝ} (l : Trial τ) : coul τ (ρ + σ) = coul τ ρ + coul τ σ := by
    rw [coul_field l ha, coul_field l h, coul_field l k]
    simp only [Pi.add_apply, mul_add]
    exact integral_add (field_int l h) (field_int l k)
  rw [hu ha, coul_symm _ ρ, coul_symm (ρ + σ) σ, hu h, hu k, coul_symm ρ σ]
  ring

private theorem contact (h : Equilibrium c V ρ) (hc : 0 < c) :
    ∀ᵐ x ∂volume, gradient c V ρ x * ρ x = 0 := by
  have he : Stationary c V 0 ρ 0 := (euler_iff hc h.toTrial 0 0).mpr
    ⟨le_rfl, zero_mul _, by simpa only [add_zero] using h.equation⟩
  simpa only [sub_zero] using he.contact

private theorem local_split (hc : 0 < c) (h : Equilibrium c V ρ) (k : Trial σ)
    (l : Equilibrium c (V + U) (ρ + σ)) :
    ∀ᵐ x ∂volume, site c V ρ x + site c U σ x ≤
      site c (V + U) (ρ + σ) x + V x * σ x + field σ x * ρ x := by
  filter_upwards [contact h hc, contact l hc] with x hx hy
  have he : gradient c (V + U) (ρ + σ) x * ρ x = 0 := by
    rcases mul_eq_zero.mp hy with hz | hz
    · rw [hz, zero_mul]
    · rw [Pi.add_apply] at hz
      rw [show ρ x = 0 by linarith only [hz, h.nn x, k.nn x], mul_zero]
  simp only [gradient, site, field_add h.toTrial k, Pi.add_apply] at hx he ⊢
  linarith only [hx, he, mul_le_mul_of_nonneg_left (kinetic_split (h.nn x) (k.nn x)) hc.le]

theorem energy_split (hc : 0 < c) (hv : Controlled V) (hu : Controlled U)
    (h : Equilibrium c V ρ) (k : Trial σ) (l : Equilibrium c (V + U) (ρ + σ)) :
    energy c V ρ + energy c U σ ≤ energy c (V + U) (ρ + σ) + ∫ x, V x * σ x := by
  have hw : Controlled (V + U) := hv.add hu
  have hi := h.toTrial.site_int hv c
  have hj := k.site_int hu c
  have hh := l.toTrial.site_int hw c
  have hp := hv.attraction k
  have hf := field_int k h.toTrial
  have he := integral_mono_ae (hi.add hj) ((hh.add hp).add hf) (local_split hc h k l)
  rw [integral_add' hi hj, integral_add' (hh.add hp) hf, integral_add' hh hp,
    ← coul_field k h.toTrial] at he
  unfold energy
  rw [coul_add h.toTrial k]
  linarith only [he]

end
end DFT.Continuum.ThomasFermi
