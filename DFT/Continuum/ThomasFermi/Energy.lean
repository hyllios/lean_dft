/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Continuum.ThomasFermi.Direct
import Mathlib.MeasureTheory.Function.L2Space

/-!
# The Thomas–Fermi functional

We work with an upper bound on the mass. The midpoint estimate is
uniform in the external potential and the positions of its singularities.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology
open QM.ManyBody.LiebOxford (X)

namespace DFT.Continuum.ThomasFermi
noncomputable section

/-- Admissibility for the relaxed variational problem. -/
structure Admissible (N : ℝ) (ρ : X → ℝ) : Prop extends Trial ρ where
  bound : ∫ x, ρ x ≤ N

/-- Kinetic and external potential energy per unit volume. -/
def site (c : ℝ) (V ρ : X → ℝ) (x : X) := c * power (ρ x) - V x * ρ x

/-- Thomas–Fermi electronic energy for a positive attraction potential. -/
def energy (c : ℝ) (V ρ : X → ℝ) := (∫ x, site c V ρ x) + coul ρ ρ / 2

/-- Real Hilbert space of kinetic amplitudes. -/
abbrev H := Lp ℝ 2 (volume : Measure X)

variable {c N : ℝ} {V ρ σ : X → ℝ}

theorem Trial.root_mem (h : Trial ρ) : MemLp (fun x => root (ρ x)) 2 volume := by
  apply (memLp_two_iff_integrable_sq (by have := h.meas; unfold root; fun_prop)).mpr
  simp_rw [fun x => root_sq (h.nn x)]
  exact h.kin

/-- Kinetic amplitude as an element of the Hilbert space. -/
def Trial.amplitude (h : Trial ρ) : H := h.root_mem.toLp _

theorem Trial.amplitude_ae (h : Trial ρ) :
    ⇑h.amplitude =ᵐ[volume] fun x => root (ρ x) := h.root_mem.coeFn_toLp

theorem Trial.site_int (h : Trial ρ) (hv : Controlled V) (c : ℝ) : Integrable (site c V ρ) :=
  (h.kin.const_mul c).sub (hv.attraction h)

theorem Admissible.zero (hN : 0 ≤ N) : Admissible N (fun _ => 0) :=
  ⟨Trial.zero, by simpa using hN⟩

theorem Admissible.average (h : Admissible N ρ) (k : Admissible N σ) :
    Admissible N (avg ρ σ) := by
  refine ⟨h.toTrial.average k.toTrial, ?_⟩
  unfold avg
  rw [integral_div, integral_add h.mass k.mass]
  linarith [h.bound, k.bound]

private theorem integral_midpoint (hc : 0 < c) (hv : Controlled V) (h : Trial ρ) (k : Trial σ) :
    (∫ x, site c V (avg ρ σ) x) + c / 6 * dist h.amplitude k.amplitude ^ 2 ≤
      ((∫ x, site c V ρ x) + (∫ x, site c V σ x)) / 2 := by
  let u := h.amplitude - k.amplitude
  have hu : Integrable (fun x => u x ^ 2) :=
    (memLp_two_iff_integrable_sq (Lp.stronglyMeasurable u).aestronglyMeasurable).mp (Lp.memLp u)
  have he : dist h.amplitude k.amplitude ^ 2 = ∫ x, u x ^ 2 := by
    rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [real_inner_self_eq_norm_sq, u, Real.norm_eq_abs, sq_abs]
  rw [he, ← integral_const_mul, ← integral_add ((h.average k).site_int hv c) (hu.const_mul _),
    ← integral_add (h.site_int hv c) (k.site_int hv c), ← integral_div]
  refine integral_mono_ae (((h.average k).site_int hv c).add (hu.const_mul _))
    (((h.site_int hv c).add (k.site_int hv c)).div_const _) ?_
  filter_upwards [Lp.coeFn_sub h.amplitude k.amplitude, h.amplitude_ae, k.amplitude_ae]
    with x hx hρ hσ
  simp only [site, u, hx, Pi.sub_apply, hρ, hσ, avg]
  linarith only [mul_le_mul_of_nonneg_left (midpoint (h.nn x) (k.nn x)) hc.le]

theorem convexity (hc : 0 < c) (hv : Controlled V) (h : Trial ρ) (k : Trial σ) :
    energy c V (avg ρ σ) + c / 6 * dist h.amplitude k.amplitude ^ 2 ≤
      (energy c V ρ + energy c V σ) / 2 := by
  unfold energy
  linarith only [integral_midpoint hc hv h k, coul_avg h k]

/-- Nonnegative local integrand when `w` is the majorant for `c, ε`. -/
def shifted (c ε : ℝ) (V w ρ : X → ℝ) (x : X) :=
  site c V ρ x + ε * ρ x + w x

variable {ε : ℝ} {w : X → ℝ}

theorem Trial.shifted_int (h : Trial ρ) (hv : Controlled V) (hw : Integrable w) :
    Integrable (shifted c ε V w ρ) :=
  ((h.site_int hv c).add (h.mass.const_mul ε)).add hw

theorem shift_energy (h : Trial ρ) (hv : Controlled V) (hw : Integrable w) :
    (∫ x, shifted c ε V w ρ x) + (∫ p, pair ρ ρ p ∂volume.prod volume) / 2 =
      energy c V ρ + ε * (∫ x, ρ x) + ∫ x, w x := by
  unfold shifted energy coul
  rw [integral_add (f := fun x => site c V ρ x + ε * ρ x)
    ((h.site_int hv c).add (h.mass.const_mul ε)) hw,
    integral_add (h.site_int hv c) (h.mass.const_mul ε), integral_const_mul]
  ring

theorem lower_bound (hc : 0 < c) (hv : Controlled V) (N : ℝ) :
    ∃ B, ∀ ρ, Admissible N ρ → B ≤ energy c V ρ := by
  obtain ⟨w, hw, hw'⟩ := hv.majorant c 1 hc one_pos
  refine ⟨-N - ∫ x, w x, fun ρ h => ?_⟩
  have hn : 0 ≤ ∫ x, shifted c 1 V w ρ x := by
    refine integral_nonneg fun x => ?_
    simp only [shifted, site, Pi.zero_apply]
    linarith only [hw' x _ (h.nn x)]
  have hp := coul_nonneg h.toTrial h.toTrial
  unfold coul at hp
  linarith only [shift_energy (c := c) (ε := 1) h.toTrial hv hw, hn, hp, h.bound]

end
end DFT.Continuum.ThomasFermi
