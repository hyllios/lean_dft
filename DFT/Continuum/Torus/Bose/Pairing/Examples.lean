/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.Bose.Pairing.Contact

/-!
# Contact and nonlocal pairing at fixed volume

## Main results

* `contact_thresholds` distinguishes the dimensions for normalization and bare stability.
* `contact_collapse` exhibits convergent ground vectors with divergent cutoff energies.
* `decaying_ground` gives a finite attained minimum for the decaying multiplier.
-/

noncomputable section

namespace DFT.Continuum.Torus.Bose.Pairing

open ForMathlib QM.ManyBody.BoseMode.Squeezing Filter Topology Real

variable {D : ℕ} {c g κ δ : ℝ}

open Box

def contact (δ : ℝ) (_ : Mom D) := δ

/-- Smoothing by the massive resolvent, normalized to unity at zero momentum. -/
def smooth (c g : ℝ) (p : Mom D) := g / energy c g p

def decaying (c g δ : ℝ) (p : Mom D) := δ * smooth c g p

structure Profile (w : Mom D → ℝ) : Prop where
  nonneg : ∀ p, 0 ≤ w p
  upper : ∀ p, w p ≤ 1
  zero : w 0 = 1

lemma constant_profile : Profile (fun _ : Mom D ↦ 1) :=
  ⟨fun _ ↦ zero_le_one, fun _ ↦ le_rfl, rfl⟩

lemma smooth_profile (hc : 0 < c) (hg : 0 < g) : Profile (smooth (D := D) c g) :=
  ⟨fun p ↦ div_nonneg hg.le (energy_pos hc hg p).le,
    fun p ↦ (div_le_one (energy_pos hc hg p)).mpr (energy_ge hc g p),
    by simp [smooth, hg.ne']⟩

variable {w : Mom D → ℝ}

lemma Profile.stable (hw : Profile w) (hc : 0 < c) (hd : 0 ≤ δ) (hl : δ < g) :
    Stable c g (δ / g) (fun p ↦ δ * w p) := by
  have hg := hd.trans_lt hl
  refine ⟨hc, hg, (div_lt_one hg).mpr hl, fun p ↦ mul_nonneg hd (hw.nonneg p), fun p ↦ ?_⟩
  refine (mul_le_of_le_one_right hd (hw.upper p)).trans ?_
  simpa only [div_mul_cancel₀ _ hg.ne'] using
    mul_le_mul_of_nonneg_left (energy_ge hc g p) (div_nonneg hd hg.le)

lemma Profile.finite (hw : Profile w) (hD : D ≤ 3) (hc : 0 < c) (hd : 0 ≤ δ) (hl : δ < g) :
    Summable (population c g (fun p ↦ δ * w p)) := by
  have hg := hd.trans_lt hl
  apply (hw.stable hc hd hl).depletion_iff.mpr
  refine ((power_iff (s := 2) (by decide) hc hg hg).mpr (by omega)).of_nonneg_of_le
    (fun p ↦ by positivity) fun p ↦ ?_
  have h := mul_nonneg hd (hw.nonneg p)
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ h
    ((mul_le_of_le_one_right hd (hw.upper p)).trans hl.le) 2) (sq_nonneg _)

lemma contact_stable (hc : 0 < c) (hd : 0 ≤ δ) (hl : δ < g) :
    Stable c g (δ / g) (contact (D := D) δ) := by
  unfold contact
  simpa only [mul_one] using (constant_profile (D := D)).stable hc hd hl

theorem contact_thresholds (hc : 0 < c) (hd : 0 < δ) (hl : δ < g) :
    ((∃ ψ, Vacuum (squeeze c g (contact (D := D) δ)) ψ) ↔ D < 4) ∧
    (Summable (population c g (contact (D := D) δ)) ↔ D < 4) ∧
    ((∃ e, Ground c g (contact (D := D) δ) e) ↔ D < 2) := by
  have h := contact_stable (D := D) hc hd.le hl
  have h₂ := power_iff (D := D) (s := 2) (by decide) hc (hd.trans hl) hd
  refine ⟨h.vacuum_iff.trans h₂, h.depletion_iff.trans h₂, h.ground_iff.trans ?_⟩
  simpa only [pow_one, contact] using
    power_iff (D := D) (s := 1) (by decide) hc (hd.trans hl) hd

theorem contact_collapse (hlo : 2 ≤ D) (hhi : D ≤ 3) (hc : 0 < c) (hd : 0 < δ)
    (hl : δ < g) :
    let Δ := contact (D := D) δ
    let t := squeeze c g Δ
    ∃ hv : Vacuum t (state t), ∃ hs : ∀ S, Vacuum (cut t S) (state (cut t S)),
      Tendsto (fun S ↦ vector (hs S).2) atTop (𝓝 (vector hv.2)) ∧
      (∀ S, IsLeast {e | ∃ ψ, CutoffEnergy (energy c g) Δ S ψ e} (-(∑ p ∈ S, loss c g Δ p))) ∧
      Tendsto (fun S : Finset (Mom D) ↦ -(∑ p ∈ S, loss c g Δ p)) atTop atBot ∧
      ¬ Summable (fun p ↦ energy c g p * population c g Δ p) := by
  have h := contact_stable (D := D) hc hd.le hl
  have hh := contact_thresholds (D := D) hc hd hl
  have hf := h.sq_iff.mpr (h.depletion_iff.mp (hh.2.1.mpr (by omega)))
  have hn := mt h.ground_iff.mpr (mt hh.2.2.mp (not_lt.mpr hlo))
  exact ⟨state_vacuum h.ratio_nonneg h.ratio_le h.small hf,
    cut_vacuum h.ratio_nonneg h.ratio_le h.small,
    vacuum_limit h.ratio_nonneg h.ratio_le h.small hf,
    fun S ↦ (cutoff_minimum h.square h.ratio_nonneg h.ratio_le h.small S).2,
    loss_diverges h.square (mt h.loss_iff.mp hn), mt h.free_iff.mp hn⟩


theorem decaying_ground (hD : D ≤ 3) (hc : 0 < c) (hd : 0 ≤ δ) (hl : δ < g) :
    let Δ := decaying (D := D) c g δ
    let ψ := state (squeeze c g Δ)
    Vacuum (squeeze c g Δ) ψ ∧ Summable (population c g Δ) ∧
    Summable (fun p ↦ energy c g p * population c g Δ p) ∧
    BareEnergy (energy c g) Δ ψ (-(∑' p, loss c g Δ p)) ∧
    Ground c g Δ (-(∑' p, loss c g Δ p)) := by
  have hg := hd.trans_lt hl
  have hw := smooth_profile (D := D) hc hg
  have h := hw.stable hc hd hl
  have hs := hw.finite hD hc hd hl
  have hf : Summable (fun p : Mom D ↦ decaying c g δ p ^ 2 / energy c g p) := by
    refine (((power_iff (s := 2) (D := D) (by decide) hc hg hg).mpr
      (by omega)).mul_left (δ ^ 2 / g)).of_nonneg_of_le
        (fun p ↦ div_nonneg (sq_nonneg _) (energy_pos hc hg p).le) fun p ↦ ?_
    have he := energy_pos hc hg p
    unfold decaying smooth
    field_simp
    exact mul_le_mul_of_nonneg_left (energy_ge hc g p) (sq_nonneg _)
  exact ⟨(h.realize hs).1, hs, h.free_iff.mpr hf, h.minimum hf⟩

end DFT.Continuum.Torus.Bose.Pairing
