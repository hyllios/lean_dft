/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.Bose.Inverse
import DFT.Continuum.Torus.Bose.Coherent

/-!
# The thermal inverse for the two Griffin variables on the unit ring

## Main results

* `source_iff` characterizes the unique minimizing displacement by its weak equation.
* `griffin_inverse` characterizes the data with a unique potential and source
  in the spectral and coherent formulation.
-/

noncomputable section

namespace DFT.Continuum.Torus.Bose

open Set Real Filter Topology ForMathlib SturmLiouville DFT.Continuum.Line.GroundState
open DFT.Continuum.Torus.GroundState Thermal QM.ManyBody.BoseMode

variable {v w : RingDual} {s : RingSpectrum free v} {u : RingSpectrum free w} {β : ℝ}

open MeasureTheory

/-- Real and imaginary components of a complex periodic H¹ field. -/
abbrev Amplitude := periodicSpace × periodicSpace

def amplitude (φ : Amplitude) (x : ℝ) : ℂ :=
  (fnE φ.1.val x : ℂ) + (fnE φ.2.val x : ℂ) * Complex.I

/-- The source in the dual of the coherent form domain. -/
def source (v : RingDual) (φ : Amplitude) : RingDual × RingDual :=
  (orbitalForm v φ.1, orbitalForm v φ.2)

private def part (v k : RingDual) (x : periodicSpace) : ℝ :=
  orbitalForm v x x - 2 * k x

/-- Energy of the displacement at fixed scalar potential and linear source. -/
def coherentEnergy (v : RingDual) (η : RingDual × RingDual) (φ : Amplitude) : ℝ :=
  orbitalForm v φ.1 φ.1 - 2 * η.1 φ.1 + (orbitalForm v φ.2 φ.2 - 2 * η.2 φ.2)

private lemma stationarity {k : RingDual} {x : periodicSpace}
    (h : ∀ y, part v k x ≤ part v k y) : k = orbitalForm v x := by
  ext g
  let a := 2 * (orbitalForm v x g - k g)
  let f (t : ℝ) := a * t + orbitalForm v g g * t ^ 2
  have min : IsLocalMin f 0 := by
    apply Eventually.of_forall
    intro t
    have H := h (x + t • g)
    simp only [part, map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
      orbitalForm_symm v g x] at H
    dsimp only [f, a]
    linarith
  have H := hasDerivAt_id (0 : ℝ)
  have diff : HasDerivAt f a 0 := by
    simpa [f, Pi.add_def] using (H.const_mul a).add ((H.pow 2).const_mul (orbitalForm v g g))
  have hz := min.hasDerivAt_eq_zero diff
  dsimp only [a] at hz
  linarith

private lemma part_lt (he : ∀ i, 0 < s.E i) {x y : periodicSpace} (h : y ≠ x) :
    part v (orbitalForm v x) x < part v (orbitalForm v x) y := by
  have H := orbital_pos he (sub_ne_zero.mpr h)
  simp only [map_sub, sub_apply, orbitalForm_symm v y x] at H
  unfold part
  linarith

theorem source_iff (he : ∀ i, 0 < s.E i) (φ : Amplitude) (η : RingDual × RingDual) :
    (∀ ψ, ψ ≠ φ → coherentEnergy v η φ < coherentEnergy v η ψ) ↔ η = source v φ := by
  constructor
  · intro h
    have le (ψ) : coherentEnergy v η φ ≤ coherentEnergy v η ψ := by
      by_cases hh : ψ = φ
      · rw [hh]
      exact (h ψ hh).le
    exact Prod.ext (stationarity (v := v) (x := φ.1) fun x ↦
      (add_le_add_iff_right (part v η.2 φ.2)).mp (le (x, φ.2)))
      (stationarity (v := v) (x := φ.2) fun y ↦
        (add_le_add_iff_left (part v η.1 φ.1)).mp (le (φ.1, y)))
  rintro rfl ψ h
  change part v (orbitalForm v φ.1) φ.1 + part v (orbitalForm v φ.2) φ.2 <
    part v (orbitalForm v φ.1) ψ.1 + part v (orbitalForm v φ.2) ψ.2
  by_cases h₁ : ψ.1 = φ.1
  · rw [h₁]
    exact add_lt_add_right (part_lt he (fun h₂ ↦ h (Prod.ext h₁ h₂))) _
  by_cases h₂ : ψ.2 = φ.2
  · rw [h₂]
    exact add_lt_add_left (part_lt he h₁) _
  exact add_lt_add (part_lt he h₁) (part_lt he h₂)

/-- The two thermal conditions in displaced coordinates. The first field is
the scalar potential and the last two are the real and imaginary sources. -/
def Represents (β : ℝ) (n : ℝ → ℝ) (φ : Amplitude)
    (p : RingDual × RingDual × RingDual) : Prop :=
  (∃ s : RingSpectrum free p.1, (∀ i, 0 < s.E i) ∧
    (fun t ↦ n t - ‖amplitude φ t‖ ^ 2) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
      fnE (density s β).val) ∧
  ∀ ψ, ψ ≠ φ → coherentEnergy p.1 p.2 φ < coherentEnergy p.1 p.2 ψ

theorem griffin_inverse (hb : 0 < β) (n : ℝ → ℝ) (φ : Amplitude) :
    (∃! p, Represents β n φ p) ↔
      ∃ ρ : periodicSpace, (∀ t ∈ Icc (0 : ℝ) 1, 0 < fnE ρ.val t) ∧
        (fun t ↦ n t - ‖amplitude φ t‖ ^ 2) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fnE ρ.val := by
  rw [← fits_iff hb]
  constructor
  · rintro ⟨p, ⟨h, _⟩, _⟩
    exact ⟨p.1, h⟩
  rintro ⟨v, s, he, hd⟩
  refine ⟨(v, source v φ), ⟨⟨s, he, hd⟩, (source_iff he φ _).mpr rfl⟩, ?_⟩
  rintro ⟨w, η⟩ ⟨⟨u, hu, hw⟩, hη⟩
  have eq : density s β = density u β := by
    apply Subtype.ext
    apply eq_of_fnE
    have H := Measure.eqOn_of_ae_eq (hd.symm.trans hw) (continuousOn_fnE _) (continuousOn_fnE _)
      (by rw [interior_Icc, closure_Ioo zero_ne_one])
    exact fun _ ht ↦ H ht
  have hv : w = v := potential_unique hb he hu eq
  have hsource : η = source w φ := (source_iff hu φ η).mp hη
  exact Prod.ext hv (hsource.trans (congrArg (fun z ↦ source z φ) hv))

end DFT.Continuum.Torus.Bose
