/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Spin.DirectUniqueness
import DFT.Continuum.Torus.TimeDependent.Density.Spin.Reproduction
import DFT.Continuum.Torus.TimeDependent.Density.Spin.GalerkinField

/-!
# The inverse problem from a damped spin solution

## Main results

* `spin_inverse_of_damped` obtains density reproduction, strong continuity,
  admissibility and uniqueness against every direct competitor from a damped
  solution with bounded mixed norm. Statement pending approval.
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Set

variable {N D : ℕ} [NeZero N] {σ : Type*} [Fintype σ]

/-- Restrict the closed-interval density trajectory including its one-sided derivatives. -/
theorem SpinFieldData.restrict {ρ ρ' ρ'' : ℝ → Fn D} {T τ c : ℝ}
    (d : SpinFieldData ρ ρ' ρ'' T c) (hτ : τ ∈ Ioc 0 T) : SpinFieldData ρ ρ' ρ'' τ c := by
  have h : Icc 0 τ ⊆ Icc 0 T := Icc_subset_Icc le_rfl hτ.2
  have cont {s f} (hc : ContHs (D := D) s f T) : ContHs s f τ :=
    ⟨fun t ht => hc.1 t (h ht),fun t ht => (hc.2 t (h ht)).mono_left (nhdsWithin_mono t h)⟩
  have der {s f g} (hd : HasDerivHs (D := D) s f g T) : HasDerivHs s f g τ :=
    ⟨fun t ht => hd.1 t (h ht),fun t ht => (hd.2 t (h ht)).mono_left
      (nhdsWithin_mono t (sdiff_subset_sdiff_left h))⟩
  obtain ⟨a,b,e,g,k⟩ := d.trajectory
  exact ⟨hτ.1,d.lower_pos,⟨cont a,der b,cont e,der g,cont k⟩,fun t ht => d.real t (h ht),
    fun t ht => d.positive t (h ht),fun t ht => d.mass t (h ht)⟩

/-- Spinful Theorem 2.6 data, including the total normalization and both compatibility conditions. -/
structure SpinInverseData (f : (Fin N → σ) → Wf N D) (fermi : Bool)
    (ρ ρ' ρ'' : ℝ → Fn D) (T c : ℝ) : Prop where
  fieldData : SpinFieldData ρ ρ' ρ'' T c
  exchange : SpinExchange fermi f
  spatial : ∀ i, MemHsN 2 (f i)
  mixed : ∀ i, MemH12 (f i)
  normalized : ∑ i, normL2SqN (f i) = 1
  density_mass : ∀ t ∈ Icc 0 T, ρ t 0 = N
  initial_density : spinSummedDensity f = ρ 0
  initial_current : (∑ i, -divCurrent (f i)) = ρ' 0

/-- A strong solution of the corrected nonlinear equation with the proved uniform mixed
bound determines the unique real mean-zero H²-continuous reproducing field. -/
theorem spin_inverse_of_damped {v : Fn D} (hD : D ≤ 3) (hv : VeeAssumption v)
    {f : (Fin N → σ) → Wf N D} {fermi : Bool} {ρ ρ' ρ'' V : ℝ → Fn D} {T τ c : ℝ}
    (d : SpinInverseData f fermi ρ ρ' ρ'' T c) (hτ : τ ∈ Ioc 0 T)
    (x : ℝ → (Fin N → σ) → Wf N D)
    (hb : ∀ i, ∃ B, ∀ t ∈ Icc 0 τ, MemH12 (x t i) ∧ normH12Sq (x t i) ≤ B)
    (hV : ∀ t ∈ Icc 0 τ, IsReal (V t) ∧ IsSpinVPsi v (ρ t) (ρ'' t) (x t) (V t))
    (hs : SpinSolution v (spinNlsPot V ρ' x) f τ x) :
    AdmissiblePot V τ ∧ SpinSolution v V f τ x ∧
      (∀ i, ContH12 (fun t => x t i) τ) ∧ (∀ t ∈ Icc 0 τ, spinSummedDensity (x t) = ρ t) ∧
      ∀ W y, AdmissiblePot W τ → SpinSolution v W f τ y →
        (∀ t ∈ Icc 0 τ, spinSummedDensity (y t) = ρ t) → EqOn y x (Icc 0 τ) ∧ EqOn W V (Icc 0 τ) := by
  have a := d.fieldData.restrict hτ
  obtain ⟨he,-,hd⟩ := spin_density_reproduction hD hv hτ.1 a.lower_pos a.trajectory a.real a.positive
    x d.exchange hb hV hs d.initial_density d.initial_current
  have hρ t (ht : t ∈ Icc 0 τ) := (he t ht).1
  have hB := spin_field_bounded hD hv a.lower_pos a.trajectory a.positive x hb (fun t ht => (hV t ht).2)
  have hreg := hd.regularity_of_reproducing hD hv hτ.1 hB (fun t ht => (hV t ht).1)
    d.exchange d.mixed a.trajectory hρ
  have hpot : AdmissiblePot V τ := ⟨spin_field_continuous hD hv a.lower_pos a.trajectory
    a.positive ⟨hτ.1,le_rfl⟩ x hreg (fun t ht => (hV t ht).2),
    fun t ht => ⟨(hV t ht).1,(hV t ht).2.2.1⟩⟩
  exact ⟨hpot,hd,hreg,hρ,fun W y hW hy hyr => hy.unique_reproducing hD hv a.lower_pos hτ.1
    a.trajectory a.real a.positive d.exchange d.mixed hd hW hpot hyr hρ⟩

end DFT.Continuum.Torus.TimeDependent.Density
