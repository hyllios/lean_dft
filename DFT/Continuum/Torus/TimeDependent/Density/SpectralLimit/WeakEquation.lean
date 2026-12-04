/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Spectral.Pilot
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Weak Schrödinger equation on a closed time interval

## Main results

`SpectralWeakEquation` tests the physical Hamiltonian against spatial H² vectors.
The time tests are absolutely continuous sector curves with an integrable velocity,
and the integrable graph component agrees almost everywhere with their Hamiltonian
image. This allows traces at both ends of every subinterval. A graph-valued H¹
curve has this regularity on any finite interval.
Statements pending approval.
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Complex Set MeasureTheory
open scoped InnerProductSpace

variable {N D : ℕ} {fermionic : Bool}
local notation3 "S" => ↥(exchangeSector N D fermionic)

/-- The primitive representation uses the absolutely continuous time representative.
Testing only needs L¹ in the sector for the velocity and both graph components. -/
structure SpectralWeakTest (Vee : Fn D) (t : ℝ) (y v A : ℝ → S) : Prop where
  value_integrable : IntervalIntegrable y volume 0 t
  velocity_integrable : IntervalIntegrable v volume 0 t
  image_integrable : IntervalIntegrable A volume 0 t
  primitive : ∀ r ∈ Icc 0 t, y r = y 0 + ∫ s in (0 : ℝ)..r, v s
  graph : ∀ᵐ r ∂volume.restrict (Ioc 0 t), MemHsN 2 (y r).val ∧
    hamAct Vee 0 (y r).val = (A r).val

/-- Integration by parts in time, with the Hamiltonian acting on the test vector.
Here `x₀` is the initial trace and `F` is the unprojected forcing. -/
def SpectralWeakEquation (Vee : Fn D) (τ : ℝ) (x₀ : S) (x F : ℝ → S) : Prop :=
  ∀ t ∈ Icc 0 τ, ∀ y v A : ℝ → S, SpectralWeakTest Vee t y v A →
    inner ℂ (y t) (x t) - inner ℂ (y 0) x₀ =
      ∫ s in (0 : ℝ)..t, inner ℂ (v s) (x s) -
        I * (inner ℂ (A s) (x s) + inner ℂ (y s) (F s))

end DFT.Continuum.Torus.TimeDependent.Density
