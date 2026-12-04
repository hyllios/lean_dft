/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import QM.ManyBody.Torus.Defs

/-!
# TDDFT on the torus in momentum space: the statement of Theorem 2.6 of Lauritsen–Lewin–Oldenburg

The density space, admissible potentials and the inverse problem of arXiv:2611.22942, Sec. 2, in
Fourier coefficients on the periodic box `Λ = [0,1]^D`. The one-body objects are in
`ForMathlib/Analysis/Fourier/TorusSobolev.lean`, the `N`-body objects (wave functions, Sobolev
classes, Hamiltonian, solutions, density and current) in `QM/ManyBody/Torus/Defs.lean`.

Time-dependent objects are curves `ℝ → (coefficients)`; continuity and differentiability are with
respect to the `H^s` norm on `[0, T]`.

All definitions here are *pending approval* (repository rule `docs/AGENTS.md` §4).

## Main definitions

* `InD`: the density space `𝒟`.
* `AdmissiblePot`, `Reproduces`, `DensityData`: admissible potentials, reproduction of `ρ`, and the
  hypotheses on the data.
* `InverseProblem`: the statement of Theorem 2.6.
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Complex Filter Set Topology
open scoped ComplexConjugate

variable {D N : ℕ}

/-! ## The density space -/

/-- The density space `𝒟 = C⁰([0,T]; H⁴) ∩ C¹([0,T]; H²) ∩ C²([0,T]; L²)`, with the derivatives
`ρ' = ∂ₜρ` (in `H²`) and `ρ'' = ∂ₜ²ρ` (in `L²`, i.e. `H⁰`) given explicitly. -/
def InD (ρ ρ' ρ'' : ℝ → Fn D) (T : ℝ) : Prop :=
  ContHs 4 ρ T ∧ HasDerivHs 2 ρ ρ' T ∧ ContHs 2 ρ' T ∧ HasDerivHs 0 ρ' ρ'' T ∧ ContHs 0 ρ'' T

/-! ## The statement of Theorem 2.6 -/

variable [NeZero N]

/-- Admissible potentials on `[0,T]`: real, mean zero, in `C⁰([0,T]; H²)`. -/
def AdmissiblePot (V : ℝ → Fn D) (T : ℝ) : Prop :=
  ContHs 2 V T ∧ ∀ t ∈ Icc 0 T, IsReal (V t) ∧ V t 0 = 0

/-- `V` reproduces `ρ` on `[0,T]` from `Ψ₀`: the Schrödinger solution with potential `V` has
density `ρ(t)` for all `t ∈ [0,T]`. -/
def Reproduces (Vee : Fn D) (V : ℝ → Fn D) (Ψ₀ : Wf N D) (ρ : ℝ → Fn D) (T : ℝ) : Prop :=
  ∃ Ψ : ℝ → Wf N D, IsSolution Vee V Ψ₀ T Ψ ∧ ∀ t ∈ Icc 0 T, density (Ψ t) = ρ t

/-- The hypotheses of Theorem 2.6 on the initial state and the density trajectory. -/
structure DensityData (N : ℕ) [NeZero N] (fermionic : Bool) (Ψ₀ : Wf N D)
    (ρ ρ' ρ'' : ℝ → Fn D) (T c : ℝ) : Prop where
  T_pos : 0 < T
  symm : IsSymm fermionic Ψ₀
  mem_H2 : MemHsN 2 Ψ₀
  mem_H12 : MemH12 Ψ₀
  normalized : normL2SqN Ψ₀ = 1
  mem_D : InD ρ ρ' ρ'' T
  real : ∀ t ∈ Icc 0 T, IsReal (ρ t)
  normalization : ∀ t ∈ Icc 0 T, ρ t 0 = N
  init_density : ρ 0 = density Ψ₀
  init_current : ρ' 0 = -divCurrent Ψ₀
  c_pos : 0 < c
  positivity : ∀ t ∈ Icc 0 T, ∀ x, c ≤ (pointValue (ρ t) x).re

/-- **Theorem 2.6** (statement): there is `0 < T' ≤ T` and a unique admissible potential on
`[0,T']` whose Schrödinger evolution from `Ψ₀` reproduces `ρ`. -/
def InverseProblem (Vee : Fn D) (Ψ₀ : Wf N D) (ρ : ℝ → Fn D) (T : ℝ) : Prop :=
  ∃ T' ∈ Ioc 0 T, ∃ V : ℝ → Fn D, AdmissiblePot V T' ∧ Reproduces Vee V Ψ₀ ρ T' ∧
    ∀ V' : ℝ → Fn D, AdmissiblePot V' T' → Reproduces Vee V' Ψ₀ ρ T' → ∀ t ∈ Icc 0 T', V' t = V t

end DFT.Continuum.Torus.TimeDependent.Density
