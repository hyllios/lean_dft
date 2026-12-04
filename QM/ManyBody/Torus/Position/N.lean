/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import QM.ManyBody.Torus.Defs
import ForMathlib.Analysis.Fourier.TorusPosition
import ForMathlib.Analysis.Fourier.TorusPerm

/-!
# `N`-body wavefunctions as functions on the torus `Λ^N`

An `N`-body coefficient function `Ψ : (Fin N → Mom D) → ℂ` is identified with an `L²` function on
`(ℝ/ℤ)^{N×D} = Λ^N`, the coordinate `(j, a)` being the `a`-th Cartesian coordinate of particle `j`;
the momentum labels are matched by currying, `(Fin N × Fin D → ℤ) ≃ (Fin N → Fin D → ℤ)`.
Under this identification the `L²` norm and inner product are integrals over `Λ^N`, and the
exchange symmetry `IsSymm` is the usual statement `Ψ(x_{σ(1)}, …, x_{σ(N)}) = ε(σ) Ψ(x₁, …, x_N)`
almost everywhere, with `ε(σ) = sgn σ` for fermions and `1` for bosons.

## Main definitions and results

* `wfCoeff`, `wfToL2`: the `N`-body function on the torus with coefficients `Ψ`.
* `mFourierCoeff_wfToL2`, `exists_wfToL2_eq`: the correspondence is a bijection.
* `normL2SqN_eq_integral`, `innerN_eq_integral`: norm and inner product as integrals.
* `particlePerm`: permuting particles; `isSymm_iff`: exchange symmetry in position space.

All statements here are *pending approval* (`docs/AGENTS.md` §4).
-/

open DFT DFT.Continuum DFT.Continuum.Torus DFT.Continuum.Torus.TDDFT

namespace QM.ManyBody.Torus

open MeasureTheory UnitAddTorus ForMathlib
open scoped ComplexConjugate

variable {N D : ℕ}

/-- The coefficients of `Ψ` indexed by `Fin N × Fin D → ℤ` (Mathlib's indices for `Λ^N`). -/
def wfCoeff (Ψ : Wf N D) : (Fin N × Fin D → ℤ) → ℂ := fun n => Ψ (Function.curry n)

/-- The coefficients of an `L²` wavefunction stay square summable after uncurrying. -/
theorem summable_sq_wfCoeff {Ψ : Wf N D} (hΨ : MemL2N Ψ) :
    Summable fun n => ‖wfCoeff Ψ n‖ ^ 2 :=
  (Equiv.summable_iff (Equiv.curry (Fin N) (Fin D) ℤ)).mpr hΨ

/-- The `N`-body function on `Λ^N` with Fourier coefficients `Ψ`. -/
noncomputable def wfToL2 (Ψ : Wf N D) (hΨ : MemL2N Ψ) : TorusL2 (Fin N × Fin D) :=
  ofCoeff (wfCoeff Ψ) (summable_sq_wfCoeff hΨ)

/-- The Fourier coefficients of `wfToL2 Ψ` are `Ψ`. -/
theorem mFourierCoeff_wfToL2 (Ψ : Wf N D) (hΨ : MemL2N Ψ) (pv : Fin N → Mom D) :
    mFourierCoeff (wfToL2 Ψ hΨ) (Function.uncurry pv) = Ψ pv := by
  rw [wfToL2, mFourierCoeff_ofCoeff, wfCoeff, Function.curry_uncurry]

/-- Every `L²` function on `Λ^N` comes from a coefficient function in `L²`. -/
theorem exists_wfToL2_eq (g : TorusL2 (Fin N × Fin D)) :
    ∃ (Ψ : Wf N D) (hΨ : MemL2N Ψ), wfToL2 Ψ hΨ = g := by
  have hΨ : MemL2N fun pv : Fin N → Mom D => mFourierCoeff g (Function.uncurry pv) :=
    (Equiv.summable_iff (Equiv.curry (Fin N) (Fin D) ℤ).symm).mpr (summable_sq_mFourierCoeff g)
  refine ⟨_, hΨ, eq_of_mFourierCoeff_eq fun n => ?_⟩
  rw [wfToL2, mFourierCoeff_ofCoeff, wfCoeff, Function.uncurry_curry]

/-- `‖Ψ‖²_{L²} = ∫_{Λ^N} |Ψ|²`. -/
theorem normL2SqN_eq_integral (Ψ : Wf N D) (hΨ : MemL2N Ψ) :
    normL2SqN Ψ = ∫ y, ‖wfToL2 Ψ hΨ y‖ ^ 2 ∂torusMeasure (Fin N × Fin D) := by
  rw [wfToL2, integral_norm_sq_ofCoeff, normL2SqN]
  exact (Equiv.tsum_eq (Equiv.curry (Fin N) (Fin D) ℤ) fun pv => ‖Ψ pv‖ ^ 2).symm

/-- `⟨Φ, Ψ⟩ = ∫_{Λ^N} conj Φ · Ψ`. -/
theorem innerN_eq_integral (Φ Ψ : Wf N D) (hΦ : MemL2N Φ) (hΨ : MemL2N Ψ) :
    innerN Φ Ψ = ∫ y, conj (wfToL2 Φ hΦ y) * wfToL2 Ψ hΨ y ∂torusMeasure (Fin N × Fin D) := by
  rw [wfToL2, wfToL2, integral_conj_mul_ofCoeff, innerN]
  exact (Equiv.tsum_eq (Equiv.curry (Fin N) (Fin D) ℤ) fun pv => conj (Φ pv) * Ψ pv).symm

/-- The permutation of torus coordinates that relabels particles by `σ`:
`(y ∘ particlePerm σ) (j, a) = y (σ j, a)`. -/
def particlePerm (σ : Equiv.Perm (Fin N)) : Fin N × Fin D ≃ Fin N × Fin D :=
  Equiv.prodCongr σ (Equiv.refl _)

/-- Relabelling the particles of a momentum label: uncurried, `n ∘ particlePerm σ`; curried,
`(Function.curry n) ∘ σ`. -/
theorem curry_comp_particlePerm (σ : Equiv.Perm (Fin N)) (n : Fin N × Fin D → ℤ) :
    Function.curry (n ∘ particlePerm σ) = Function.curry n ∘ σ := by
  funext j a
  rfl

/-- The Fourier coefficients of `wfToL2 Ψ` with the particles relabelled by `σ`. -/
theorem mFourierCoeff_comp_particlePerm (Ψ : Wf N D) (hΨ : MemL2N Ψ) (σ : Equiv.Perm (Fin N))
    (n : Fin N × Fin D → ℤ) :
    mFourierCoeff (Lp.compMeasurePreserving
        (fun y : UnitAddTorus (Fin N × Fin D) => y ∘ particlePerm σ)
        (measurePreserving_comp_equiv (particlePerm σ)) (wfToL2 Ψ hΨ)) n =
      Ψ (Function.curry n ∘ σ) := by
  rw [wfToL2, compMeasurePreserving_ofCoeff, mFourierCoeff_ofCoeff, wfCoeff,
    curry_comp_particlePerm]

/-- The Fourier coefficients of a multiple of `wfToL2 Ψ`. -/
theorem mFourierCoeff_smul_wfToL2 (a : ℂ) (Ψ : Wf N D) (hΨ : MemL2N Ψ)
    (n : Fin N × Fin D → ℤ) :
    mFourierCoeff (a • wfToL2 Ψ hΨ) n = a * Ψ (Function.curry n) := by
  have hac : Summable fun n => ‖(a • wfCoeff Ψ) n‖ ^ 2 := by
    simpa only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow] using
      (summable_sq_wfCoeff hΨ).mul_left (‖a‖ ^ 2)
  rw [wfToL2, ← ofCoeff_smul a _ _ hac, mFourierCoeff_ofCoeff, Pi.smul_apply, smul_eq_mul,
    wfCoeff]

/-- **Exchange symmetry in position space**: `IsSymm fermionic Ψ` iff, for every permutation `σ`,
`Ψ(x_{σ(1)}, …, x_{σ(N)}) = ε(σ) Ψ(x₁, …, x_N)` as `L²` functions (i.e. almost everywhere), with
`ε(σ) = sgn σ` for fermions and `1` for bosons. -/
theorem isSymm_iff (fermionic : Bool) (Ψ : Wf N D) (hΨ : MemL2N Ψ) :
    IsSymm fermionic Ψ ↔ ∀ σ : Equiv.Perm (Fin N),
      Lp.compMeasurePreserving (fun y : UnitAddTorus (Fin N × Fin D) => y ∘ particlePerm σ)
          (measurePreserving_comp_equiv (particlePerm σ)) (wfToL2 Ψ hΨ) =
        (if fermionic then ((Equiv.Perm.sign σ : ℤ) : ℂ) else 1) • wfToL2 Ψ hΨ := by
  constructor
  · intro h σ
    refine eq_of_mFourierCoeff_eq fun n => ?_
    rw [mFourierCoeff_comp_particlePerm, mFourierCoeff_smul_wfToL2, h σ]
  · intro h σ pv
    have hc := congrArg
      (fun F : TorusL2 (Fin N × Fin D) => mFourierCoeff (⇑F) (Function.uncurry pv)) (h σ)
    simp only [mFourierCoeff_comp_particlePerm, mFourierCoeff_smul_wfToL2,
      Function.curry_uncurry] at hc
    exact hc

end QM.ManyBody.Torus
