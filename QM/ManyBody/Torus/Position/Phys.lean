/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import QM.ManyBody.Torus.Position.N
import ForMathlib.Analysis.Fourier.TorusMul
import ForMathlib.Analysis.Normed.WeightedL2

/-!
# The density and the external potential in position space

* **Density.** For `Ψ ∈ L²(Λ^N)`, the Fourier coefficients of `ρ_Ψ` (defined in
  `QM/ManyBody/Torus/Defs.lean` as `ρ̂(k) = N ∑_{p⃗} conj Ψ̂(p⃗) Ψ̂(p⃗ + k e₁)`) are those of the
  one-particle marginal of `N |Ψ|²`:
  `ρ̂_Ψ(k) = N ∫_{Λ^N} e^{-ik·y₁} |Ψ(y)|² dy`. The marginal itself,
  `N ∫ |Ψ(x, x₂, …, x_N)|² dx₂ ⋯ dx_N ∈ L¹(Λ)` (the paper's definition), is not constructed here;
  identifying it with `ρ_Ψ` needs Fubini and uniqueness of Fourier coefficients in `L¹`
  (`ρ_Ψ` need not be in `L²`).
* **External potential.** For a potential `V` with absolutely summable coefficients (a continuous
  function; e.g. `V ∈ H²` for `D ≤ 3`), `potAct V Ψ` is the coefficient sequence of the function
  `(∑ⱼ V(x_j)) Ψ(x₁, …, x_N)`.

The interaction and kinetic terms are not treated here (`V_ee` may be unbounded, e.g. Coulomb).

All statements here are *pending approval* (`docs/AGENTS.md` §4).
-/

open DFT DFT.Continuum DFT.Continuum.Torus DFT.Continuum.Torus.TDDFT

namespace QM.ManyBody.Torus

open MeasureTheory UnitAddTorus ForMathlib
open scoped ComplexConjugate

variable {N D : ℕ}

/-- The coordinates of particle `j`: `(proj j y) a = y (j, a)`. -/
def proj (j : Fin N) (y : UnitAddTorus (Fin N × Fin D)) : UnitAddTorus (Fin D) := fun a => y (j, a)

theorem continuous_proj (j : Fin N) : Continuous (proj (D := D) j) :=
  continuous_pi fun a => continuous_apply (j, a)

/-- The momentum label of particle `j` alone, uncurried: `blockMom j q (k, a)` is `q a` if `k = j`
and `0` otherwise. -/
def blockMom (j : Fin N) (q : Mom D) : Fin N × Fin D → ℤ := fun ka => if ka.1 = j then q ka.2 else 0

theorem blockMom_injective (j : Fin N) : Function.Injective (blockMom (D := D) j) := by
  intro q q' h
  funext a
  simpa only [blockMom, ite_true] using congrFun h (j, a)

/-- `mFourier (blockMom j q) y = mFourier q (proj j y)`: a plane wave in particle `j` only. -/
theorem mFourier_blockMom (j : Fin N) (q : Mom D) (y : UnitAddTorus (Fin N × Fin D)) :
    mFourier (blockMom j q) y = mFourier q (proj j y) := by
  simp only [mFourier, ContinuousMap.coe_mk, Fintype.prod_prod_type, blockMom, proj]
  rw [Finset.prod_eq_single j]
  · simp only [ite_true]
  · intro k _ hk
    simp only [hk, ite_false, fourier_zero, Finset.prod_const_one]
  · intro h
    exact absurd (Finset.mem_univ j) h

/-- Shifting particle `j` by `-q`, uncurried and curried. -/
theorem curry_sub_blockMom (pv : Fin N → Mom D) (j : Fin N) (q : Mom D) :
    Function.curry (Function.uncurry pv - blockMom j q) = Function.update pv j (pv j - q) := by
  funext k a
  by_cases hk : k = j
  · subst hk
    simp [blockMom]
  · simp [blockMom, hk]

/-- The coefficients of `y ↦ V (proj j y)` on `Λ^N`. -/
noncomputable def liftPot (j : Fin N) (V : Fn D) : (Fin N × Fin D → ℤ) → ℂ :=
  Function.extend (blockMom j) V 0

theorem summable_liftPot (j : Fin N) {V : Fn D} (hV : Summable V) : Summable (liftPot j V) :=
  (summable_extend_zero (blockMom_injective j)).mpr hV

/-- `y ↦ V (proj j y)` is the continuous function with coefficients `liftPot j V`. -/
theorem contOfCoeff_liftPot (j : Fin N) (V : Fn D) (hV : Summable V)
    (y : UnitAddTorus (Fin N × Fin D)) :
    contOfCoeff (liftPot j V) (summable_liftPot j hV) y = contOfCoeff V hV (proj j y) := by
  rw [contOfCoeff_apply, contOfCoeff_apply, liftPot,
    extend_zero_mul (blockMom_injective j) V fun n => mFourier n y,
    tsum_extend_zero (blockMom_injective j)]
  simp only [mFourier_blockMom]

/-- **The density in position space**: `ρ̂_Ψ(k) = N ∫_{Λ^N} e^{-ik·y₁} |Ψ(y)|² dy`. -/
theorem density_eq_integral [NeZero N] (Ψ : Wf N D) (hΨ : MemL2N Ψ) (m : Mom D) :
    density Ψ m = (N : ℂ) * ∫ y, mFourier (-m) (proj 0 y) * ((‖wfToL2 Ψ hΨ y‖ ^ 2 : ℝ) : ℂ)
      ∂torusMeasure (Fin N × Fin D) := by
  set F := wfToL2 Ψ hΨ
  have hpt : ∀ y, mFourier (-m) (proj 0 y) * ((‖F y‖ ^ 2 : ℝ) : ℂ) =
      conj (F y) * (mFourier (blockMom 0 (-m)) y * F y) := fun y => by
    rw [mFourier_blockMom, Complex.ofReal_pow, ← Complex.conj_mul']
    ring
  have hcoeff : ∀ n, mFourierCoeff F n = wfCoeff Ψ n := fun n => mFourierCoeff_ofCoeff _ _ n
  simp only [hpt]
  rw [integral_conj_mul_mFourier_mul F F, density, rhoBil]
  simp only [hcoeff]
  congr 1
  rw [← (Equiv.curry (Fin N) (Fin D) ℤ).symm.tsum_eq]
  congr 1
  funext pv
  change _ = conj (wfCoeff Ψ (Function.uncurry pv)) *
    wfCoeff Ψ (Function.uncurry pv - blockMom 0 (-m))
  rw [wfCoeff, wfCoeff, Function.curry_uncurry, curry_sub_blockMom,
    sub_neg_eq_add]

/-- **The external potential in position space**: for `V` with summable coefficients,
`potAct V Ψ` is the coefficient sequence of `(∑ⱼ V(x_j)) Ψ`. -/
theorem potAct_eq_mFourierCoeff (V : Fn D) (hV : Summable V) (Ψ : Wf N D) (hΨ : MemL2N Ψ)
    (pv : Fin N → Mom D) :
    potAct V Ψ pv = mFourierCoeff
      (fun y => (∑ j, contOfCoeff V hV (proj j y)) * wfToL2 Ψ hΨ y) (Function.uncurry pv) := by
  rw [mFourierCoeff_sum_mul Finset.univ (fun j y => contOfCoeff V hV (proj j y))
    (fun j => (contOfCoeff V hV).continuous.comp (continuous_proj j))]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hfun : (fun y => contOfCoeff V hV (proj j y) * wfToL2 Ψ hΨ y) =
      fun y => contOfCoeff (liftPot j V) (summable_liftPot j hV) y * wfToL2 Ψ hΨ y := by
    funext y
    rw [contOfCoeff_liftPot]
  rw [hfun, mFourierCoeff_contOfCoeff_mul, liftPot,
    extend_zero_mul (blockMom_injective j) V fun n => mFourierCoeff (wfToL2 Ψ hΨ) _,
    tsum_extend_zero (blockMom_injective j)]
  refine tsum_congr fun q => ?_
  rw [wfToL2, mFourierCoeff_ofCoeff, wfCoeff, curry_sub_blockMom]

end QM.ManyBody.Torus
