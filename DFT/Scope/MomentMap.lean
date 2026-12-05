/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import DFT.Scope.Basic
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# The density of a Lie-algebra scope as a moment map

Use the projector model of pure states. A skew-Hermitian generator `X` couples to
the Hermitian observable `iX`. Its expectation is a component of the moment map
of the conjugation action (Wang–Liebert–Penz–Schilling, Theorem VIII.1).

## Main results

* `lieDensity_eq_densPure` identifies this dual pairing with the scope density.
* `fubiniStudyPairing_congr` shows that the orbit form depends only on the tangent vectors.
* `hasDerivAt_densPure_orbit` gives the Hamiltonian identity along unitary orbits.
* `lieDensity_conj` gives coadjoint equivariance for unitaries preserving the algebra.
-/

namespace DFT.Scope

open Matrix Complex NormedSpace
open scoped Matrix.Norms.L2Operator

attribute [local instance 100] LieRing.ofAssociativeRing

variable {d m : Type*} [Fintype d] [DecidableEq d]

/-- Restrict the trace pairing with the observable `iX` to a real matrix Lie algebra.
On skew-Hermitian generators this is the density paired with a Hermitian observable. -/
noncomputable def lieDensity (𝔨 : LieSubalgebra ℝ (Matrix d d ℂ)) (P : Matrix d d ℂ) :
    Module.Dual ℝ 𝔨 where
  toFun X := trv (I • (X : Matrix d d ℂ)) P
  map_add' X Y := by simp [smul_add, trv_add]
  map_smul' r X := by
    change trv (I • (r • (X : Matrix d d ℂ))) P = r * trv (I • (X : Matrix d d ℂ)) P
    rw [smul_comm I r, trv_smul]

variable (𝔨 : LieSubalgebra ℝ (Matrix d d ℂ))

/-- If the potential represents `iX`, its pairing with the ordinary pure-state density
is the moment-map component at the corresponding rank-one projector. -/
theorem lieDensity_eq_densPure [Fintype m] (S : Scope ℂ d m) (X : 𝔨)
    (v : m → ℝ) (hv : S.pot v = I • (X : Matrix d d ℂ)) (ψ : d → ℂ) :
    lieDensity 𝔨 (vecMulVec ψ (star ψ)) X = S.densPure ψ ⬝ᵥ v := by
  change trv (I • X.val) (vecMulVec ψ (star ψ)) = _
  rw [trv_pure, ← hv, S.expv_pot]

/-- The Fubini–Study form on the orbit tangents `[X,P]` and `[Y,P]`, in generator
coordinates. On rank-one projectors use the normalization `Re(i tr(P[X,Y]))`. -/
noncomputable def fubiniStudyPairing (P X Y : Matrix d d ℂ) : ℝ := trv (I • ⁅X, Y⁆) P

private lemma pairing_eq_tangent (P X Y : Matrix d d ℂ) :
    fubiniStudyPairing P X Y = trv (I • X) ⁅Y, P⁆ := by
  simp only [fubiniStudyPairing, trv, Ring.lie_def, Matrix.mul_smul, trace_smul,
    Matrix.mul_sub, Matrix.sub_mul, trace_sub, ← Matrix.mul_assoc]
  rw [trace_mul_cycle Y P X, trace_mul_cycle X Y P]

private lemma pairing_swap (P X Y : Matrix d d ℂ) :
    fubiniStudyPairing P Y X = -fubiniStudyPairing P X Y := by
  rw [fubiniStudyPairing, ← lie_skew Y X]
  simp only [fubiniStudyPairing, trv, smul_neg, Matrix.mul_neg, trace_neg, map_neg]

/-- The form descends to tangent vectors, including at a projector with a stabilizer. -/
theorem fubiniStudyPairing_congr (P X X' Y Y' : Matrix d d ℂ)
    (hx : ⁅X, P⁆ = ⁅X', P⁆) (hy : ⁅Y, P⁆ = ⁅Y', P⁆) :
    fubiniStudyPairing P X Y = fubiniStudyPairing P X' Y' := by
  calc
    _ = - fubiniStudyPairing P Y X := pairing_swap P Y X
    _ = - fubiniStudyPairing P Y X' := by simp only [pairing_eq_tangent, hx]
    _ = fubiniStudyPairing P X' Y := (pairing_swap P Y X').symm
    _ = _ := by simp only [pairing_eq_tangent, hy]

/-- Along `exp(tY) P exp(-tY)`, the derivative of the density component of `X`
is the orbit form on the two fundamental vectors. The trace identity extends
from skew-Hermitian generators and rank-one projectors to arbitrary matrices. -/
theorem hasDerivAt_lieDensity_orbit (P : Matrix d d ℂ) (X : 𝔨) (Y : Matrix d d ℂ) :
    HasDerivAt (fun t : ℝ => lieDensity 𝔨 (exp (t • Y) * P * exp (t • (-Y))) X)
      (fubiniStudyPairing P X Y) 0 := by
  have dExp (A : Matrix d d ℂ) :
      HasDerivAt (fun t : ℝ => exp (t • A)) A 0 := by
    simpa using hasDerivAt_exp_smul_const A (0 : ℝ)
  have dOrbit := ((dExp Y).mul_const P).mul (dExp (-Y))
  let L := Complex.reCLM.comp ((traceLinearMap d ℝ ℂ).comp
    (LinearMap.mulRight ℝ (I • (X : Matrix d d ℂ)))).toContinuousLinearMap
  rw [pairing_eq_tangent]
  apply L.hasFDerivAt.comp_hasDerivAt
  simpa [Ring.lie_def, sub_eq_add_neg, add_comm, Pi.mul_apply] using! dOrbit

/-- The Hamiltonian identity in the original pure-state density coordinates. The
skew-Hermitian generator rotates the state as a unitary one-parameter group. -/
theorem hasDerivAt_densPure_orbit [Fintype m] (S : Scope ℂ d m) (X : 𝔨)
    (v : m → ℝ) (hv : S.pot v = I • X.val) (ψ : d → ℂ)
    (Y : Matrix d d ℂ) (hY : star Y = -Y) :
    HasDerivAt (fun t : ℝ => S.densPure (exp (t • Y) *ᵥ ψ) ⬝ᵥ v)
      (fubiniStudyPairing (vecMulVec ψ (star ψ)) X Y) 0 := by
  have adj (t : ℝ) : (exp (t • Y))ᴴ = exp (t • (-Y)) := by
    change star (exp (t • Y)) = _
    rw [star_exp, star_smul, star_trivial, hY]
  simpa only [← lieDensity_eq_densPure 𝔨 S X v hv, star_mulVec, adj,
    mul_vecMulVec, vecMulVec_mul] using
    hasDerivAt_lieDensity_orbit 𝔨 (vecMulVec ψ (star ψ)) X Y

/-- Under conjugation the dual component transforms by inverse conjugation of the
generator. Membership of the conjugate is automatic for a normalizing unitary. -/
theorem lieDensity_conj (P : Matrix d d ℂ) (U : Matrix.unitaryGroup d ℂ) (X : 𝔨)
    (hX : (U : Matrix d d ℂ)ᴴ * X.val * U ∈ 𝔨) :
    lieDensity 𝔨 ((U : Matrix d d ℂ) * P * (U : Matrix d d ℂ)ᴴ) X =
      lieDensity 𝔨 P ⟨_, hX⟩ := by
  simp only [lieDensity, LinearMap.coe_mk, AddHom.coe_mk, trv, Matrix.mul_smul, trace_smul]
  congr 2
  rw [Matrix.mul_assoc (U : Matrix d d ℂ) P, Matrix.mul_assoc (U : Matrix d d ℂ),
    trace_mul_comm (U : Matrix d d ℂ)]
  simp only [Matrix.mul_assoc]

end DFT.Scope
