/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# Static density response of a lattice Kohn–Sham branch

Zero-sum site fields give coordinates both for potentials modulo constants and for densities
relative to a fixed reference of the same mass. A branch reproduces the interacting density for
all external potentials in a neighborhood. Its Fréchet derivative gives the response equation.

## Main results

* `staticResponse_dyson` gives the response equation on any differentiable branch.
* `staticResponse_xc_kernel` recovers the exchange–correlation kernel after Hartree subtraction
  when both gauge-fixed responses are invertible.
-/

@[expose] public section

namespace DFT.Lattice.KohnSham

open Filter Topology

/-- Site fields of zero sum, also the tangent space to densities of fixed mass. -/
def zeroSumFields (M : ℕ) : Submodule ℝ (Fin M → ℝ) where
  carrier := {x | ∑ i, x i = 0}
  add_mem' {x y} hx hy := by
    change (∑ i, (x i + y i)) = 0
    rw [Finset.sum_add_distrib, show ∑ i, x i = 0 from hx, show ∑ i, y i = 0 from hy, add_zero]
  zero_mem' := by simp
  smul_mem' c x hx := by
    change (∑ i, c * x i) = 0
    rw [← Finset.mul_sum, show ∑ i, x i = 0 from hx, mul_zero]

variable {M : ℕ}
local notation "Field" => (zeroSumFields M)

/-- Differentiating local density reproduction gives the response Dyson equation in the
zero-sum space. The interaction kernel is the derivative of the Hxc potential. -/
theorem staticResponse_dyson {n ns u : Field → Field} {v : Field}
    {χ χs fHxc : Field →L[ℝ] Field}
    (hn : HasFDerivAt n χ v) (hs : HasFDerivAt ns χs (v + u (n v)))
    (hu : HasFDerivAt u fHxc (n v))
    (hmatch : n =ᶠ[𝓝 v] fun x => ns (x + u (n x))) :
    χ = χs + χs.comp (fHxc.comp χ) := by
  have branch := hs.comp v ((hasFDerivAt_id v).add (hu.comp v hn))
  have eq := hn.unique (branch.congr_of_eventuallyEq hmatch)
  apply ContinuousLinearMap.ext
  intro x
  simpa using DFunLike.congr_fun eq x

/-- If the Hartree derivative is `w`, differentiating the sum of Hartree and xc potentials
and inverting the two physical responses recovers the xc kernel alone. -/
theorem staticResponse_xc_kernel {n ns vHartree vXC : Field → Field} {v : Field}
    (χ χs : Field ≃L[ℝ] Field) {w fxc : Field →L[ℝ] Field}
    (hn : HasFDerivAt n (χ : Field →L[ℝ] Field) v)
    (hs : HasFDerivAt ns (χs : Field →L[ℝ] Field) (v + (vHartree (n v) + vXC (n v))))
    (hH : HasFDerivAt vHartree w (n v)) (hxc : HasFDerivAt vXC fxc (n v))
    (hmatch : n =ᶠ[𝓝 v] fun x => ns (x + (vHartree (n x) + vXC (n x)))) :
    fxc = (χs.symm : Field →L[ℝ] Field) - (χ.symm : Field →L[ℝ] Field) - w := by
  have eq := staticResponse_dyson hn hs (hH.add hxc) hmatch
  apply ContinuousLinearMap.ext
  intro d
  have hd := DFunLike.congr_fun eq (χ.symm d)
  have hinv : χs.symm d = χ.symm d + (w d + fxc d) := by
    simpa using congrArg χs.symm hd
  change fxc d = χs.symm d - χ.symm d - w d
  rw [hinv]
  abel

end DFT.Lattice.KohnSham
