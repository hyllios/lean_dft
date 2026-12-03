/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic.TypeStar

/-!
# Exchange and GW functional derivatives on a finite grid

The labels include both orbitals and imaginary-time points. The sums have unit weights and one
spin species. In the imaginary-time convention the GW self-energy is `-G ⊙ W` and the bubble
polarization is `G ⊙ Gᵀ`, where `⊙` is the entrywise product. The Hartree term is separate.
The trace pairing is complex bilinear and the screened interaction is transpose-symmetric.

## Main results

* `fderiv_psiGW` gives the joint differential in the independent variables `G` and `W`.
* `fderiv_phiExchange` gives the exchange differential at fixed bare interaction.
-/

@[expose] public section

namespace QM.Green

open Matrix
open scoped Matrix.Norms.Elementwise

variable {ι : Type*} [Fintype ι]

/-- First screened-interaction diagram of the Almbladh–von Barth–van Leeuwen functional. -/
noncomputable def psiGW (G W : Matrix ι ι ℂ) : ℂ :=
  -(2 : ℂ)⁻¹ * ∑ a, ∑ b, G a b * G b a * W a b

/-- The exchange diagram at fixed bare interaction `v`. -/
noncomputable def phiExchange (v G : Matrix ι ι ℂ) : ℂ := psiGW G v

/-- The finite-grid functional is a polynomial in the two independent kernels. -/
theorem differentiable_psiGW :
    Differentiable ℂ (fun Z : Matrix ι ι ℂ × Matrix ι ι ℂ => psiGW Z.1 Z.2) := by
  change Differentiable ℂ (fun Z : (ι → ι → ℂ) × (ι → ι → ℂ) =>
    -(2 : ℂ)⁻¹ * ∑ a, ∑ b, Z.1 a b * Z.1 b a * Z.2 a b)
  fun_prop

/-- The joint Fréchet differential is `tr(Σ X) - tr(P Y)/2` for Green's-function variation
`X` and symmetric screened-interaction variation `Y`. -/
theorem fderiv_psiGW (G W X Y : Matrix ι ι ℂ) (hW : W.IsSymm) (hY : Y.IsSymm) :
    fderiv ℂ (fun Z : Matrix ι ι ℂ × Matrix ι ι ℂ => psiGW Z.1 Z.2) (G, W) (X, Y) =
      (-(G.hadamard W) * X).trace - (2 : ℂ)⁻¹ * ((G.hadamard Gᵀ) * Y).trace := by
  have linear (s x : ℂ) : HasDerivAt (fun t : ℂ => s + t * x) x 0 := by
    simpa using ((hasDerivAt_id' (0 : ℂ)).mul_const x).const_add s
  have d := (HasDerivAt.fun_sum (u := Finset.univ) fun a _ =>
    HasDerivAt.fun_sum (u := Finset.univ) fun b _ =>
      (((linear (G a b) (X a b)).mul (linear (G b a) (X b a))).mul
        (linear (W a b) (Y a b)))).const_mul (-(2 : ℂ)⁻¹)
  refine ((differentiable_psiGW (G, W)).lineDeriv_eq_fderiv (v := (X, Y))).symm.trans ?_
  refine d.deriv.trans ?_
  simp only [Pi.mul_apply, zero_mul, add_zero, trace, diag_apply, Matrix.mul_apply,
    Matrix.neg_apply, hadamard_apply, transpose_apply]
  -- Exchanging the labels identifies the two contributions from differentiating G.
  have swap : (∑ a, ∑ b, X a b * G b a * W a b) =
      ∑ a, ∑ b, G a b * W a b * X b a := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hW.apply a b]
    ring
  have reorder (a b) : G a b * X b a * W a b = G a b * W a b * X b a := by ring
  have bubble : (∑ a, ∑ b, G a b * G b a * Y b a) = ∑ a, ∑ b, G a b * G b a * Y a b :=
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hY.apply a b]
  simp only [add_mul, Finset.sum_add_distrib, swap, reorder, bubble, neg_mul,
    Finset.sum_neg_distrib]
  ring

/-- With the bare interaction held fixed, the exchange self-energy generates the differential. -/
theorem fderiv_phiExchange (v G X : Matrix ι ι ℂ) (hv : v.IsSymm) :
    fderiv ℂ (phiExchange v) G X = (-(G.hadamard v) * X).trace := by
  have d := (differentiable_psiGW (G, v)).hasFDerivAt.comp (f := fun A => (A, v)) G
    (hasFDerivAt_prodMk_left (𝕜 := ℂ) G v)
  rw [show fderiv ℂ (phiExchange v) G = _ from d.fderiv]
  change fderiv ℂ (fun Z : Matrix ι ι ℂ × Matrix ι ι ℂ => psiGW Z.1 Z.2) (G, v) (X, 0) = _
  simpa using fderiv_psiGW G v X 0 hv isSymm_zero

/-- On one grid point the diagram is the scalar monomial `-g² w / 2`. -/
theorem psiGW_single (g w : ℂ) :
    psiGW (Matrix.of fun _ _ : Fin 1 => g) (Matrix.of fun _ _ => w) = -(2 : ℂ)⁻¹ * g ^ 2 * w := by
  simp [psiGW, pow_two, mul_assoc]

end QM.Green
