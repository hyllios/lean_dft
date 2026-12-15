/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.ThermalSquare
import DFT.Lattice.KohnSham.InvisibleFields

/-!
# Invisible fields for the two-fermion square

The four nonzero components of the common ground vector impose four
pair-sum constraints. In the mean-zero gauge these leave exactly one line.

## Main results

* `scalar_action_iff` characterizes that line.
* `field_difference` places the two thermal test fields on it by subtraction.
-/

namespace DFT.Lattice.Bridge.Square

open DFT.Lattice.HK DFT.Lattice.KohnSham DFT.Lattice.KohnSham.Static
noncomputable section

private abbrev X := EuclideanSpace ℂ (Fin 6)

/-- Site occupations in the configuration order of the square Hamiltonian. -/
def siteOp (i : Fin 4) : X →L[ℂ] X :=
  (Matrix.toEuclideanLin (Matrix.diagonal fun j => (occ4 i j : ℂ))).toContinuousLinearMap

/-- The shared ground vector before normalization. -/
def squareVector : X := WithLp.toLp 2 ![0, 2, 1, 4, 2, 0]

private lemma site_apply (i : Fin 4) (x : X) (j : Fin 6) :
    (siteOp i x).ofLp j = (occ4 i j : ℂ) * x.ofLp j :=
  Matrix.mulVec_diagonal (fun k => (occ4 i k : ℂ)) x.ofLp j

private lemma coupled (w : zeroSumFields 4) (j : Fin 6) :
    (coupling siteOp w squareVector).ofLp j =
      ((∑ i, w.val i * occ4 i j : ℝ) : ℂ) * squareVector.ofLp j := by
  change ((∑ i, w.val i • siteOp i) squareVector).ofLp j = _
  rw [sum_apply]
  let L : X →L[ℂ] ℂ := EuclideanSpace.proj j
  change L (∑ i, (w.val i • siteOp i) squareVector) = _
  rw [map_sum, Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_apply]
  change ((w.val i • siteOp i squareVector) : X).ofLp j = _
  rw [PiLp.smul_apply, Complex.real_smul, site_apply, Complex.ofReal_mul, mul_assoc]

/-- At both fields, the scalar-action criterion leaves exactly one direction. -/
theorem scalar_action_iff (w : zeroSumFields 4) :
    (∃ c : ℂ, coupling siteOp w squareVector = c • squareVector) ↔
      ∃ t : ℝ, w.val = ![t, t, -t, -t] := by
  constructor
  · rintro ⟨c, hc⟩
    have h (j : Fin 6) := congrArg (fun x : X => (x.ofLp j).re) hc
    have h₁ := h 1
    have h₂ := h 2
    have h₄ := h 4
    simp only [coupled] at h₁ h₂ h₄
    simp [PiLp.smul_apply, occ4, Fin.sum_univ_succ, squareVector,
      Complex.mul_re] at h₁ h₂ h₄
    have hs : ∑ i, w.val i = 0 := w.property
    simp [Fin.sum_univ_succ] at hs
    refine ⟨w.val 0, ?_⟩
    funext i
    fin_cases i <;> simp <;> linarith
  · rintro ⟨t, ht⟩
    refine ⟨0, ?_⟩
    apply PiLp.ext
    intro j
    rw [coupled, ht, zero_smul]
    fin_cases j <;> simp [Fin.sum_univ_succ, occ4, squareVector]

theorem field_difference :
    secondField - firstField = ![(1 : ℝ) / 2, 1 / 2, -1 / 2, -1 / 2] := by
  funext i
  fin_cases i <;> norm_num [firstField, secondField]

end
end DFT.Lattice.Bridge.Square
