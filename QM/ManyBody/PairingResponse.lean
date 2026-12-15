/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Pairing
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# First-order idempotence of generalized densities

## Main results

* `projector_tangent` proves that a two-sided differentiable path of positive
  contractions through a projector has zero first derivative of the defect.
* `generalizedRDM_tangent` specializes this to normalized Fock states.
-/

namespace QM.ManyBody

open Matrix Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma defect_nonneg {A : Matrix ι ι ℂ} (ha : A.PosSemidef)
    (hb : (1 - A).PosSemidef) : (A - A * A).PosSemidef := by
  have h := (ha.conjTranspose_mul_mul_same (1 - A)).add
    (hb.conjTranspose_mul_mul_same A)
  rw [hb.isHermitian.eq, ha.isHermitian.eq] at h
  convert h using 1
  noncomm_ring

private lemma zero_derivative {Γ : ℝ → Matrix ι ι ℂ} {D : Matrix ι ι ℂ}
    (hd : HasDerivAt (Γ - Γ * Γ) D 0) (hp : Γ 0 * Γ 0 = Γ 0)
    (hb : ∀ᶠ t in 𝓝 0, (Γ t).PosSemidef ∧ (1 - Γ t).PosSemidef) : D = 0 := by
  have hf : (Γ - Γ * Γ) 0 = 0 := by simp [hp]
  have hn : ∀ᶠ t in 𝓝 0, ((Γ - Γ * Γ) t).PosSemidef :=
    hb.mono fun _ hu => defect_nonneg hu.1 hu.2
  have hc := isClosed_setOfPred_posSemidef (n := ι) (R := ℂ)
  have hdpos : D.PosSemidef := by
    refine hc.mem_of_tendsto hd.tendsto_slope_zero_right ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hn] with t ht hu
    change 0 < t at ht
    simpa [hf] using hu.smul (inv_nonneg.mpr ht.le)
  have hm : (-D).PosSemidef := by
    refine hc.mem_of_tendsto hd.tendsto_slope_zero_left.neg ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hn] with t ht hu
    change t < 0 at ht
    simpa [hf, neg_smul] using hu.smul (neg_nonneg.mpr (inv_nonpos.mpr ht.le))
  exact le_antisymm (neg_nonneg.mp (nonneg_iff_posSemidef.mpr hm))
    (nonneg_iff_posSemidef.mpr hdpos)

/-- Two-sided differentiability and the Pauli bounds force the tangent equation.
No choice of eigenvectors or translation invariance is needed. -/
theorem projector_tangent {Γ : ℝ → Matrix ι ι ℂ} {D : Matrix ι ι ℂ}
    (hd : HasDerivAt Γ D 0) (hp : Γ 0 * Γ 0 = Γ 0)
    (hb : ∀ᶠ t in 𝓝 0, (Γ t).PosSemidef ∧ (1 - Γ t).PosSemidef) :
    Γ 0 * D + D * Γ 0 = D ∧ HasDerivAt (fun t => Γ t - Γ t * Γ t) 0 0 := by
  have h := hd.sub (hd.mul hd)
  have hz := zero_derivative h hp hb
  rw [hz] at h
  exact ⟨(add_comm _ _).trans (sub_eq_zero.mp hz).symm, h⟩

/-- At a projector the generalized density stays idempotent through first order. -/
theorem generalizedRDM_tangent {M : ℕ} {ρ : ℝ → FockOp M}
    {D : Matrix (Fin M ⊕ Fin M) (Fin M ⊕ Fin M) ℂ}
    (hρ : ∀ᶠ t in 𝓝 0, (ρ t).PosSemidef ∧ (ρ t).trace = 1)
    (hd : HasDerivAt (fun t => generalizedRDM (ρ t)) D 0)
    (hp : generalizedRDM (ρ 0) * generalizedRDM (ρ 0) = generalizedRDM (ρ 0)) :
    generalizedRDM (ρ 0) * D + D * generalizedRDM (ρ 0) = D :=
  (projector_tangent hd hp (hρ.mono fun _ h =>
    ⟨generalizedRDM_posSemidef h.1, one_sub_generalizedRDM_posSemidef h.1 h.2⟩)).1

end QM.ManyBody
