/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import ForMathlib.Analysis.Matrix.HermitianCFC
import QM.Finite.Bands.Nearsightedness

/-!
# Certifying occupation from a matrix sign

A Hermitian involution S with R S H = H² + d I for R,d > 0
selects the negative spectral subspace as (1-S)/2. This
criterion avoids solving a quartic for the four-site chain.

## Main results

* `negative_projector` identifies the result with the spectral calculus.
-/

namespace DFT.Lattice.Bridge.Embedding

noncomputable section
open Matrix Real QM.Finite
open scoped InnerProductSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {H S : Matrix ι ι ℂ} {R d : ℝ}

private lemma sign_action {v : ι → ℂ} {e : ℝ} (hv : v ≠ 0)
    (hs : S * S = 1) (hz : (R * e : ℝ) • (S *ᵥ v) = (e ^ 2 + d) • v)
    (hr : 0 < R) (hd : 0 < d) :
    ((1/2 : ℂ) • (1-S)) *ᵥ v = ((if e < 0 then 1 else 0 : ℝ) : ℂ) • v := by
  have hp : 0 < e^2+d := by positivity
  have he : (R*e) • v = (e^2+d) • (S *ᵥ v) := by
    have hh := congrArg (fun w => S *ᵥ w) hz
    simpa only [Matrix.mulVec_smul,mulVec_mulVec,hs,Matrix.one_mulVec] using hh
  have hq : (R*e)^2 = (e^2+d)^2 := by
    apply smul_left_injective ℝ hv
    dsimp only
    rw [sq,sq (e^2+d),← smul_smul,he,smul_comm (R*e) (e^2+d),hz,smul_smul]
  have z : ((1/2 : ℂ) • (1-S)) *ᵥ v = (1/2 : ℂ) • (v-S *ᵥ v) := by
    rw [Matrix.smul_mulVec,Matrix.sub_mulVec,Matrix.one_mulVec]
  rw [z]
  split_ifs with h
  · have hh : R*e = -(e^2+d) := by nlinarith [mul_neg_of_pos_of_neg hr h]
    rw [hh,neg_smul,← smul_neg] at he
    rw [← smul_right_injective _ hp.ne' he,Complex.ofReal_one]
    module
  · have hh : R*e = e^2+d := by nlinarith [mul_nonneg hr.le (le_of_not_gt h)]
    rw [hh] at he
    rw [← smul_right_injective _ hp.ne' he,sub_self,smul_zero,Complex.ofReal_zero,zero_smul]

theorem negative_projector (hH : H.IsHermitian) (hs : S * S = 1)
    (hr : 0 < R) (hd : 0 < d)
    (hx : (R : ℂ) • (S * H) = H * H + (d : ℂ) • 1) :
    specProj H 0 = (1/2 : ℂ) • (1-S) := by
  apply Matrix.toEuclideanLin.injective
  apply hH.eigenvectorBasis.toBasis.ext
  intro i
  apply PiLp.ext
  intro j
  let v := (hH.eigenvectorBasis i).ofLp
  let e := hH.eigenvalues i
  have hv : H *ᵥ v = (e : ℂ) • v := hH.mulVec_eigenvectorBasis i
  have hn : v ≠ 0 := by
    intro hz
    exact hH.eigenvectorBasis.orthonormal.ne_zero i (PiLp.ext fun k => congrFun hz k)
  have he := congrArg (fun X => X *ᵥ v) hx
  simp only [Matrix.smul_mulVec,← Matrix.mulVec_mulVec,hv,Matrix.mulVec_smul,
    Matrix.add_mulVec,Matrix.one_mulVec,smul_smul,← add_smul] at he
  have hz : (R*e : ℝ) • (S *ᵥ v) = (e^2+d) • v := by
    rw [← Complex.coe_smul,← Complex.coe_smul]
    push_cast
    rw [sq]
    exact he
  change (specProj H 0 *ᵥ v) j = (_ *ᵥ v) j
  rw [specProj,hH.cfc_mulVec_of_mulVec_eq hv,sign_action hn hs hz hr hd]
  rfl

end

end DFT.Lattice.Bridge.Embedding
