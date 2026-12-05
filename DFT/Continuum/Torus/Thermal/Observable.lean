/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.Thermal.FormCore
import Mathlib.Analysis.Normed.Module.RCLike.Extend

/-!
# Bounded perturbations detected by the physical density

## Main results

* `local_residual` identifies the energy difference between eigenstates of two
  potentials differing by a bounded density observable.
-/

noncomputable section

namespace DFT.Continuum.Torus.Thermal

open ForMathlib InnerProductSpace QM.ManyBody.Torus.Ring DFT.Continuum.Torus.GroundState
open scoped InnerProductSpace

variable {n : ℕ}

def localPotential (L : StrongDual ℝ CircleL1) : RingDual :=
  L.comp ⟨densityEmbedding, densityEmbedding_continuous⟩

private def mixed (n : ℕ) (L : StrongDual ℝ CircleL1) :
    fermionSpace n →L[ℝ] fermionSpace n →L[ℝ] ℝ :=
  let U := (PiLp.continuousLinearEquiv 2 ℝ _).toContinuousLinearMap.comp
    ((fermionSpace n).subtypeL.restrictScalars ℝ)
  let B := (L.postcomp _).comp (densityPairing.bilinearComp U U)
  (1/2 : ℝ) • (B + B.flip)

private lemma mixed_symm (L : StrongDual ℝ CircleL1) (x y : fermionSpace n) :
    mixed n L x y = mixed n L y x := by
  change 1/2 * (L (densityPairing x.val.ofLp y.val.ofLp) + L (densityPairing y.val.ofLp x.val.ofLp)) =
    1/2 * (L (densityPairing y.val.ofLp x.val.ofLp) + L (densityPairing x.val.ofLp y.val.ofLp))
  rw [add_comm]

private lemma mixed_diag (L : StrongDual ℝ CircleL1) (a : FormDomain n) :
    mixed n L (physicalInclusion n (graphEquiv n a)) (physicalInclusion n (graphEquiv n a)) =
      localPotential L (totalDensityRep a.val a.prop.1) := by
  change 1/2 * (L (densityPairing a.val a.val) + L (densityPairing a.val a.val)) =
    L (densityEmbedding (totalDensityRep a.val a.prop.1))
  rw [densityEmbedding_diagonal]
  ring

def localVector (L : StrongDual ℝ CircleL1) (x : fermionSpace n) : fermionSpace n :=
  (toDual ℂ (fermionSpace n)).symm (StrongDual.extendRCLike (mixed n L x))

theorem localVector_norm (L : StrongDual ℝ CircleL1) (x : fermionSpace n) :
    ‖localVector L x‖ ≤ ‖mixed n L‖ * ‖x‖ := by
  unfold localVector
  rw [LinearIsometryEquiv.norm_map, StrongDual.norm_extendRCLike]
  exact (mixed n L).le_opNorm x

private lemma localVector_re (L : StrongDual ℝ CircleL1) (x y : fermionSpace n) :
    (⟪localVector L x, y⟫_ℂ).re = mixed n L x y := by
  unfold localVector
  rw [toDual_symm_apply]
  exact StrongDual.re_extendRCLike_apply (𝕜 := ℂ) (mixed n L x) y

theorem localVector_diag (L : StrongDual ℝ CircleL1) {W : RingInteraction n} {v : RingDual}
    (s : RingSpectrum W v) (i : s.Index) :
    (⟪localVector L (s.basis i), s.basis i⟫_ℂ).re = localPotential L (stateDensity (s.u i)) := by
  rw [localVector_re, ← s.inclusion_eigen]
  exact mixed_diag L _

def localBound (n : ℕ) (L : StrongDual ℝ CircleL1) := ‖mixed n L‖

theorem localVector_unit_bound (L : StrongDual ℝ CircleL1) {W : RingInteraction n} {v : RingDual}
    (s : RingSpectrum W v) (i : s.Index) : ‖localVector L (s.basis i)‖ ≤ localBound n L := by
  simpa only [localBound,s.basis.orthonormal.1,mul_one] using localVector_norm L (s.basis i)

private lemma pairing_change (W : RingInteraction n) (v w : RingDual) (L : StrongDual ℝ CircleL1)
    (t : ℝ) (hw : w = v + t • localPotential L) (x y : formGraph n) :
    shiftedPairing W w x y = shiftedPairing W v x y +
      t * mixed n L (physicalInclusion n x) (physicalInclusion n y) +
      (ringShift W w - ringShift W v) * (⟪physicalInclusion n x,physicalInclusion n y⟫_ℂ).re := by
  have diag (z : formGraph n) : shiftedPairing W w z z = shiftedPairing W v z z +
      t * mixed n L (physicalInclusion n z) (physicalInclusion n z) +
      (ringShift W w - ringShift W v) * (⟪physicalInclusion n z,physicalInclusion n z⟫_ℂ).re := by
    obtain ⟨a,rfl⟩ := (graphEquiv n).surjective z
    rw [shiftedPairing_diag, shiftedPairing_diag, mixed_diag]
    have mass : (⟪physicalInclusion n (graphEquiv n a),physicalInclusion n (graphEquiv n a)⟫_ℂ).re =
        spinMass a := by
      exact (norm_sq_eq_re_inner (𝕜 := ℂ) (physicalInclusion n (graphEquiv n a))).symm.trans
        (PiLp.norm_sq_eq_of_L2 _ _)
    rw [mass, hw]
    simp only [add_apply,smul_apply,smul_eq_mul]
    ring
  have H := diag (x+y)
  have sym : (⟪physicalInclusion n y,physicalInclusion n x⟫_ℂ).re =
      (⟪physicalInclusion n x,physicalInclusion n y⟫_ℂ).re := inner_re_symm (𝕜 := ℂ) _ _
  simp only [map_add,add_apply,inner_add_left,inner_add_right,Complex.add_re,
    shiftedPairing_symmetric W w y x, shiftedPairing_symmetric W v y x,
    mixed_symm L (physicalInclusion n y) (physicalInclusion n x),
    sym] at H
  linarith [diag x,diag y]

-- heartbeats: transport the two weak eigenvalue equations through the graph inclusion.
set_option maxHeartbeats 800000 in
theorem local_residual {W : RingInteraction n} {v w : RingDual} (s : RingSpectrum W v)
    (u : RingSpectrum W w) (L : StrongDual ℝ CircleL1) (t : ℝ) (hw : w = v + t • localPotential L)
    (i : s.Index) (j : u.Index) :
    ((u.E j - s.E i : ℝ) : ℂ) * ⟪s.basis i,u.basis j⟫_ℂ =
      (t : ℂ) * ⟪localVector L (s.basis i),u.basis j⟫_ℂ := by
  let a := graphEquiv n (s.u i).val
  let b := graphEquiv n (u.u j).val
  have re (c : ℂ) : (u.E j - s.E i) * (⟪s.basis i,c • u.basis j⟫_ℂ).re =
      t * (⟪localVector L (s.basis i), c • u.basis j⟫_ℂ).re := by
    have H := pairing_change W v w L t hw a (c • b)
    rw [shiftedPairing_symmetric W w, pairing_of_inverse_eigen (u.shifted_pos j).ne'
      (u.inclusion_eigen j) (u.inverse j)] at H
    have ev := pairing_of_inverse_eigen (s.shifted_pos i).ne' (s.inclusion_eigen i)
      (s.inverse i) 1 (c • b)
    simp only [one_smul] at ev
    rw [show shiftedPairing W v a (c • b) = _ from ev, map_smul,
      show physicalInclusion n a = _ from s.inclusion_eigen i,
      show physicalInclusion n b = _ from u.inclusion_eigen j, ← localVector_re,
      show (⟪c • u.basis j,s.basis i⟫_ℂ).re = (⟪s.basis i,c • u.basis j⟫_ℂ).re from inner_re_symm (𝕜 := ℂ) _ _] at H
    linarith
  apply Complex.ext
  · simpa [Complex.mul_re] using re 1
  · have H := re Complex.I
    simp [inner_smul_right,Complex.mul_re,Complex.mul_im] at H ⊢
    linarith

end DFT.Continuum.Torus.Thermal
