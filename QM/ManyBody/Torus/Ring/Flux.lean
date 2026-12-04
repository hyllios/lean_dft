/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Ground energy and persistent current on the unit ring

For dimensionless flux `φ`, the covariant momentum is `-i ∂ₓ - 2πφ`.
The energy is its squared norm, written in the Fourier basis of the unit circle.

## Main results

* `isLeast_fluxEnergy` gives the variational minimum over normalized finite-energy states.
* `fluxGroundEnergy_periodic` and `hasDerivAt_fluxGroundEnergy` give its period and slope.
* `fluxModeEnergy_eq_ground_half_iff` and `planeWave_current` describe a level crossing.
-/

public section

namespace QM.ManyBody.Torus.Ring

open AddCircle Complex Filter MeasureTheory Real Set
open scoped Topology ComplexConjugate

/-- Kinetic energy of Fourier mode `m` at flux `φ`. -/
noncomputable def fluxModeEnergy (φ : ℝ) (m : ℤ) := 4 * π ^ 2 * (φ - m) ^ 2

/-- At zero flux the Fourier mode has the free kinetic energy. -/
theorem fluxModeEnergy_zero_flux (k : ℤ) : fluxModeEnergy 0 k = (2 * π * k) ^ 2 := by
  simp only [fluxModeEnergy, zero_sub, neg_sq]
  ring

/-- The value of the lowest Fourier branch, evaluated at a nearest integer. -/
noncomputable def fluxGroundEnergy (φ : ℝ) := fluxModeEnergy φ (round φ)

/-- Fourier form of the magnetic kinetic energy. Convergence is part of the domain. -/
def HasFluxEnergy (φ : ℝ) (ψ : Lp ℂ 2 (haarAddCircle (T := 1))) (E : ℝ) : Prop :=
  HasSum (fun m ↦ fluxModeEnergy φ m * ‖fourierCoeff ψ m‖ ^ 2) E

theorem fluxGroundEnergy_le_mode (φ : ℝ) (m : ℤ) : fluxGroundEnergy φ ≤ fluxModeEnergy φ m :=
  mul_le_mul_of_nonneg_left (sq_le_sq.mpr (round_le φ m)) (by positivity)

/-- A normalized Fourier basis state has exactly the energy of its branch. -/
theorem planeWave_hasFluxEnergy (φ : ℝ) (m : ℤ) :
    HasFluxEnergy φ (fourierLp 2 m) (fluxModeEnergy φ m) := by
  have hc := (fourierCoeff_congr_ae (coeFn_fourierLp (T := (1 : ℝ)) 2 m)).trans
    (fourierCoeff_fourier m)
  unfold HasFluxEnergy
  rw [hc]
  let term (j : ℤ) := fluxModeEnergy φ j * ‖(Pi.single m 1 : ℤ → ℂ) j‖ ^ 2
  have hs : HasSum term (term m) :=
    hasSum_single m (fun j hj ↦ by simp [term, Pi.single_eq_of_ne hj])
  have hm : term m = fluxModeEnergy φ m := by simp [term]
  exact hm ▸ hs

/-- Ground energy as an attained minimum on the full Fourier form domain. -/
theorem isLeast_fluxEnergy (φ : ℝ) :
    IsLeast {E | ∃ ψ, ‖ψ‖ = 1 ∧ HasFluxEnergy φ ψ E} (fluxGroundEnergy φ) := by
  refine ⟨⟨fourierLp 2 (round φ), orthonormal_fourier.1 _, planeWave_hasFluxEnergy _ _⟩, ?_⟩
  rintro E ⟨ψ, hnorm, hE⟩
  have hparseval : HasSum (fun m ↦ ‖fourierCoeff ψ m‖ ^ 2) 1 := by
    simp_rw [← fourierBasis_repr]
    have h : HasSum (fun m ↦ ‖fourierBasis.repr ψ m‖ ^ 2) (‖fourierBasis.repr ψ‖ ^ 2) := by
      apply_mod_cast lp.hasSum_norm ?_ (fourierBasis.repr ψ)
      simp
    simpa [hnorm] using h
  simpa using hasSum_le (fun m ↦ mul_le_mul_of_nonneg_right (fluxGroundEnergy_le_mode φ m)
    (sq_nonneg ‖fourierCoeff ψ m‖)) (hparseval.mul_left (fluxGroundEnergy φ)) hE

theorem fluxModeEnergy_add_one (φ : ℝ) (m : ℤ) :
    fluxModeEnergy (φ + 1) (m + 1) = fluxModeEnergy φ m := by
  simp [fluxModeEnergy]

theorem fluxGroundEnergy_periodic : Function.Periodic fluxGroundEnergy 1 := by
  intro φ
  simpa only [fluxGroundEnergy, round_add_one] using fluxModeEnergy_add_one φ (round φ)

private theorem hasDerivAt_fluxModeEnergy (m : ℤ) (φ : ℝ) :
    HasDerivAt (fun t ↦ fluxModeEnergy t m) (8 * π ^ 2 * (φ - m)) φ := by
  unfold fluxModeEnergy
  convert (((hasDerivAt_id φ).sub_const (m : ℝ)).fun_pow 2).const_mul (4 * π ^ 2) using 1
  · rfl
  · dsimp
    ring

/-- Between crossings the persistent current conjugate to flux is minus this slope. -/
theorem hasDerivAt_fluxGroundEnergy (m : ℤ) {φ : ℝ}
    (hφ : φ ∈ Ioo ((m : ℝ) - 1 / 2) (m + 1 / 2)) :
    HasDerivAt fluxGroundEnergy (8 * π ^ 2 * (φ - m)) φ := by
  apply (hasDerivAt_fluxModeEnergy m φ).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hφ.1 hφ.2] with t ht
  exact congrArg (fluxModeEnergy t) (round_eq_iff.mpr ⟨ht.1.le, ht.2⟩)

/-- Precisely the two adjacent integer modes attain the minimum at a half-integer flux. -/
theorem fluxModeEnergy_eq_ground_half_iff (k m : ℤ) :
    fluxModeEnergy (k + 1 / 2) m = fluxGroundEnergy (k + 1 / 2) ↔ m = k ∨ m = k + 1 := by
  have hr : round ((k : ℝ) + 1 / 2) = k + 1 :=
    round_eq_iff.mpr (by push_cast; constructor <;> linarith)
  simp only [fluxGroundEnergy, hr, fluxModeEnergy, Int.cast_add, Int.cast_one]
  rw [mul_right_inj' (by positivity : 4 * π ^ 2 ≠ 0), sq_eq_sq_iff_eq_or_eq_neg]
  constructor
  · rintro (h | h)
    · right
      exact_mod_cast (show (m : ℝ) = k + 1 by linarith)
    · left
      exact_mod_cast (show (m : ℝ) = k by linarith)
  · rintro (rfl | rfl)
    · right; ring
    · left; push_cast; ring

/-- The left and right slopes of the ground energy at a flux crossing. -/
theorem fluxGroundEnergy_crossing_slopes (k : ℤ) :
    let c := (k : ℝ) + 1 / 2
    HasDerivWithinAt fluxGroundEnergy (4 * π ^ 2) (Iic c) c ∧
      HasDerivWithinAt fluxGroundEnergy (-(4 * π ^ 2)) (Ici c) c := by
  dsimp only
  constructor
  · have hd := hasDerivAt_fluxModeEnergy k ((k : ℝ) + 1 / 2)
    rw [show 8 * π ^ 2 * ((k + 1 / 2) - k) = 4 * π ^ 2 by ring] at hd
    apply hd.hasDerivWithinAt.congr_of_eventuallyEq_of_mem _ le_rfl
    filter_upwards [Ioc_mem_nhdsLE (show (k : ℝ) - 1 / 2 < k + 1 / 2 by linarith)] with t ht
    rcases lt_or_eq_of_le ht.2 with h | rfl
    · exact congrArg (fluxModeEnergy t) (round_eq_iff.mpr ⟨ht.1.le, h⟩)
    · exact ((fluxModeEnergy_eq_ground_half_iff k k).2 (Or.inl rfl)).symm
  · have hd := hasDerivAt_fluxModeEnergy (k + 1) ((k : ℝ) + 1 / 2)
    rw [show 8 * π ^ 2 * ((k + 1 / 2) - ((k + 1 : ℤ) : ℝ)) = -(4 * π ^ 2) by
      push_cast; ring] at hd
    apply hd.hasDerivWithinAt.congr_of_eventuallyEq_of_mem _ le_rfl
    filter_upwards [Ico_mem_nhdsGE (show (k : ℝ) + 1 / 2 < k + 1 + 1 / 2 by linarith)] with t ht
    apply congrArg (fluxModeEnergy t) (round_eq_iff.mpr ?_)
    push_cast
    exact ⟨by linarith [ht.1], ht.2⟩

/-- Pointwise density of a plane wave on the unit ring. -/
theorem planeWave_density (m : ℤ) (x : AddCircle (1 : ℝ)) :
    ‖fourier m x‖ ^ 2 = 1 := by simp [fourier_apply]

/-- The covariant momentum acts diagonally on the spatial plane waves. -/
theorem planeWave_fluxMomentum (φ : ℝ) (m : ℤ) (x : ℝ) :
    let ψ := fun y : ℝ ↦ fourier m (y : AddCircle (1 : ℝ))
    (-I * deriv ψ x - 2 * π * φ * ψ x) = (2 * π * ((m : ℂ) - φ)) * ψ x := by
  dsimp only
  rw [(hasDerivAt_fourier 1 m x).deriv]
  push_cast
  ring_nf
  simp [Complex.I_sq]

/-- Probability current density `2 Re(conj ψ (-i ∂ₓ - 2πφ)ψ)` of a plane wave. -/
theorem planeWave_current (φ : ℝ) (m : ℤ) (x : ℝ) :
    let ψ := fun y : ℝ ↦ fourier m (y : AddCircle (1 : ℝ))
    2 * (conj (ψ x) * (-I * deriv ψ x - 2 * π * φ * ψ x)).re = 4 * π * (m - φ) := by
  dsimp only
  rw [planeWave_fluxMomentum]
  let u := fourier m (x : AddCircle (1 : ℝ))
  have hu : conj u * u = 1 := by rw [Complex.conj_mul', show ‖u‖ = 1 from Circle.norm_coe _]; simp
  change 2 * (conj u * ((2 * π * ((m : ℂ) - φ)) * u)).re = _
  rw [mul_left_comm, hu, mul_one]
  simp [Complex.mul_re]
  ring

/-- In the interior of a flux cell the probability current equals the negative
ground-energy derivative with respect to the vector potential `2πφ`. -/
theorem planeWave_current_eq_neg_deriv (m : ℤ) {φ : ℝ} (x : ℝ)
    (hφ : φ ∈ Ioo ((m : ℝ) - 1 / 2) (m + 1 / 2)) :
    let ψ := fun y : ℝ ↦ fourier m (y : AddCircle (1 : ℝ))
    2 * (conj (ψ x) * (-I * deriv ψ x - 2 * π * φ * ψ x)).re =
      -deriv fluxGroundEnergy φ / (2 * π) := by
  dsimp only
  rw [planeWave_current, (hasDerivAt_fluxGroundEnergy m hφ).deriv]
  field_simp [Real.pi_ne_zero]
  ring

end QM.ManyBody.Torus.Ring
