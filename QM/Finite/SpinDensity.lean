/-
Copyright (c) 2026 Mihály A. Csirik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mihály A. Csirik, lean_dft contributors
-/
import QM.Finite.Qubit
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Spin densities, axial rotations and the rank-one Fisher bound

The Pauli expansion agrees with the existing Bloch decomposition. An axial SU(2)
rotation preserves trace and positivity and rotates the transverse magnetization.
The normalized square-root variation has a sharp factor-two bound.

## Main results

* `spinDensity_bloch` identifies the trace-one matrix.
* `rankOne_variation_energy` and `rotating_envelope_sharp` give the energy and its sharpness.
-/

noncomputable section

namespace QM.Finite.SpinDensity

open scoped Matrix ComplexOrder

abbrev SpinMatrix := Matrix (Fin 2) (Fin 2) ℂ

/-- Pointwise spin density matrix in terms of charge and the three real
components of magnetization. Physical admissibility also requires positivity. -/
noncomputable def spinDensity (ρ mx my mz : ℝ) : SpinMatrix :=
  !![((ρ + mz : ℝ) : ℂ) / 2, ((mx : ℂ) - Complex.I * (my : ℂ)) / 2;
     ((mx : ℂ) + Complex.I * (my : ℂ)) / 2, ((ρ - mz : ℝ) : ℂ) / 2]

/-- The complex transverse magnetization, with real part `m₁` and imaginary part `m₂`. -/
def transverseMagnetization (M : SpinMatrix) : ℂ := 2 * M 1 0

/-- The complex scalar `exp(iφ)`. -/
noncomputable def phaseFactor (φ : ℝ) : ℂ := Complex.exp ((φ : ℂ) * Complex.I)

@[simp] theorem phaseFactor_zero : phaseFactor 0 = 1 := by simp [phaseFactor]

theorem phaseFactor_add (φ ψ : ℝ) :
    phaseFactor (φ + ψ) = phaseFactor φ * phaseFactor ψ := by
  simp [phaseFactor, add_mul, Complex.exp_add]

@[simp] theorem star_phaseFactor (φ : ℝ) : star (phaseFactor φ) = phaseFactor (-φ) := by
  change (starRingEnd ℂ) (Complex.exp _) = Complex.exp _
  rw [← Complex.exp_conj]
  simp

private noncomputable def spinAngle (φ : ℝ) (i : Fin 2) : ℝ :=
  if i = 0 then - (φ / 2) else φ / 2

/-- The diagonal spin rotation with phases `−φ/2` and `φ/2`. -/
noncomputable def spinRotation (φ : ℝ) : SpinMatrix :=
  Matrix.diagonal (fun i => phaseFactor (spinAngle φ i))

/-- Rotate a spin density matrix by unitary conjugation about the third axis. -/
noncomputable def rotate (φ : ℝ) (M : SpinMatrix) : SpinMatrix :=
  spinRotation φ * M * (spinRotation φ)ᴴ

private theorem rotate_entry (φ : ℝ) (M : SpinMatrix) (i j : Fin 2) :
    rotate φ M i j = phaseFactor (spinAngle φ i - spinAngle φ j) * M i j := by
  simp only [rotate, spinRotation, Matrix.diagonal_conjTranspose, Matrix.mul_diagonal,
    Matrix.diagonal_mul, Pi.star_apply, star_phaseFactor, sub_eq_add_neg, phaseFactor_add]
  ring

@[simp] theorem rotate_zero (M : SpinMatrix) : rotate 0 M = M := by
  ext i j
  simp [rotate_entry, spinAngle]

/-- The two opposite half phases give a rotation in SU(2). -/
theorem spinRotation_mem_specialUnitaryGroup (φ : ℝ) :
    spinRotation φ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  constructor
  · have h : rotate φ 1 = 1 := by
      ext i j
      by_cases hij : i = j <;> simp [rotate_entry, Matrix.one_apply, hij]
    simpa [rotate, Matrix.star_eq_conjTranspose] using h
  · simp [spinRotation, Matrix.det_diagonal, Fin.prod_univ_two, spinAngle, ← phaseFactor_add]

@[simp] theorem rotate_diag (φ : ℝ) (M : SpinMatrix) (i : Fin 2) :
    rotate φ M i i = M i i := by simp [rotate_entry]

@[simp] theorem trace_rotate (φ : ℝ) (M : SpinMatrix) :
    (rotate φ M).trace = M.trace := by simp [Matrix.trace_fin_two]

theorem rotate_posSemidef (φ : ℝ) {M : SpinMatrix} (h : M.PosSemidef) :
    (rotate φ M).PosSemidef :=
  h.mul_mul_conjTranspose_same (spinRotation φ)

/-- A rotation through `φ` multiplies the transverse magnetization by `exp(iφ)`. -/
theorem transverseMagnetization_rotate (φ : ℝ) (M : SpinMatrix) :
    transverseMagnetization (rotate φ M) = phaseFactor φ * transverseMagnetization M := by
  have h : spinAngle φ 1 - spinAngle φ 0 = φ := by simp [spinAngle]
  rw [transverseMagnetization, rotate_entry, h, transverseMagnetization]
  ring

@[simp] theorem trace_spinDensity (ρ mx my mz : ℝ) :
    (spinDensity ρ mx my mz).trace = (ρ : ℂ) := by
  simp [Matrix.trace_fin_two, spinDensity]
  ring

theorem spinDensity_isHermitian (ρ mx my mz : ℝ) :
    (spinDensity ρ mx my mz).IsHermitian := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j
  all_goals simp [Matrix.conjTranspose_apply, spinDensity]
  all_goals ring

@[simp] theorem transverseMagnetization_spinDensity (ρ mx my mz : ℝ) :
    transverseMagnetization (spinDensity ρ mx my mz) = (mx : ℂ) + Complex.I * (my : ℂ) := by
  simp [transverseMagnetization, spinDensity]
  ring

/-- Pauli expansion in the normalization of the qubit Bloch vector. -/
theorem spinDensity_pauli (ρ x y z : ℝ) :
    spinDensity ρ x y z = (1 / 2 : ℂ) • ((ρ : ℂ) • (1 : SpinMatrix) +
      (x : ℂ) • pauliX.mat + (y : ℂ) • pauliY.mat + (z : ℂ) • pauliZ.mat) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spinDensity, pauliX_eq, pauliY_eq, pauliZ_eq] <;> ring

/-- A trace-one qubit is the spin density of its own Bloch vector. -/
theorem spinDensity_bloch (ρ : MState (Fin 2)) :
    spinDensity 1 (bloch ρ 0) (bloch ρ 1) (bloch ρ 2) = ρ.m := by
  simpa [spinDensity_pauli] using (bloch_decomp ρ).symm

open Matrix
open scoped ComplexConjugate

local notation "OrbitalValue" => Fin 2 → ℂ

def spinSq (v : OrbitalValue) : ℝ := ∑ j, ‖v j‖ ^ 2
def spinOverlap (v w : OrbitalValue) : ℂ := dotProduct (fun j => conj (v j)) w
def entrySq (M : SpinMatrix) : ℝ := ∑ j, ∑ k, ‖M j k‖ ^ 2

def rootVariation (z w : OrbitalValue) : SpinMatrix := fun j k =>
  w j * conj (z k) + z j * conj (w k) - ((spinOverlap z w).re : ℂ) * z j * conj (z k)

-- Expanding both spinor entries gives a real polynomial of degree six.
set_option maxHeartbeats 2000000 in
private theorem variation_polynomial (z w : OrbitalValue) :
    entrySq (rootVariation z w) =
      2 * spinSq z * spinSq w + 2 * (spinOverlap z w).re ^ 2 - 2 * (spinOverlap z w).im ^ 2 -
      4 * spinSq z * (spinOverlap z w).re ^ 2 + (spinSq z) ^ 2 * (spinOverlap z w).re ^ 2 := by
  simp only [entrySq, rootVariation, spinOverlap, dotProduct, spinSq, Fin.sum_univ_two, Complex.sq_norm,
    Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- Exact square-root energy for a single spinor derivative, including the
radial and phase components that are absent from the optimal factor. -/
theorem rankOne_variation_energy {z : OrbitalValue} (hz : spinSq z = 1) (w : OrbitalValue) :
    entrySq (rootVariation z w) =
      2 * spinSq w - (spinOverlap z w).re ^ 2 - 2 * (spinOverlap z w).im ^ 2 := by
  rw [variation_polynomial, hz]
  ring

theorem rankOne_variation_le {z : OrbitalValue} (hz : spinSq z = 1) (w : OrbitalValue) :
    entrySq (rootVariation z w) ≤ 2 * spinSq w := by
  rw [rankOne_variation_energy hz]
  linarith [sq_nonneg (spinOverlap z w).re, sq_nonneg (spinOverlap z w).im]

open MeasureTheory

def planarSpin (t : ℝ) : OrbitalValue := ![(Real.cos t : ℂ), (Real.sin t : ℂ)]

def planarVelocity (t a b : ℝ) : OrbitalValue :=
  ![((a * Real.cos t - b * Real.sin t : ℝ) : ℂ), ((a * Real.sin t + b * Real.cos t : ℝ) : ℂ)]

theorem planar_unit (t : ℝ) : spinSq (planarSpin t) = 1 := by
  rw [spinSq, Fin.sum_univ_two]
  change ‖(Real.cos t : ℂ)‖^2 + ‖(Real.sin t : ℂ)‖^2 = 1
  simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs, add_comm] using
    (Real.sin_sq_add_cos_sq t)

theorem planar_energies (t a b : ℝ) :
    spinSq (planarVelocity t a b) = a ^ 2 + b ^ 2 ∧
    entrySq (rootVariation (planarSpin t) (planarVelocity t a b)) = a ^ 2 + 2 * b ^ 2 := by
  have hv : spinSq (planarVelocity t a b) = a ^ 2 + b ^ 2 := by
    rw [spinSq, Fin.sum_univ_two]
    change ‖((a * Real.cos t - b * Real.sin t : ℝ) : ℂ)‖^2 + ‖((a * Real.sin t + b * Real.cos t : ℝ) : ℂ)‖^2 = _
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    nlinarith only [congrArg (fun s : ℝ => (a ^ 2 + b ^ 2) * s) (Real.sin_sq_add_cos_sq t)]
  have hover : spinOverlap (planarSpin t) (planarVelocity t a b) = (a : ℂ) := by
    rw [spinOverlap, dotProduct, Fin.sum_univ_two]
    change conj (Real.cos t : ℂ) * ((a * Real.cos t - b * Real.sin t : ℝ) : ℂ) +
      conj (Real.sin t : ℂ) * ((a * Real.sin t + b * Real.cos t : ℝ) : ℂ) = (a : ℂ)
    simp only [Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_inj]
    nlinarith only [congrArg (fun s : ℝ => a * s) (Real.sin_sq_add_cos_sq t)]
  refine ⟨hv, ?_⟩
  rw [rankOne_variation_energy (planar_unit t), hv, hover, Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem planar_derivative {f θ : ℝ → ℝ} {s a b : ℝ}
    (hf : HasDerivAt f a s) (hθ : HasDerivAt θ b s) (j : Fin 2) :
    HasDerivAt (fun u => ((f u : ℂ) * planarSpin (θ u) j))
      (planarVelocity (θ s) a (f s * b) j) s := by
  fin_cases j
  · simpa [planarSpin, planarVelocity, Complex.ofReal_mul, Complex.ofReal_sub, sub_eq_add_neg,
      mul_comm, mul_assoc, mul_left_comm] using (hf.mul hθ.cos).ofReal_comp
  · simpa [planarSpin, planarVelocity, Complex.ofReal_mul, Complex.ofReal_add,
      mul_comm, mul_assoc, mul_left_comm] using (hf.mul hθ.sin).ofReal_comp

/-- For any normalized spatial amplitude the test spinor
`f(x) (cos(k x₀), sin(k x₀))` has orbital kinetic cost `A+k²` and square-root
cost `A+2k²`, where `A` is the kinetic energy of the amplitude. Thus every
coefficient strictly greater than one half fails for some frequency. -/
theorem rotating_envelope_sharp {d : ℕ} [NeZero d] (f : EuclideanSpace ℝ (Fin d) → ℝ) (df : EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
    (hf : Integrable (fun x => f x ^ 2)) (hunit : (∫ x, f x ^ 2) = 1)
    (hd : ∀ i, Integrable (fun x => df x i ^ 2)) {C : ℝ} (hC : 1 / 2 < C) :
    ∃ k : ℝ,
      let θ := fun x : EuclideanSpace ℝ (Fin d) => k * x 0
      let w := fun x i => planarVelocity (θ x) (df x i) (if i = 0 then k * f x else 0)
      (∫ x, ∑ i, spinSq (w x i)) <
        C * ∫ x, ∑ i, entrySq (rootVariation (planarSpin (θ x)) (w x i)) := by
  let A := ∫ x, ∑ i, df x i ^ 2
  let k := Real.sqrt ((|(1 - C) * A|+1) / (2 * C - 1))
  have hk : k ^ 2 = (|(1 - C) * A|+1) / (2 * C - 1) := Real.sq_sqrt
    (div_nonneg (by positivity) (by linarith))
  have hgap : (2 * C - 1) * k ^ 2 = |(1 - C) * A|+1 := by rw [hk]; field_simp [show 2 * C - 1 ≠ 0 by linarith]
  refine ⟨k, ?_⟩
  dsimp only
  simp_rw [(planar_energies _ _ _).1, (planar_energies _ _ _).2, Finset.sum_add_distrib]
  have hsq (x : EuclideanSpace ℝ (Fin d)) : (∑ i : Fin d, (if i = 0 then k * f x else 0) ^ 2) = k ^ 2 * f x ^ 2 := by
    simp [mul_pow]
  simp_rw [← Finset.mul_sum, hsq]
  have hi := integrable_finsetSum Finset.univ (fun i _ => hd i)
  have hkf := hf.const_mul (k ^ 2)
  rw [integral_add hi hkf, integral_add hi (hkf.const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul, hunit]
  change A + _ < C * (A + _)
  nlinarith only [hgap, le_abs_self ((1 - C) * A)]

end QM.Finite.SpinDensity
