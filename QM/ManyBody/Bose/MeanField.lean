/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Finite.Ensemble.Response

/-!
# The repulsive macroscopic Bose mode

The number cutoff is the square of the volume. The Hamiltonian is written
per volume, with the volume absorbed into the inverse temperature.

## Main results

* `number` identifies the compressed occupation.
* `source_first` proves symmetry restoration at fixed volume.
* `lower` bounds errors in density and coherent amplitude by the excess energy.
-/

namespace QM.ManyBody.Bose.Repulsive
open Matrix QM.Finite Filter Topology
open scoped Matrix.Norms.L2Operator ComplexOrder
noncomputable section

abbrev Idx (k : ℕ) := Fin (k ^ 4 + 1)
abbrev Op (k : ℕ) := Matrix (Idx k) (Idx k) ℂ

def occupation (k n : ℕ) : ℝ := n / (k : ℝ) ^ 2

def A (k : ℕ) : Op k := fun i j =>
  if i.val + 1 = j.val then (Real.sqrt (occupation k j.val) : ℂ) else 0

def D (k : ℕ) : Op k := diagonal (fun i => (occupation k i.val : ℂ))

lemma number (k : ℕ) : (A k)ᴴ * A k = D k := by
  ext i j
  rw [Matrix.mul_apply, D, diagonal_apply]
  by_cases e : i = j
  · subst j
    rw [ite_eq_left rfl]
    by_cases hz : i.val = 0
    · simp [conjTranspose_apply, A, hz, occupation]
    let m : Idx k := ⟨i.val - 1, by omega⟩
    rw [Finset.sum_eq_single m]
    · have h : m.val + 1 = i.val := by simp [m]; omega
      have hn : 0 ≤ occupation k i.val := by unfold occupation; positivity
      simp [conjTranspose_apply, A, h, ← Complex.ofReal_mul, Real.mul_self_sqrt hn]
    · intro l _ hl
      have h : l.val + 1 ≠ i.val := by
        intro he
        exact hl (Fin.ext (by simp [m]; omega))
      simp [A, h]
    · simp
  rw [ite_eq_right e]
  apply Finset.sum_eq_zero
  intro l _
  by_cases hi : l.val + 1 = i.val
  · have hj : l.val + 1 ≠ j.val := fun hj => e (Fin.ext (hi.symm.trans hj))
    simp [A, hj]
  simp [conjTranspose_apply, A, hi]

def energy (k : ℕ) (μ h : ℝ) : Op k :=
  D k * D k - (μ : ℂ) • D k - (h : ℂ) • (A k + (A k)ᴴ)

lemma self (k : ℕ) : (D k).IsHermitian := by
  rw [← number]
  exact (posSemidef_conjTranspose_mul_self _).isHermitian

lemma hermitian (k : ℕ) (μ h : ℝ) : (energy k μ h).IsHermitian := by
  rw [IsHermitian, energy, conjTranspose_sub, conjTranspose_sub, conjTranspose_mul,
    (self k).eq, conjTranspose_smul, conjTranspose_smul, conjTranspose_add,
    (self k).eq, conjTranspose_conjTranspose, add_comm _ (A k)]
  simp

def ρ (k : ℕ) (β μ h : ℝ) := gibbs (energy k μ h) (β * (k : ℝ) ^ 2)

def amplitude (k : ℕ) (β μ h : ℝ) := (ρ k β μ h * A k).trace.re

def density (k : ℕ) (β μ h : ℝ) := (ρ k β μ h * D k).trace.re

lemma zero_source (k : ℕ) (β μ : ℝ) : amplitude k β μ 0 = 0 := by
  unfold amplitude ρ gibbs
  rw [boltzmann_eq_exp (hermitian k μ 0), Matrix.smul_mul, trace_smul]
  simp only [energy, Complex.ofReal_zero, zero_smul, sub_zero, D, diagonal_mul_diagonal,
    ← diagonal_smul, diagonal_sub, exp_diagonal]
  simp [trace, diag_apply, diagonal_mul, A]

theorem source_first (k : ℕ) (β μ : ℝ) :
    Tendsto (amplitude k β μ) (𝓝[>] 0) (𝓝 0) := by
  have he : Continuous (energy k μ) := by unfold energy; fun_prop
  have hr : Continuous (ρ k β μ) := continuous_gibbs he (hermitian k μ) _
  have ha : Continuous (amplitude k β μ) := by unfold amplitude; fun_prop
  simpa only [zero_source] using ha.continuousWithinAt (x := (0 : ℝ)) (s := Set.Ioi 0) |>.tendsto

variable {k : ℕ}

lemma adjoint {R : Op k} (hr : R.IsHermitian) (B : Op k) :
    (R * Bᴴ).trace.re = (R * B).trace.re := by
  rw [trace_mul_comm, ← hr.eq, ← conjTranspose_mul, trace_conjTranspose, hr.eq]
  simp

private lemma variance {R : Op k} (hr : R.PosSemidef) (ht : R.trace = 1) (B : Op k) :
    (R * B).trace.re ^ 2 ≤ (R * (Bᴴ * B)).trace.re := by
  let z := (R * B).trace.re
  let C := B - (z : ℂ) • (1 : Op k)
  have he := (hr.mul_mul_conjTranspose_same C).trace_nonneg
  rw [trace_mul_comm, ← Matrix.mul_assoc, trace_mul_comm _ R] at he
  have hh := (Complex.nonneg_iff.mp he).1
  unfold C at hh
  simp only [conjTranspose_sub, conjTranspose_smul, conjTranspose_one, Complex.star_def,
    Complex.conj_ofReal, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.one_mul, trace_sub, trace_smul, ht, smul_eq_mul, mul_one,
    Complex.sub_re, Complex.re_ofReal_mul, Complex.ofReal_re, adjoint hr.isHermitian] at hh
  unfold z at hh
  linarith

def minimum (μ h x : ℝ) : ℝ := x ^ 4 - μ * x ^ 2 - 2 * h * x

def excess (k : ℕ) (β μ h x : ℝ) : ℝ :=
  (ρ k β μ h * energy k μ h).trace.re - minimum μ h x

/-- Use a comparison chemical potential ν while the Gibbs state is evaluated at μ. -/
theorem lower_at (k : ℕ) (β μ ν h x : ℝ) (hx : x * (2 * x ^ 2 - ν) = h)
    (hd : 0 ≤ 2 * x ^ 2 - ν) :
    (density k β μ h - x ^ 2) ^ 2 +
      (2 * x ^ 2 - ν) * (amplitude k β μ h - x) ^ 2 ≤
        excess k β μ h x + (μ - ν) * (density k β μ h - x ^ 2) := by
  have hr : (ρ k β μ h).PosSemidef := (gibbs_posDef (hermitian k μ h) _).posSemidef
  have ht : (ρ k β μ h).trace = 1 := trace_gibbs (hermitian k μ h) _
  have hn := variance hr ht (D k)
  rw [(self k).eq] at hn
  have ha := variance hr ht (A k)
  rw [number] at ha
  unfold excess minimum energy density amplitude
  simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_add, trace_sub, trace_add,
    trace_smul, smul_eq_mul, Complex.sub_re, Complex.re_ofReal_mul, Complex.add_re,
    adjoint hr.isHermitian]
  linear_combination hn + (2 * x ^ 2 - ν) * ha - 2 * ((ρ k β μ h * A k).trace.re - x) * hx

theorem lower (k : ℕ) (β μ h x : ℝ) (hx : x * (2 * x ^ 2 - μ) = h)
    (hd : 0 ≤ 2 * x ^ 2 - μ) :
    (density k β μ h - x ^ 2) ^ 2 +
      (2 * x ^ 2 - μ) * (amplitude k β μ h - x) ^ 2 ≤ excess k β μ h x := by
  simpa only [sub_self, zero_mul, add_zero] using lower_at k β μ μ h x hx hd

end
end QM.ManyBody.Bose.Repulsive
