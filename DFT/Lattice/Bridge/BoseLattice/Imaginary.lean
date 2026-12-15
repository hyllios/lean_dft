/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.BoseLattice.Pairing

/-!
# Adjustable uniform pairing for imaginary hopping

## Main results

* `imaginary_fit` realizes any constant nonnegative depletion, at arbitrary
  amplitudes, for Hermitian hopping with skew transpose.
-/

namespace DFT.Lattice.Bridge.BoseLattice.Paired

open QM.ManyBody.BoseMode Matrix
open scoped InnerProductSpace ComplexConjugate ComplexOrder
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open Matrix.Spectral

variable {T : Matrix ι ι ℂ}

omit [Fintype ι] [DecidableEq ι] in
private lemma skew_raw (hs : ∀ i j, T j i = -T i j) (t : ℝ) (i j : ι) :
    raw T (fun _ ↦ t) j i = -raw T (fun _ ↦ t) i j := by
  simp only [raw, of_apply, hs i j]
  ring

/-- The diagonal shift used to enforce positivity changes only the uniform
pair strength when the hopping is skew and the squeeze is constant. -/
theorem imaginary_fit (hT : T.IsHermitian) (hs : ∀ i j, T j i = -T i j)
    {d : ℝ} (hd : 0 ≤ d) (φ : ι → ℂ) :
    ∃ (u g : ℝ) (η : ι → ℂ),
      Fits (field T (fun _ ↦ u)) (diagonal (fun _ ↦ (g : ℂ))) η
        (fun i ↦ ‖φ i‖ ^ 2 + d) φ := by
  let t := BoseMode.Squeezed.strength d
  let s := fun _ : ι ↦ t
  obtain ⟨ht, hl, he⟩ := BoseMode.Squeezed.inverse_strength hd
  let A := raw T s
  obtain ⟨r, hr⟩ := positive_shift (raw_hermitian hT s)
  let K := A + algebraMap ℝ (Matrix ι ι ℂ) r
  have hk (i j : ι) : K i j = A i j + if i = j then (r : ℂ) else 0 := by
    by_cases h : i = j
    · subst j
      rw [ite_eq_left rfl]
      simp only [K, algebraMap_eq_diagonal, Matrix.add_apply, diagonal_apply_eq]
      rfl
    · simp [K, algebraMap_eq_diagonal, h]
  have hn : normal K s = field T (fun _ ↦ r * (1 + t ^ 2)) := by
    ext i j
    have hh : A i j + (t : ℂ) * t * A j i = T i j :=
      congrArg (fun M : Matrix ι ι ℂ ↦ M i j)
        (raw_normal T (t := s) (fun _ ↦ ht) (fun _ ↦ hl))
    by_cases h : i = j
    · subst j
      simp only [normal, of_apply, hk, s, ite_true, field, Matrix.add_apply, diagonal_apply_eq,
        Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_pow]
      linear_combination hh
    · simpa [normal, s, hk, field, h, Ne.symm h] using hh
  have hp : pairing K s = diagonal (fun _ ↦ ((-(2 * r * t) : ℝ) : ℂ)) := by
    ext i j
    have hh : A j i = -A i j := skew_raw hs t i j
    by_cases h : i = j
    · subst j
      simp only [pairing, of_apply, hk, s, ite_true, diagonal_apply_eq]
      push_cast
      linear_combination -(t : ℂ) * hh
    · simp [pairing, hk, h, Ne.symm h, hh, s]
  have hf := factorized (K := K) (t := s) hr (fun _ ↦ ht) (fun _ ↦ hl) φ
  rw [hn, hp] at hf
  refine ⟨r * (1 + t ^ 2), -(2 * r * t), source K s φ, ?_⟩
  simpa only [s, t, he] using hf

end
end DFT.Lattice.Bridge.BoseLattice.Paired
