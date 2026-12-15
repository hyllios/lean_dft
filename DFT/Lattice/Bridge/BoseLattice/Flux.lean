/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.BoseLattice.FluxEnsemble
import DFT.Lattice.Bridge.BoseLattice.FluxZero
import DFT.Lattice.Bridge.BoseLattice.Imaginary
import DFT.Lattice.Bridge.BoseLattice.Rephase

/-!
# Positive-depletion obstruction from magnetic hopping

## Main results

* `ensemble` realizes arbitrary amplitudes and uniform depletion greater than one third.
* `obstruction` excludes every simple fit at fixed pair field, and
  `adjustable` restores it by allowing one uniform strength to vary.
-/

namespace DFT.Lattice.Bridge.BoseLattice.Paired.Flux

open Matrix Matrix.Spectral Complex
open scoped InnerProductSpace ComplexConjugate ComplexOrder
noncomputable section

private lemma average_pair (a b : ℂ) (r : ℝ) :
    (‖a + (r : ℂ) * b‖ ^ 2 + 1 / 3) + (‖a + -(r : ℂ) * b‖ ^ 2 + 1 / 3) =
      2 * ‖a‖ ^ 2 + 2 * r ^ 2 * ‖b‖ ^ 2 + 2 / 3 := by
  rw [neg_mul, ← sub_eq_add_neg]
  have hh := parallelogram_law_with_norm ℂ a ((r : ℂ) * b)
  rw [norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs] at hh
  linarith

/-- A nontrivial equal-weight ground ensemble at the critical fields. -/
theorem ensemble (φ : Fin 4 → ℂ) {d : ℝ} (hd : 1 / 3 < d) :
    ∃ X : Fin 4 × Bool → State (Fin 4),
      (∀ s, Ground (field hop potential) (-1) (driveAt φ) (X s)) ∧
      Average X (fun i ↦ ‖φ i‖ ^ 2 + d) φ ∧
      ⟪(X (0, true)).x, (X (0, true)).y 0⟫_ℂ ≠ φ 0 := by
  let r := Real.sqrt ((d - 1 / 3) * 2 / 5)
  have he : r ^ 2 = (d - 1 / 3) * 2 / 5 := Real.sq_sqrt (by linarith)
  have hr : r ≠ 0 := (Real.sqrt_pos_of_pos (by linarith : 0 < (d - 1 / 3) * 2 / 5)).ne'
  obtain ⟨X, hg, hx⟩ := translated φ r
  refine ⟨X, hg, fun i ↦ ⟨?_, ?_⟩, ?_⟩
  · have hh (j : Fin 4) :
        ∑ b : Bool, ⟪(X (j, b)).x, (X (j, b)).y i⟫_ℂ = 2 * φ i := by
      rw [Fintype.sum_bool, (hx _ _).1, (hx _ _).1]
      simp
      ring
    rw [Fintype.sum_prod_type]
    simp_rw [hh]
    norm_num
    ring
  · have hh (j : Fin 4) :
        ∑ b : Bool, ‖(X (j, b)).y i‖ ^ 2 =
          2 * ‖φ i‖ ^ 2 + 2 * r ^ 2 * ‖direction j i‖ ^ 2 + 2 / 3 := by
      rw [Fintype.sum_bool, (hx _ _).2, (hx _ _).2]
      exact average_pair _ _ _
    rw [Fintype.sum_prod_type]
    simp_rw [hh]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum _ _ (2 * r ^ 2), size, he]
    norm_num
    ring
  · rw [(hx _ _).1]
    simp [first, hr]

/-- Every potential and source fail to fit these data with a unique minimizing state. -/
theorem obstruction (φ : Fin 4 → ℂ) {d : ℝ} (hd : 1 / 3 < d)
    (u : Fin 4 → ℝ) (η : Fin 4 → ℂ) :
    ¬ Fits (field hop u) (-1) η (fun i ↦ ‖φ i‖ ^ 2 + d) φ := by
  obtain ⟨X, hg, hx, hn⟩ := ensemble φ hd
  exact no_fit hg hx (0, true) 0 hn u η

theorem adjustable (φ : Fin 4 → ℂ) {d : ℝ} (hd : 0 ≤ d) :
    ∃ (u g : ℝ) (η : Fin 4 → ℂ),
      Fits (field hop (fun _ ↦ u)) (diagonal (fun _ ↦ (g : ℂ))) η
        (fun i ↦ ‖φ i‖ ^ 2 + d) φ :=
  imaginary_fit hop_hermitian hop_skew hd φ

/-- The nonzero imaginary loop product rules out every choice of site phases. -/
theorem no_real_gauge (g : Fin 4 → Circle) (T : Matrix (Fin 4) (Fin 4) ℝ) :
    hop ≠ Gauge.normalField g (complexify T) := by
  intro h
  have hh := triangle
  rw [h, Gauge.triangle_invariant] at hh
  norm_num [complexify, Complex.mul_im] at hh

end
end DFT.Lattice.Bridge.BoseLattice.Paired.Flux
