/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import ForMathlib.Analysis.SpecialFunctions.SemicircleResolvent
import QM.Dispersion.SternSheet

/-!
# Stern response from the occupied Fermi disk

With Fermi radius and particle mass one, choose the transfer along the negative
horizontal axis. The energy difference divided by the transfer magnitude is
`q/2 - x`. The two occupations in the Lindhard numerator select unit disks
centered at zero and at `q`. Spin degeneracy cancels against the density of states.

## Main results

* `fermiDiskPolarizability_eq`: evaluation of the normalized, positive
  imaginary-frequency Lindhard response for every positive momentum and frequency.
* `fermiDisk_screening_eq`: screening this integral gives the reflection factor
  in the Stern-sheet dispersion theorem.
-/

open Real MeasureTheory Set

namespace QM.Dispersion

/-- Integrate a longitudinal kernel over a filled unit disk at horizontal position `c`. -/
noncomputable def occupiedDiskIntegral (c : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ x in c - 1..c + 1, ∫ _y in -√(1 - (x - c) ^ 2)..√(1 - (x - c) ^ 2), f x

/-- The negative real part of the imaginary-frequency Lindhard response divided
by the density of states. The two disks implement the difference of occupations. -/
noncomputable def fermiDiskPolarizability (q ξ : ℝ) : ℝ :=
  let f := fun x => (q / 2 - x) / ((q / 2 - x) ^ 2 + (ξ / q) ^ 2)
  (occupiedDiskIntegral 0 f - occupiedDiskIntegral q f) / (2 * π * q)

private lemma reflected_disk (q : ℝ) (f : ℝ → ℝ) (hf : ∀ x, f (q - x) = -f x) :
    occupiedDiskIntegral q f = -occupiedDiskIntegral 0 f := by
  let g := fun x => (2 * √(1 - (x - q) ^ 2)) * f x
  have hs : occupiedDiskIntegral q f = ∫ x in q - 1..q + 1, g x := by
    unfold occupiedDiskIntegral g
    simp [intervalIntegral.integral_const, smul_eq_mul, two_mul]
  rw [hs, show q + 1 = q - (-1) by ring, ← intervalIntegral.integral_comp_sub_left]
  unfold occupiedDiskIntegral
  simp only [zero_sub, zero_add, sub_zero, intervalIntegral.integral_const, smul_eq_mul]
  rw [← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only [g]
  rw [hf, show q - x - q = -x by ring, neg_sq]
  ring

private lemma focal_scale {q : ℝ} (hq : 0 < q) (ξ : ℝ) :
    let s : ℂ := ⟨q / 2, ξ / q⟩
    sternFocalMean q (ξ / √q) = √q * ((‖s + 1‖ + ‖s - 1‖) / 2) := by
  dsimp only
  have h (x : ℝ) : √(q * x ^ 2 + (ξ / √q) ^ 2) = √q * √(x ^ 2 + (ξ / q) ^ 2) := by
    rw [← sqrt_mul hq.le]
    congr 1
    rw [div_pow, sq_sqrt hq.le]
    field_simp
  unfold sternFocalMean
  rw [h, h]
  simp [Complex.norm_def, Complex.normSq_apply, sq, add_comm, sub_eq_add_neg]
  ring_nf

/-- Evaluation of the Fermi-disk integral in Stern's ellipse coordinates. -/
theorem fermiDiskPolarizability_eq {q ξ : ℝ} (hq : 0 < q) (hξ : 0 < ξ) :
    fermiDiskPolarizability q ξ = 1 - √(1 - q / sternFocalMean q (ξ / √q) ^ 2) := by
  let s : ℂ := ⟨q / 2, ξ / q⟩
  let f := fun x : ℝ => (q / 2 - x) / ((q / 2 - x) ^ 2 + (ξ / q) ^ 2)
  have hf (x : ℝ) : f (q - x) = -f x := by
    dsimp [f]
    rw [show q / 2 - (q - x) = -(q / 2 - x) by ring, neg_sq, neg_div]
  have hi := SemicircleResolvent.integral_re_focal (s := s) (ne_of_gt (div_pos hξ hq))
  have hk (x : ℝ) : ((√(1 - x ^ 2) : ℂ) / (s - x)).re = √(1 - x ^ 2) * f x := by
    rw [div_eq_mul_inv, Complex.re_ofReal_mul, Complex.inv_re]
    simp [f, s, Complex.normSq_apply, sq]
  simp_rw [hk] at hi
  have hd : occupiedDiskIntegral 0 f = 2 * ∫ x in (-1 : ℝ)..1, √(1 - x ^ 2) * f x := by
    unfold occupiedDiskIntegral
    rw [← intervalIntegral.integral_const_mul]
    simp only [zero_sub, zero_add, sub_zero, intervalIntegral.integral_const, smul_eq_mul]
    apply intervalIntegral.integral_congr
    intro x _
    ring
  change (occupiedDiskIntegral 0 f - occupiedDiskIntegral q f) / _ = _
  rw [reflected_disk q f hf, hd, hi, focal_scale hq ξ, mul_pow, sq_sqrt hq.le,
    show ∀ H : ℝ, q / (q * H ^ 2) = 1 / H ^ 2 by intro H; rw [div_mul_eq_div_div, div_self hq.ne']]
  change (2 * (π * (q / 2) * _) - -(2 * (π * (q / 2) * _))) / _ = _
  field_simp
  ring

/-- The screened Fermi-disk response in the normalization of the metallic-sheet energy. -/
theorem fermiDisk_screening_eq {q ξ : ℝ} (hq : 0 < q) (hξ : 0 < ξ) :
    2 * fermiDiskPolarizability q ξ / (q + 2 * fermiDiskPolarizability q ξ) =
      sternReflection q (ξ / √q) := by
  rw [fermiDiskPolarizability_eq hq hξ, sternReflection_eq_screened hq]

end QM.Dispersion
