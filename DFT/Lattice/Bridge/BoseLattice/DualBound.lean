/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Lattice.Bridge.BoseLattice.TraceBound

/-!
# Uniform dual bounds for nonuniform thermal Bose inverses

## Main results

* `grid_dual_bound` bounds the potential against tests of bounded amplitude
  and discrete Dirichlet energy, independently of the mesh.
* `regular_grid_inverse` gives unique solvability and a uniform spectral gap.
-/

namespace DFT.Lattice.Bridge.BoseLattice

open Matrix Matrix.Spectral Real QM.ManyBody.BoseMode
open scoped ComplexOrder
noncomputable section

variable {M : ℕ} [NeZero M] {β : ℝ} {v : Fin M → ℝ}

/-- Dirichlet integral of the periodic piecewise affine interpolant. -/
def variation (f : Fin M → ℝ) : ℝ := M * ∑ i, (f (i + 1) - f i) ^ 2

/-- Pairing with the atomic potential having weight vᵢ/M at grid point i. -/
def pairing (v f : Fin M → ℝ) : ℝ := (∑ i, v i * f i) / M

/-- Total site number for prescribed site amplitudes and scaled depletion D. -/
def sampled (D : Fin M → ℝ) (φ : Fin M → ℂ) (i : Fin M) := ‖φ i‖ ^ 2 + D i / M

variable {D f : Fin M → ℝ} {r K R : ℝ} {φ : Fin M → ℂ}
  {p : (Fin M → ℝ) × (Fin M → ℂ)}

private lemma sqrt_diff {x y : ℝ} (hr : 0 < r) (hx : r ≤ x) (hy : r ≤ y) :
    r * (√x - √y) ^ 2 ≤ (x - y) ^ 2 := by
  have hx' := Real.sq_sqrt (hr.le.trans hx)
  have hy' := Real.sq_sqrt (hr.le.trans hy)
  have low : r ≤ (√x + √y) ^ 2 :=
    hx.trans (hx'.symm.le.trans (pow_le_pow_left₀ (sqrt_nonneg _)
      (le_add_of_nonneg_right (sqrt_nonneg _)) 2))
  refine (mul_le_mul_of_nonneg_right low (sq_nonneg _)).trans_eq ?_
  rw [← mul_pow, ← sq_sub_sq, hx', hy']

lemma variation_sqrt (hr : 0 < r) (hd : ∀ i, r ≤ D i) :
    variation (fun i ↦ √(D i)) ≤ variation D / r := by
  rw [le_div_iff₀ hr, mul_comm, variation, variation, mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ sqrt_diff hr (hd _) (hd _)

lemma variation_add (D f : Fin M → ℝ) (r : ℝ) :
    variation (fun i ↦ D i + r * f i) ≤ 2 * variation D + 2 * r ^ 2 * variation f := by
  simp only [variation, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) M)
    (sq_nonneg ((D (i + 1) - D i) - r * (f (i + 1) - f i)))]

lemma sqrt_trial (ha : (field (kinetic M) v).PosDef) (hd : ∀ i, 0 ≤ D i) :
    -variation (fun i ↦ √(D i)) ≤ pairing v D := by
  let z (i : Fin M) : ℂ := √(D i)
  have h := (Complex.nonneg_iff.mp (ha.posSemidef.dotProduct_mulVec_nonneg z)).1
  rw [grid_form, gridK] at h
  have hm : 0 < (M : ℝ) := by exact_mod_cast NeZero.pos M
  simp only [z, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (hd _)] at h
  rw [pairing, le_div_iff₀ hm, variation]
  linarith

lemma mass_le (hR : ∀ i, D i ≤ R) : ∑ i, D i / M ≤ R := by
  have hm : 0 < (M : ℝ) := by exact_mod_cast NeZero.pos M
  refine (Finset.sum_le_sum fun i _ ↦ div_le_div_of_nonneg_right (hR i) hm.le).trans_eq ?_
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
  field_simp

lemma regular_fit (hb : 0 < β) (fit : Thermal (kinetic M) β (sampled D φ) φ p) :
    (field (kinetic M) p.1).PosDef ∧
      site (cfc (depletion β) (field (kinetic M) p.1)) = fun i ↦ D i / M := by
  simpa only [sampled, add_sub_cancel_left] using ((thermal_iff hb).mp fit).1

private lemma upper (hb : 0 < β) (fit : Thermal (kinetic M) β (sampled D φ) φ p)
    (hR : ∀ i, D i ≤ R) : pairing p.1 D ≤ R + 2 / β ^ 2 := by
  obtain ⟨ha, he⟩ := regular_fit hb fit
  have h := (grid_pairing_bound hb ha he).trans (add_le_add_left (mass_le hR) _)
  simpa only [pairing, Finset.sum_div, mul_div_assoc] using h

/-- Uniform in the grid size and the prescribed coherent amplitude. -/
theorem grid_dual_bound (hb : 0 < β) (fit : Thermal (kinetic M) β (sampled D φ) φ p)
    (hr : 0 < r) (hd : ∀ i, 2 * r ≤ D i) (hR : ∀ i, D i ≤ R) (hK : variation D ≤ K)
    (hf : ∀ i, |f i| ≤ 1) (hg : variation f ≤ 1) :
    |pairing p.1 f| ≤ (R + 2 / β ^ 2 + (2 * K + 2 * r ^ 2) / r) / r := by
  have ha := (regular_fit hb fit).1
  have up := upper hb fit hR
  have bound (t : ℝ) (ht : |t| = r) :
      -(2 * K + 2 * r ^ 2) / r ≤ pairing p.1 D + t * pairing p.1 f := by
    let x (i : Fin M) := D i + t * f i
    have low (i) : r ≤ x i := by
      have hh := abs_le.mp (show |t * f i| ≤ r by
        rw [abs_mul, ht]; exact mul_le_of_le_one_right hr.le (hf i))
      exact show r ≤ D i + t * f i by linarith [hd i]
    have hx : variation x ≤ 2 * K + 2 * r ^ 2 := by
      apply (variation_add D f t).trans
      rw [show t ^ 2 = r ^ 2 by rw [← ht, sq_abs]]
      exact add_le_add (by linarith) (mul_le_of_le_one_right (by positivity) hg)
    have h := sqrt_trial ha (fun i ↦ hr.le.trans (low i))
    have he : pairing p.1 x = pairing p.1 D + t * pairing p.1 f := by
      simp only [pairing, x, mul_add, Finset.sum_add_distrib, add_div, ← mul_div_assoc,
        Finset.mul_sum, mul_left_comm t]
    rw [← he, neg_div]
    exact (neg_le_neg ((variation_sqrt hr low).trans (div_le_div_of_nonneg_right hx hr.le))).trans h
  have h₁ := bound r (abs_of_pos hr)
  have h₂ := bound (-r) (by rw [abs_neg, abs_of_pos hr])
  rw [neg_div] at h₁ h₂
  rw [abs_le]
  constructor
  · rw [← neg_div, div_le_iff₀ hr]
    linarith
  · rw [le_div_iff₀ hr]
    linarith

theorem regular_grid_inverse (hb : 0 < β) (hd : ∀ i, 0 < D i) (hR : ∀ i, D i ≤ R)
    (φ : Fin M → ℂ) :
    (∃! p, Thermal (kinetic M) β (sampled D φ) φ p) ∧
    ∀ p, Thermal (kinetic M) β (sampled D φ) φ p →
      ∃ ha : (field (kinetic M) p.1).PosDef, BoseMode.gap β R ≤ lowest ha.isHermitian := by
  have hm : 0 < (M : ℝ) := by exact_mod_cast NeZero.pos M
  have pos (i) := div_pos (hd i) hm
  constructor
  · obtain ⟨h, u⟩ := thermal_inverse kinetic_hermitian hb (sampled D φ) φ
    obtain ⟨p, hp⟩ := h.mpr (fun i ↦ by simpa only [sampled, add_sub_cancel_left] using pos i)
    exact ⟨p, hp, fun q hq ↦ u q p hq hp⟩
  intro p h
  obtain ⟨ha, he⟩ := regular_fit hb h
  refine ⟨ha, le_trans ?_ (gap_bounds hb ha he 0).1⟩
  have hs := Finset.sum_pos (fun i _ ↦ pos i) Finset.univ_nonempty
  have hr := hs.trans_le (mass_le hR)
  apply div_le_div_of_nonneg_right _ hb.le
  exact log_le_log (by positivity) (add_le_add_right ((inv_le_inv₀ hr hs).mpr (mass_le hR)) _)

end

end DFT.Lattice.Bridge.BoseLattice
