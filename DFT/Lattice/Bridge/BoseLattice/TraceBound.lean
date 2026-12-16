/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Lattice.Bridge.BoseLattice.Dirichlet

/-!
# A mesh-independent bound on the scalar potential paired with the depletion

## Main results

* `grid_pairing_bound` controls the potential term in the thermal energy
  using the square root of the occupation matrix.
-/

namespace DFT.Lattice.Bridge.BoseLattice

open Matrix Matrix.Spectral Real QM.ManyBody.BoseMode
open scoped ComplexOrder
noncomputable section

variable {M : ℕ} {β : ℝ} {v : Fin M → ℝ}

private lemma bose_energy (hb : 0 < β) {x : ℝ} (hx : 0 < x) :
    x * depletion β x ≤ 2 / β * √(depletion β x) := by
  have hp := depletion_den_pos hb hx
  have h : (β * x / 2) ^ 2 ≤ exp (β * x) - 1 := by
    have H := pow_le_pow_left₀ (by positivity) (add_one_le_exp (β * x / 2)) 2
    rw [sq (exp _), ← exp_add, add_halves] at H
    nlinarith [mul_pos hb hx]
  have hd : 0 < depletion β x := inv_pos.mpr hp
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt hd.le, depletion]
  generalize exp (β * x) - 1 = D at hp h ⊢
  field_simp
  nlinarith

variable {H : Matrix (Fin M) (Fin M) ℂ}

private lemma trace_energy (hb : 0 < β) (ha : H.PosDef) :
    (H * cfc (depletion β) H).trace.re ≤
      2 / β * (cfc (fun x ↦ √(depletion β x)) H).trace.re := by
  have hh := ha.isHermitian
  have hc : ContinuousOn (depletion β) (spectrum ℝ H) := by
    rw [hh.spectrum_real_eq_range_eigenvalues]
    exact (Set.finite_range _).continuousOn _
  have eq := cfc_mul id (depletion β) H continuousOn_id hc
  rw [cfc_id ℝ H hh.isSelfAdjoint] at eq
  rw [← eq, hh.trace_cfc _ (basis_eigen hh), hh.trace_cfc _ (basis_eigen hh),
    Complex.re_sum, Complex.re_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ bose_energy hb (ha.eigenvalues_pos i)

private lemma column_sum (H W : Matrix (Fin M) (Fin M) ℂ) :
    (H * (W * Wᴴ)).trace.re =
      ∑ j, (star (fun i ↦ W i j) ⬝ᵥ (H *ᵥ fun i ↦ W i j)).re := by
  rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.trace, Complex.re_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    simp only [Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply, dotProduct, mulVec,
      Pi.star_apply]

private lemma site_square (W : Matrix (Fin M) (Fin M) ℂ) (i : Fin M) :
    site (W * Wᴴ) i = ∑ j, ‖W i j‖ ^ 2 := by
  simp only [site, Matrix.mul_apply, Complex.re_sum, conjTranspose_apply, Complex.star_def,
    Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

variable [NeZero M]

private lemma column_estimate (W : Matrix (Fin M) (Fin M) ℂ) {a : ℝ} (ha : 0 ≤ a) (v : Fin M → ℝ) :
    a * W.trace.re ≤ (field (kinetic M) v * (W * Wᴴ)).trace.re -
      (∑ i, v i * site (W * Wᴴ) i) + (∑ i, site (W * Wᴴ) i) + a ^ 2 / 2 := by
  have hm : 0 < (M : ℝ) := by exact_mod_cast NeZero.pos M
  rw [column_sum, Matrix.trace, Complex.re_sum, Finset.mul_sum]
  have h := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦
    point_bound (fun i ↦ W i j) j ha
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ, Fintype.card_fin] at h
  simp only [Matrix.diag_apply, grid_form, Finset.sum_add_distrib, site_square, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun i j ↦ v i * ‖W i j‖ ^ 2),
    Finset.sum_comm (f := fun i j ↦ ‖W i j‖ ^ 2)]
  rw [show (M : ℝ) * (a ^ 2 / (2 * M)) = a ^ 2 / 2 by field_simp] at h
  linarith

lemma thermal_trace_bound {t : ℝ} (ht : 0 ≤ t) (hb : 0 < β) (ha : (field (kinetic M) v).PosDef)
    {d : Fin M → ℝ} (hd : site (cfc (depletion β) (field (kinetic M) v)) = d) :
    (t - 1) * (field (kinetic M) v * cfc (depletion β) (field (kinetic M) v)).trace.re +
      (∑ i, v i * d i) ≤ (∑ i, d i) + (t * (2 / β)) ^ 2 / 2 := by
  let A := field (kinetic M) v
  let f (x : ℝ) := √(depletion β x)
  let W := cfc f A
  have hh := ha.isHermitian
  have hc : ContinuousOn f (spectrum ℝ A) := by
    rw [hh.spectrum_real_eq_range_eigenvalues]
    exact (Set.finite_range _).continuousOn _
  have hw : W * Wᴴ = cfc (depletion β) A := by
    rw [show Wᴴ = W from (cfc_predicate f A).isHermitian, ← cfc_mul f f A hc hc]
    apply cfc_congr
    rw [hh.spectrum_real_eq_range_eigenvalues]
    rintro _ ⟨j, rfl⟩
    exact Real.mul_self_sqrt (inv_pos.mpr (depletion_den_pos hb (ha.eigenvalues_pos j))).le
  have le := mul_le_mul_of_nonneg_left (trace_energy hb ha) ht
  rw [← mul_assoc] at le
  have h := le.trans (column_estimate W (by positivity) v)
  rw [hw, hd] at h
  linarith

theorem grid_pairing_bound (hb : 0 < β) (ha : (field (kinetic M) v).PosDef)
    {d : Fin M → ℝ} (hd : site (cfc (depletion β) (field (kinetic M) v)) = d) :
    ∑ i, v i * d i ≤ (∑ i, d i) + 2 / β ^ 2 := by
  simpa only [sub_self, zero_mul, zero_add, one_mul, div_pow, show (2 : ℝ) ^ 2 / β ^ 2 / 2 =
    2 / β ^ 2 by ring] using thermal_trace_bound zero_le_one hb ha hd

end

end DFT.Lattice.Bridge.BoseLattice
