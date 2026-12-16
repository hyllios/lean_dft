/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Lattice.Bridge.BoseLattice.MeshEnergy

/-!
# A local balance bound for the thermal inverse on a periodic grid

## Main results

* `grid_balance_bound` bounds the total variation of the signed measure
  obtained by adding half the negative discrete Laplacian of the depletion
  to the potential times the depletion.
-/

namespace DFT.Lattice.Bridge.BoseLattice

open Matrix Matrix.Spectral Real QM.ManyBody.BoseMode
open scoped ComplexOrder
noncomputable section

variable {M : ℕ} [NeZero M] {β : ℝ} {v : Fin M → ℝ}

variable {D : Fin M → ℝ} {r K R : ℝ} {φ : Fin M → ℂ}
  {p : (Fin M → ℝ) × (Fin M → ℂ)}

/-- Signed mass at one site, including the cell length. -/
def balance (v D : Fin M → ℝ) (i : Fin M) :=
  v i * D i / M + (M : ℝ) / 2 * (2 * D i - D (i + 1) - D (i - 1))

lemma sum_balance (v D : Fin M → ℝ) : ∑ i, balance v D i = pairing v D := by
  have shift : ∑ i, D (i - 1) = ∑ i, D i := by
    simpa [sub_eq_add_neg] using Equiv.sum_comp (Equiv.addRight (-1 : Fin M)) D
  simp only [balance, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    ← Finset.sum_div, pairing, shift, show ∑ i, D (i + 1) = ∑ i, D i from
      Equiv.sum_comp (Equiv.addRight 1) D]
  ring

private lemma mode_estimate (z : Fin M → ℂ) {E : ℝ}
    (he : field (kinetic M) v *ᵥ z = (E : ℂ) • z) (i : Fin M) :
    v i * ‖z i‖ ^ 2 + (M : ℝ) ^ 2 / 2 *
      (2 * ‖z i‖ ^ 2 - ‖z (i + 1)‖ ^ 2 - ‖z (i - 1)‖ ^ 2) ≤ E * ‖z i‖ ^ 2 := by
  have h := congrArg (fun a : ℂ ↦ (star (z i) * a).re) (congrFun he i)
  rw [grid_action, Pi.smul_apply, smul_eq_mul] at h
  have eq : E * ‖z i‖ ^ 2 = v i * ‖z i‖ ^ 2 + (M : ℝ) ^ 2 / 2 *
      (2 * ‖z i‖ ^ 2 - ‖z (i + 1)‖ ^ 2 - ‖z (i - 1)‖ ^ 2) +
      (M : ℝ) ^ 2 / 2 * (‖z i - z (i + 1)‖ ^ 2 + ‖z i - z (i - 1)‖ ^ 2) := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [pow_two] at h ⊢
    linear_combination -h
  rw [eq]
  exact le_add_of_nonneg_right (by positivity)

private lemma balance_le (hb : 0 < β) (ha : (field (kinetic M) v).PosDef)
    (he : site (cfc (depletion β) (field (kinetic M) v)) = fun i ↦ D i / M) (i : Fin M) :
    balance v D i ≤ site (cfc (fun x ↦ x * depletion β x) (field (kinetic M) v)) i := by
  have hm : 0 < (M : ℝ) := by exact_mod_cast NeZero.pos M
  have h (j : Fin M) := congrFun he j
  rw [show balance v D i = v i * (D i / M) + (M : ℝ) ^ 2 / 2 *
      (2 * (D i / M) - D (i + 1) / M - D (i - 1) / M) by unfold balance; field_simp,
    ← h i, ← h (i + 1), ← h (i - 1)]
  simp only [site_expansion ha.isHermitian, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hn : 0 < depletion β (ha.isHermitian.eigenvalues k) :=
    inv_pos.mpr (depletion_den_pos hb (ha.eigenvalues_pos k))
  have b := mode_estimate _ (basis_eigen ha.isHermitian k) i
  linarith only [mul_le_mul_of_nonneg_left b hn.le]

theorem grid_balance_bound (hb : 0 < β) (fit : Thermal (kinetic M) β (sampled D φ) φ p)
    (hr : 0 < r) (hd : ∀ i, r ≤ D i) (hR : ∀ i, D i ≤ R) (hK : variation D ≤ K) :
    ∑ i, |balance p.1 D i| ≤ 2 * (R + 8 / β ^ 2 + K / r) + K / r := by
  obtain ⟨ha, he⟩ := regular_fit hb fit
  let A := cfc (fun x ↦ x * depletion β x) (field (kinetic M) p.1)
  have nn (i) : 0 ≤ site A i := by
    rw [site_expansion ha.isHermitian]
    refine Finset.sum_nonneg fun k _ ↦ mul_nonneg (mul_nonneg (ha.eigenvalues_pos k).le ?_)
      (sq_nonneg _)
    exact (inv_pos.mpr (depletion_den_pos hb (ha.eigenvalues_pos k))).le
  have b (i) : |balance p.1 D i| ≤ 2 * site A i - balance p.1 D i := by
    have le : balance p.1 D i ≤ site A i := balance_le hb ha he i
    exact abs_le.mpr ⟨by linarith [nn i], by linarith⟩
  refine (Finset.sum_le_sum fun i _ ↦ b i).trans ?_
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_balance,
    show ∑ i, site A i = A.trace.re by rw [Matrix.trace, Complex.re_sum]; rfl]
  have up : A.trace.re ≤ R + 8 / β ^ 2 + K / r := thermal_energy_bound hb fit hr hd hR hK
  linarith [pairing_lower ha hr hd hK]

end

end DFT.Lattice.Bridge.BoseLattice
