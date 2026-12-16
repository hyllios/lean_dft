/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Lattice.Bridge.BoseLattice.DualBound

/-!
# Uniform thermal energy and suppression of the high-energy tail

## Main results

* `grid_energy_bound` bounds the first moment of the occupation numbers.
* `grid_tail_bound` controls the mass above any positive energy cutoff.
-/

namespace DFT.Lattice.Bridge.BoseLattice

open Matrix Matrix.Spectral Real QM.ManyBody.BoseMode
open scoped ComplexOrder
noncomputable section

variable {M : ℕ} [NeZero M] {β : ℝ} {v : Fin M → ℝ}

variable {D : Fin M → ℝ} {r K R : ℝ} {φ : Fin M → ℂ}
  {p : (Fin M → ℝ) × (Fin M → ℂ)}

lemma pairing_lower (ha : (field (kinetic M) v).PosDef) (hr : 0 < r)
    (hd : ∀ i, r ≤ D i) (hK : variation D ≤ K) : -(K / r) ≤ pairing v D :=
  (neg_le_neg ((variation_sqrt hr hd).trans
    (div_le_div_of_nonneg_right hK hr.le))).trans (sqrt_trial ha fun i ↦ hr.le.trans (hd i))

lemma thermal_energy_bound (hb : 0 < β) (fit : Thermal (kinetic M) β (sampled D φ) φ p)
    (hr : 0 < r) (hd : ∀ i, r ≤ D i) (hR : ∀ i, D i ≤ R) (hK : variation D ≤ K) :
    (cfc (fun x ↦ x * depletion β x) (field (kinetic M) p.1)).trace.re ≤
      R + 8 / β ^ 2 + K / r := by
  obtain ⟨ha, he⟩ := regular_fit hb fit
  have hc : ContinuousOn (depletion β) (spectrum ℝ (field (kinetic M) p.1)) := by
    rw [ha.isHermitian.spectrum_real_eq_range_eigenvalues]
    exact (Set.finite_range _).continuousOn _
  have eq := cfc_mul id (depletion β) _ continuousOn_id hc
  rw [cfc_id ℝ _ ha.isHermitian.isSelfAdjoint] at eq
  have up := thermal_trace_bound (by norm_num : (0 : ℝ) ≤ 2) hb ha he
  rw [← eq, show (2 * (2 / β)) ^ 2 / 2 = 8 / β ^ 2 by ring] at up
  have lo := pairing_lower ha hr hd hK
  simp only [pairing, Finset.sum_div, mul_div_assoc] at lo
  change (cfc (fun x ↦ id x * depletion β x) (field (kinetic M) p.1)).trace.re ≤ _
  linarith [mass_le hR]

theorem grid_energy_bound (hb : 0 < β) (fit : Thermal (kinetic M) β (sampled D φ) φ p)
    (hr : 0 < r) (hd : ∀ i, r ≤ D i) (hR : ∀ i, D i ≤ R) (hK : variation D ≤ K)
    (ha : (field (kinetic M) p.1).PosDef) :
    ∑ i, ha.isHermitian.eigenvalues i * depletion β (ha.isHermitian.eigenvalues i) ≤
      R + 8 / β ^ 2 + K / r := by
  have h := thermal_energy_bound hb fit hr hd hR hK
  rw [ha.isHermitian.trace_cfc _ (basis_eigen ha.isHermitian), Complex.re_sum] at h
  exact h

theorem grid_tail_bound (hb : 0 < β) (fit : Thermal (kinetic M) β (sampled D φ) φ p)
    (hr : 0 < r) (hd : ∀ i, r ≤ D i) (hR : ∀ i, D i ≤ R) (hK : variation D ≤ K)
    (ha : (field (kinetic M) p.1).PosDef) {L : ℝ} (hL : 0 < L) :
    ∑ i with L < ha.isHermitian.eigenvalues i, depletion β (ha.isHermitian.eigenvalues i) ≤
      (R + 8 / β ^ 2 + K / r) / L := by
  rw [le_div_iff₀ hL, mul_comm, Finset.mul_sum, Finset.sum_filter]
  refine le_trans (Finset.sum_le_sum fun i _ ↦ ?_) (grid_energy_bound hb fit hr hd hR hK ha)
  have he := ha.eigenvalues_pos i
  have hn : 0 < depletion β (ha.isHermitian.eigenvalues i) :=
    inv_pos.mpr (depletion_den_pos hb he)
  split
  · exact mul_le_mul_of_nonneg_right (by assumption : L < _).le hn.le
  · exact (mul_pos he hn).le

end

end DFT.Lattice.Bridge.BoseLattice
