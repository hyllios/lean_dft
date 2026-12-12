/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Lattice.Order.Sum

/-!
# Low-temperature order at every positive XXZ anisotropy

## Main results

* One inverse temperature suffices for any given accuracy, uniformly in site and volume.
* Longitudinal order in the pinned thermodynamic liminf and in the finite Gibbs trace.
-/

namespace QM.ManyBody.XXZ
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
noncomputable section


open QM.ManyBody.Ising Filter

/-- Sufficient inverse temperature for a moment within ε of saturation.
The exchange coupling is one and the longitudinal coupling is 1+Δ. -/
def orderingThreshold (Δ ε : ℝ) :=
  max 1 (max (8 * (Real.log (Order.slicePrice Δ) + Order.rate Δ) / Δ)
    (16 * Real.log (Order.amplitude Δ / ε) / Δ))

lemma orderingThreshold_pos (Δ ε : ℝ) : 0 < orderingThreshold Δ ε :=
  zero_lt_one.trans_le (le_max_left _ _)

/-- The pinned longitudinal moment approaches 1 / 2 uniformly in both the
observation site and the box as the inverse temperature goes to infinity. -/
theorem uniform_saturation {β Δ ε : ℝ} (hd : 0 < Δ) (he : 0 < ε)
    (hb : orderingThreshold Δ ε ≤ β) (N : ℕ) (p : Point) :
    1 / 2 - ε ≤ pinnedMoment N p β Δ ∧ pinnedMoment N p β Δ ≤ 1 / 2 := by
  have hp := (orderingThreshold_pos _ _).trans_le hb
  obtain ⟨_,h₁,h₂⟩ := (show 1 ≤ β ∧ _ ∧ _ from
    ⟨(max_le_iff.mp hb).1,max_le_iff.mp (max_le_iff.mp hb).2⟩)
  have hc : Order.ready β Δ := by
    unfold Order.ready
    linarith only [(div_le_iff₀ hd).mp h₁]
  have ha := Order.amplitude_pos hd
  have hh : Order.amplitude Δ / ε ≤ Real.exp (β * Δ / 16) :=
    (Real.log_le_iff_le_exp (div_pos ha he)).mp (by linarith only [(div_le_iff₀ hd).mp h₂])
  have hu : Order.amplitude Δ * Real.exp (-β * Δ / 16) ≤ ε := by
    rw [neg_mul,neg_div,Real.exp_neg,← div_eq_mul_inv]
    exact (div_le_iff₀ (Real.exp_pos _)).mpr (by linarith only [(div_le_iff₀ he).mp hh])
  refine ⟨by linarith only [hu,Order.saturation N p hp hd hc],?_⟩
  exact sub_le_self _ (div_nonneg (sum_nonneg fun A _ => nonnegative_weight N hp.le Δ A)
    (Z_pos N β Δ).le)

/-- Pinned two-dimensional spin-half XXZ ferromagnet with unit exchange,
zero applied bulk field and any easy axis Δ > 0. One threshold works for
all colder states and all sites, including the thermodynamic liminf. -/
theorem easy_axis_order {Δ : ℝ} (hd : 0 < Δ) :
    ∃ b : ℝ, 0 < b ∧ ∀ β ≥ b, ∀ p : Point,
      (∀ N, 1 / 4 ≤ pinnedMoment N p β Δ) ∧
      1 / 4 ≤ liminf (fun N => pinnedMoment N p β Δ) atTop := by
  refine ⟨orderingThreshold Δ (1 / 4),orderingThreshold_pos _ _,?_⟩
  intro β hb p
  have hh (N : ℕ) := uniform_saturation hd (by norm_num : (0 : ℝ) < 1 / 4) hb N p
  have hl (N : ℕ) : 1 / 4 ≤ pinnedMoment N p β Δ := by linarith only [(hh N).1]
  refine ⟨hl,le_liminf_of_le ?_ (Eventually.of_forall hl)⟩
  exact IsBoundedUnder.isCoboundedUnder_ge
    (isBoundedUnder_of_eventually_le (a := 1 / 2) (Eventually.of_forall fun N => (hh N).2))

/-- The order bound directly in terms of the spin observable and matrix
exponential of the full pinned Hamiltonian. -/
theorem easy_axis_trace {β Δ : ℝ} (hd : 0 < Δ)
    (hb : orderingThreshold Δ (1 / 4) ≤ β) (N : ℕ) (p : Point) :
    1 / 4 ≤ trace (longitudinalSpin N p * exp ((-β) • pinned N Δ)) /
      trace (exp ((-β) • pinned N Δ)) := by
  rw [← pinnedMoment_eq_trace]
  linarith only [(uniform_saturation hd (by norm_num : (0 : ℝ) < 1 / 4) hb N p).1]

end
end QM.ManyBody.XXZ
