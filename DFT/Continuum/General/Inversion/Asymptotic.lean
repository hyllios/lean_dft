/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Continuum.General.Inversion.Cancellation
import DFT.Continuum.General.Inversion.Hartree

/-!
# Asymptotic exchange-correlation potential of a neutral two-electron system

The power multiplying the leading exponential matters. We compute the
coefficient for a general logarithmic radial correction, then specialize
to the neutral Coulomb exponent.

## Main results

* `inverse_tail` computes the coefficient from the logarithmic derivatives.
* `neutral_xc_tail` gives the exchange-correlation coefficient of minus one.
-/

namespace DFT.Continuum.General.Inversion.Molecular

open Filter MeasureTheory Bornology Topology QM.Schrodinger.Basis DFT.Continuum.Coulomb
noncomputable section

local notation "X" => EuclideanSpace ℝ (Fin 3)

variable {K : ℕ} {R : Fin K → X} {u : X → ℝ} {κ β : ℝ}

/-- Logarithmic derivative data for an orbital with a radial exponential
and power prefactor. Angular dependence is allowed. -/
structure Tail (u : X → ℝ) (κ β : ℝ) : Prop where
  radialPart : Tendsto (fun x => ‖x‖ * ∑ i, radial i x * corrected u 0 κ i x)
    (cobounded X) (𝓝 β)
  square : Tendsto (fun x => ‖x‖ * ∑ i, corrected u 0 κ i x ^ 2)
    (cobounded X) (𝓝 0)
  divergencePart : Tendsto (fun x => ‖x‖ * divergence (corrected u 0 κ) x)
    (cobounded X) (𝓝 0)

private lemma drift_square (u : X → ℝ) (κ : ℝ) {x : X} (hx : x ≠ 0) :
    ∑ i, drift u i x ^ 2 = (∑ i, corrected u 0 κ i x ^ 2) -
      2 * κ * (∑ i, radial i x * corrected u 0 κ i x) + κ ^ 2 := by
  have h (i : Fin 3) : drift u i x ^ 2 = corrected u 0 κ i x ^ 2 -
      2 * κ * (radial i x * corrected u 0 κ i x) + κ ^ 2 * radial i x ^ 2 := by
    rw [corrected, sub_zero]
    ring
  simp_rw [h]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, radial_sum hx, mul_one]

private lemma off_centres (R : Fin K → X) : ∀ᶠ x in cobounded X, x ∉ Set.range R := by
  rw [Metric.cobounded_eq_cocompact]
  exact (Set.finite_range R).isCompact.compl_mem_cocompact

/-- Orbital power β and exponential rate κ give coefficient -κ(1+β). -/
theorem inverse_tail (hu : Orbital R u) (ht : Tail u κ β) :
    Tendsto (fun x => ‖x‖ * (potential u x + -(κ ^ 2) / 2))
      (cobounded X) (𝓝 (-κ * (1 + β))) := by
  have h := (((ht.divergencePart.add ht.square).sub (ht.radialPart.const_mul (2 * κ))).div_const
    2).const_add (-κ)
  rw [show -κ + (0 + 0 - 2 * κ * β) / 2 = -κ * (1 + β) by ring] at h
  apply h.congr'
  filter_upwards [off_centres R, tendsto_norm_cobounded_atTop.eventually
    (eventually_gt_atTop 0)] with x hx hr
  rw [remove_pole hu hx (norm_pos_iff.mp hr) κ, sub_zero, drift_square u κ (norm_pos_iff.mp hr)]
  have hn := hr.ne'
  field_simp
  ring

/-- Finite nuclear fields have far-field coefficient minus their total charge. -/
theorem nuclear_tail (R : Fin K → X) (Z : Fin K → ℝ) :
    Tendsto (fun x => ‖x‖ * nuclearPotential R Z x) (cobounded X) (𝓝 (-(∑ k, Z k))) := by
  simp only [nuclearPotential, Finset.mul_sum, ← Finset.sum_neg_distrib]
  apply tendsto_finsetSum
  intro k _
  have h := (radius_ratio (R k)).const_mul (-Z k)
  rw [mul_one] at h
  exact h.congr' (.of_forall fun x => by ring)

/-- Exchange-correlation potential for the canonical inverse in the gauge
with orbital energy -κ²/2. -/
def xc (R : Fin K → X) (Z : Fin K → ℝ) (u : X → ℝ) (κ : ℝ) (x : X) :=
  potential u x + -(κ ^ 2) / 2 - nuclearPotential R Z x - hartree (density u) x

/-- Neutral two-electron tail under explicit logarithmic derivative and
density decay hypotheses. -/
theorem neutral_xc_tail (hu : Orbital R u) (Z : Fin K → ℝ) (hZ : ∑ k, Z k = 2)
    (hk : 0 < κ) (ht : Tail u κ (1 / κ - 1)) (hc : Continuous (density u))
    (hm : Integrable (fun y => ‖y‖ * density u y))
    (hd : Tendsto (fun y => ‖y‖ * density u y) (cobounded X) (𝓝 0)) :
    Tendsto (fun x => ‖x‖ * xc R Z u κ x) (cobounded X) (𝓝 (-1)) := by
  have hi : Integrable (density u) := hu.lp.integrable_sq.const_mul 2
  have h := ((inverse_tail hu ht).sub (nuclear_tail R Z)).sub (hartree_tail hc hi hm hd)
  rw [hZ, (density_inversion hu).2, show -κ * (1 + (1 / κ - 1)) - -2 - 2 = -1 by
    field_simp
    ring] at h
  simpa only [xc, mul_sub] using h

end

end DFT.Continuum.General.Inversion.Molecular
