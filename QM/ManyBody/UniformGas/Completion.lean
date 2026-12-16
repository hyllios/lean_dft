/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.UniformGas.Replication
import QM.ManyBody.UniformGas.TotalError

/-!
# Lower bounds by completion to a flat cube

## Main results

* `completion` bounds the sum of the two normalized canonical energies.
* `completion_error` gives a finite-scale lower bound from a regular complement.
* `completion_limit` uses only the qualitative upper bound on the complement.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Real Topology
open QM.ManyBody.Localization.Interface

namespace QM.ManyBody.UniformGas

variable {ρ σ : X → ℝ} {v : X} {d c : ℝ} {N k : ℕ} {L : ℝ≥0}

/-- Energy per unit mass multiplier, in fixed spatial coordinates. -/
def normalized (ρ : X → ℝ) (N : ℕ) := search (dense ρ N) / (N : ℝ) ^ (4 / 3 : ℝ)

lemma dense_flat (v : X) (d : ℝ) (c : ℝ) (N : ℕ) :
    dense (flat c (cell v d)) N = measure (flat (N * c) (cell v d)) := by
  rw [dense, flat_measure (cell_measurable _ _), flat_measure (cell_measurable _ _),
    smul_smul, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]

lemma flat_lower (hd : 0 < d) (hc : 0 < c) (hN : 0 < N)
    (ha : Available (dense (flat c (cell v d)) N)) :
    bulk * (d ^ 3 * c ^ (4 / 3 : ℝ)) ≤ normalized (flat c (cell v d)) N := by
  rw [normalized, dense_flat _ _ c]
  rw [dense_flat _ _ c] at ha
  have he := cube_lower ha hd (by positivity)
  rw [Real.mul_rpow (by positivity) hc.le] at he
  rw [le_div_iff₀ (by positivity)]
  convert he using 1
  ring

private lemma complete_measure (h : Profile ρ) (g : Profile σ)
    (he : ρ + σ =ᵐ[volume] flat c (cell v d)) (N : ℕ) :
    dense ρ N + dense σ N = dense (flat c (cell v d)) N := by
  rw [dense, dense, dense, ← smul_add, measure, measure, measure,
    ← withDensity_add_left h.measurable.ennreal_ofReal]
  congr 1
  apply withDensity_congr_ae
  filter_upwards [he] with x hx
  rw [← hx, Pi.add_apply, Pi.add_apply, ENNReal.ofReal_add (h.nonneg x) (g.nonneg x)]

/-- A finite-size comparison with no error from rounding the uniform cube. -/
theorem completion (h : Profile ρ) (g : Profile σ) (hd : 0 < d) (hc : 0 < c)
    (he : ρ + σ =ᵐ[volume] flat c (cell v d)) (hN : 0 < N) :
    bulk * (d ^ 3 * c ^ (4 / 3 : ℝ)) ≤ normalized ρ N + normalized σ N := by
  have ha := (h.available N).add (g.available N)
  have hu := subadditive (h.available N) (g.available N)
  rw [complete_measure h g he] at ha hu
  rw [normalized, normalized, ← add_div]
  exact (flat_lower hd hc hN ha).trans (div_le_div_of_nonneg_right hu (by positivity))

/-- The finite reference energy enters with the opposite sign in the lower bound. -/
theorem completion_error (h : Profile ρ) (g : Profile σ) (hd : 0 < d) (hc : 0 < c)
    (he : ρ + σ =ᵐ[volume] flat c (cell v d)) (hl : Slope σ L) (hN : 0 < N) (hk : 0 < k) :
    bulk * (d ^ 3 * c ^ (4 / 3 : ℝ)) - perVolume k * (∫ x, σ x ^ (4 / 3 : ℝ)) -
      9 / 2 * (8 * L + 3) * √(k / radius N) * (∫ x, σ x) ≤ normalized ρ N := by
  have hu := balanced g hl hN hk
  rw [slow_energy g hN, ← normalized] at hu
  rw [sub_sub, sub_le_iff_le_add]
  exact (completion h g hd hc he hN).trans (add_le_add_right hu _)

/-- Subtract the local-density upper bound of a complementary profile. -/
theorem completion_limit (h : Profile ρ) (g : Profile σ) (hd : 0 < d) (hc : 0 < c)
    (he : ρ + σ =ᵐ[volume] flat c (cell v d)) {a : ℝ}
    (ha : a < bulk * (d ^ 3 * c ^ (4 / 3 : ℝ) - ∫ x, σ x ^ (4 / 3 : ℝ))) :
    ∀ᶠ n in atTop, a < normalized ρ n := by
  rw [mul_sub] at ha
  filter_upwards [eventually_gt_atTop 0, high_density g (lt_sub_comm.mp ha)] with n hn hu
  exact lt_of_lt_of_le (lt_sub_comm.mp hu) (sub_le_iff_le_add.mpr (completion h g hd hc he hn))

end QM.ManyBody.UniformGas
end
