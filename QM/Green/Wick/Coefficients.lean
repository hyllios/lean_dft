/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.Green.Wick.Ordered

/-!
# Connected ordered integrals for a normalized Green function

Centering the perturbation leaves the Green function invariant and annihilates the first
partition-function coefficient. In quadratic order just the two-vertex vacuum trace remains
to be subtracted.

## Main results

* `centered_coeff_one` and `centered_coeff_two` give the connected integrals before Wick expansion.
-/

namespace QM.Green.Wick

open Matrix QM.Finite

variable {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d] {H : Matrix d d ℂ}

/-- One chronological sector with centered perturbations and its vacuum contribution removed. -/
noncomputable def centeredSector (H V A B : Matrix d d ℂ) (β τ : ℝ) (l r : ℕ) :=
  let ρ := gibbs H β
  let D := fun t => heisIm H t (center ρ V)
  sector l r β τ fun us vs => externalTrace ρ (heisIm H τ A) B (us.map D).prod (vs.map D).prod

private lemma center_zero (hh : H.IsHermitian) (β : ℝ) (V : Matrix d d ℂ) :
    trace (gibbs H β * center (gibbs H β) V) = 0 := by
  simp [center, Matrix.mul_sub, trace_sub, trace_smul, trace_gibbs hh]

theorem centered_coeff_one (hh : H.IsHermitian) (V A B : Matrix d d ℂ) (β τ : ℝ) :
    couplingCoeff (matsubaraCoupling H V A B β τ) 1 =
      centeredSector H V A B β τ 0 1 + centeredSector H V A B β τ 1 0 := by
  rw [← matsubaraCoupling_sub_scalar H V A B β τ (trace (gibbs H β * V))]
  change couplingCoeff (matsubaraCoupling H (center (gibbs H β) V) A B β τ) 1 = _
  rw [matsubaraCoupling_coeff_one hh]
  simp [centeredSector, sector, simplex, externalTrace, stationary_trace hh,
    center_zero hh, add_comm]

omit [Nonempty d] in
private lemma normalized_block (hh : H.IsHermitian) (V A B : Matrix d d ℂ) (β τ : ℝ) (l r : ℕ) :
    let W := center (gibbs H β) V
    let K := matsubaraInsertion H W
    let E := trace (gibbs H β * heisIm H τ A * B)
    centeredSector H V A B β τ l r =
      trace (K l (β - τ) * A * K r τ * B) / (partitionFn H β : ℂ) -
        E * (trace (K l (β - τ) * K r τ) / (partitionFn H β : ℂ)) := by
  intro W K E
  have vac := sector_normalized hh W 1 1 β τ l r
  simp only [Matrix.mul_one, picture_one] at vac
  rw [sector_normalized hh W A B β τ, vac]
  exact (sector_trace (continuous_picture H W) _ _ _ l r β τ).symm

private lemma centered_z_one (hh : H.IsHermitian) (β : ℝ) (V : Matrix d d ℂ) :
    trace (matsubaraInsertion H (center (gibbs H β) V) 1 β) = 0 := by
  let W := center (gibbs H β) V
  have hc : trace (gibbs H β * W) = 0 := center_zero hh β V
  rw [gibbs_eq_exp hh, Matrix.smul_mul, trace_smul, smul_eq_mul] at hc
  have hz : (partitionFn H β : ℂ) ≠ 0 := by exact_mod_cast (partitionFn_pos hh β).ne'
  have hv := (mul_eq_zero.mp hc).resolve_left (inv_ne_zero hz)
  rw [trace_matsubaraInsertion_one]
  change (β : ℂ) * trace (NormedSpace.exp ((-(β : ℂ)) • H) * W) = 0
  simpa only [Complex.ofReal_neg] using congrArg ((β : ℂ) * ·) hv |>.trans (mul_zero _)

theorem centered_coeff_two (hh : H.IsHermitian) (V A B : Matrix d d ℂ) (β τ : ℝ) :
    couplingCoeff (matsubaraCoupling H V A B β τ) 2 =
      -(centeredSector H V A B β τ 0 2 + centeredSector H V A B β τ 1 1 +
        centeredSector H V A B β τ 2 0) := by
  let W := center (gibbs H β) V
  let K := matsubaraInsertion H W
  let Z := (partitionFn H β : ℂ)
  have hz : Z ≠ 0 := by
    dsimp [Z]
    exact_mod_cast (partitionFn_pos hh β).ne'
  have hz0 : trace (K 0 β) = Z := by
    simpa only [K, matsubaraInsertion, Z, boltzmann_eq_exp hh, Complex.ofReal_neg] using
      trace_boltzmann hh β
  have hz1 : trace (K 1 β) = 0 := centered_z_one hh β V
  have hz2 := trace_matsubaraInsertion_two_split H W β τ
  have h0 := sector_normalized hh W A B β τ 0 0
  simp only [block, Matrix.mul_one] at h0
  rw [← matsubaraCoupling_sub_scalar H V A B β τ (trace (gibbs H β * V))]
  change couplingCoeff (matsubaraCoupling H W A B β τ) 2 = _
  rw [matsubaraCoupling_coeff_two hh]
  change -(∑ k ∈ Finset.range 3, trace (K k (β - τ) * A * K (2 - k) τ * B)) / trace (K 0 β) +
    (_ * trace (K 1 β) + _ * trace (K 2 β)) / trace (K 0 β) ^ 2 -
    _ * trace (K 1 β) ^ 2 / trace (K 0 β) ^ 3 = _
  rw [hz0, hz1, hz2, normalized_block hh, normalized_block hh, normalized_block hh, ← h0]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub,
    Nat.reduceAdd, mul_zero, zero_pow (by decide : 2 ≠ 0), zero_div, sub_zero, K, W, Z]
  field_simp [show (partitionFn H β : ℂ) ≠ 0 from hz]
  ring

end QM.Green.Wick
