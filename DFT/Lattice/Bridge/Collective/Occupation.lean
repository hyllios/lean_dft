/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Collective.Uniform

/-!
# Anomalous response and macroscopic pair occupation

Every number state has the same normalized staggered pair mode.
Average its eigenvalue exactly before passing to the volume limit.

## Main results

* `ordered` compares the vanishing anomalous matrix and the macroscopic mode.
* `occupation_limit` gives the eigenvalue per site in the limit.
-/

namespace DFT.Lattice.Bridge.Collective

noncomputable section
open Matrix QM.ManyBody Finset HardCore

variable {L : ℕ}
open Filter Topology

def occupation (L : ℕ) := ((L : ℝ)+2)/6

lemma average (hL : 0 < L) :
    (∑ k : Level L, etaPairOccupation L k.val) = (L+1 : ℝ)*occupation L := by
  rw [Fin.sum_univ_eq_sum_range (etaPairOccupation L)]
  have he (k : ℕ) : etaPairOccupation L k =
      (((L : ℝ)+1)*k - (k : ℝ)^2)/L := by unfold etaPairOccupation; ring
  simp_rw [he]
  rw [← sum_div,sum_sub_distrib,← mul_sum,sum_first,sum_second,occupation]
  field_simp
  ring

lemma averaged_mode (hL : 0 < L) (β : ℝ) :
    correlations (ensemble L β 0) *ᵥ (etaPairMode L).ofLp =
      (occupation L : ℂ) • (etaPairMode L).ofLp := by
  rw [mean_correlations,smul_mulVec,Matrix.sum_mulVec]
  have he (k : Level L) := etaPairDensity_mulVec (Nat.le_of_lt_succ k.isLt)
  simp_rw [he]
  rw [← Finset.sum_smul,← Complex.ofReal_sum,average hL,Complex.ofReal_mul,
    Complex.ofReal_add,Complex.ofReal_natCast,Complex.ofReal_one,smul_smul,
    inv_mul_cancel_left₀]
  exact_mod_cast (show (L : ℝ) + 1 ≠ 0 by positivity)

theorem ordered (hL : 0 < L) (β : ℝ) :
    pairingMatrix (ensemble L β 0) = 0 ∧ ‖etaPairMode L‖ = 1 ∧
    correlations (ensemble L β 0) *ᵥ (etaPairMode L).ofLp =
      (occupation L : ℂ) • (etaPairMode L).ofLp ∧
    deriv (order L β) 0 = β * occupation L := by
  refine ⟨anomalous_zero L β,norm_etaPairMode hL,averaged_mode hL β,?_⟩
  rw [(slope hL β).deriv,occupation]
  ring

theorem occupation_limit :
    Tendsto (fun L : ℕ => occupation L / L) atTop (𝓝 (1/6)) := by
  have hh : Tendsto (fun L : ℕ => 2/(L : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have he := (hh.const_add 1).div_const 6
  rw [add_zero] at he
  apply he.congr'
  filter_upwards [eventually_gt_atTop 0] with L hl
  unfold occupation
  field_simp

end

end DFT.Lattice.Bridge.Collective
