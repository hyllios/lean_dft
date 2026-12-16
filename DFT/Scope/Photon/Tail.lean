/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Scope.Photon.Domain

/-!
# Compactness estimates for the photon form domain

A number bound gives a uniform tail estimate on electronic
probabilities. Coordinatewise convergence is then sufficient
for convergence of both masses.

## Main results

* `number_tail` bounds all levels above the cutoff.
* `probability_limit` rules out loss of mass.
-/

namespace DFT.Scope.Photon

noncomputable section
open DFT.Scope.PhotonDimer Filter QM.ManyBody.BoseMode
open scoped InnerProductSpace Topology
open Finset

def Pointwise (u : ℕ → Ladder) (x : Ladder) :=
  ∀ m : ℕ, Tendsto (fun k => u k m) atTop (𝓝 (x m))

def partialMass (u : Ladder) (N : ℕ) := ∑ i ∈ range N, ‖u i‖ ^ 2

lemma mass_series (u : Ladder) : HasSum (fun n => ‖u n‖ ^ 2) (‖u‖ ^ 2) := by
  simpa using lp.hasSum_norm (by norm_num) u

lemma partial_le (u : Ladder) (N : ℕ) : partialMass u N ≤ ‖u‖^2 :=
  (mass_series u).summable.sum_le_tsum _ (fun _ _ => sq_nonneg _) |>.trans_eq
    (mass_series u).tsum_eq

lemma partial_limit {u : ℕ → Ladder} {x : Ladder} (hu : Pointwise u x) (N : ℕ) :
    Tendsto (fun k => partialMass (u k) N) atTop (𝓝 (partialMass x N)) :=
  tendsto_finsetSum _ fun i _ => (hu i).norm.pow _

theorem number_tail (u : Orbital) (N : ℕ) :
    (N+1 : ℝ)*(‖u.amp‖^2 - partialMass u.amp (N+1)) ≤ ‖u.lower‖^2 := by
  have ha := ((hasSum_nat_add_iff' (N+1)).mpr (mass_series u.amp)).mul_left (N+1 : ℝ)
  have hl := (hasSum_nat_add_iff' N).mpr (mass_series u.lower)
  refine (hasSum_le ?_ ha hl).trans (sub_le_self _ (sum_nonneg fun _ _ => sq_nonneg _))
  intro i
  rw [Orbital.lower_apply,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,
    Real.sq_sqrt (by positivity),Nat.add_assoc,Nat.cast_add]
  exact mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) i]) (sq_nonneg _)

theorem probability_limit {u : ℕ → Orbital} {x : Orbital} {B : ℝ}
    (hu : Pointwise (fun k => (u k).amp) x.amp) (hb : ∀ k, ‖(u k).lower‖ ≤ B) :
    Tendsto (fun k => ‖(u k).amp‖^2) atTop (𝓝 (‖x.amp‖^2)) := by
  apply tendsto_order.mpr
  constructor
  · intro l hl
    obtain ⟨N,hN⟩ := ((mass_series x.amp).tendsto_sum_nat.eventually (lt_mem_nhds hl)).exists
    have hh : l < partialMass x.amp N := hN
    filter_upwards [(partial_limit hu N).eventually (lt_mem_nhds hh)] with k hk
    exact hk.trans_le (partial_le _ _)
  intro r hr
  obtain ⟨N,hN⟩ := exists_nat_gt (B^2/(r-‖x.amp‖^2))
  rw [div_lt_iff₀ (sub_pos.mpr hr)] at hN
  have hp : partialMass x.amp (N+1) < r - B^2/(N+1 : ℝ) := by
    rw [lt_sub_comm,div_lt_iff₀ (by positivity : 0 < (N+1 : ℝ))]
    nlinarith [partial_le x.amp (N+1),Nat.cast_nonneg (α := ℝ) N]
  filter_upwards [(partial_limit hu (N+1)).eventually (gt_mem_nhds hp)] with k hk
  have hh := (number_tail (u k) N).trans (pow_le_pow_left₀ (norm_nonneg _) (hb k) 2)
  rw [mul_comm,← le_div_iff₀ (by positivity : 0 < (N+1 : ℝ))] at hh
  change partialMass (u k).amp (N+1) < r - B^2/(N+1 : ℝ) at hk
  linarith

end
end DFT.Scope.Photon
