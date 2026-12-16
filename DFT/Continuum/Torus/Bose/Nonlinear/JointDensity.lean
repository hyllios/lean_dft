/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.Bose.Nonlinear.JointHeat
import DFT.Continuum.Torus.Bose.Nonlinear.Expansion

/-!
# Two-potential control through the thermal sum and cutoff limit

## Main results

* `Control.error_bound` controls the difference of the nonlinear errors
  by the density of a single auxiliary gas.
-/

noncomputable section

namespace DFT.Continuum.Torus.Bose.Box

open ForMathlib QM.ManyBody.BoseMode Filter Topology Real

variable {D : ℕ} {β c g : ℝ}

open Matrix
open scoped Matrix.Norms.L2Operator

/-- Two directions and a common majorant on the admissible ball. -/
structure Control (c g d : ℝ) (V U : Fn D) (m : Mom D → ℝ) : Prop where
  nonneg : 0 ≤ d
  bound : ∀ q, PairBound d (V q) (U q) (m q)
  first : Small c g V
  second : Small c g U
  aux : Small c g (negative m)
  realV : IsReal V
  realU : IsReal U
  realM : IsReal (negative m)

namespace Control

variable {S : Finset (Mom D)} {V U : Fn D} {m : Mom D → ℝ} {d t : ℝ}

lemma population_joint (h : Control c g d V U m) (hD : D ≤ 3) (hb : 0 < β)
    (hc : 0 < c) (hg : 0 < g) (p r : S) :
    Joint d (fun z ↦ population β c g S (along V z) p r)
      (fun z ↦ population β c g S (along U z) p r) (population β c g S (negative m) p r) := by
  let K := fun (W : Fn D) (n : ℕ) ↦ NormedSpace.exp
    (((-((n + 1 : ℕ) * β) : ℝ) : ℂ) • operator c g S W) p r
  have lim {W : Fn D} (hw : Small c g W) (hre : IsReal W) :
      Tendsto (fun n ↦ ∑ k ∈ Finset.range n, K W k) atTop (𝓝 (population β c g S W p r)) :=
    (population_series hb (operator_hermitian c g S hre) (fun j ↦
      (half_pos hg).trans_le (uniform_gap hD hc hg hw _ j)) p r).tendsto_sum_nat
  refine Joint.lim (A := fun n ↦ ∑ k ∈ Finset.range n, K (negative m) k)
    (F := fun n z ↦ ∑ k ∈ Finset.range n, K (along V z) k)
    (G := fun n z ↦ ∑ k ∈ Finset.range n, K (along U z) k) ?_
    (fun t ht hu ↦ lim (along_small h.first ht hu) (along_real h.realV t))
    (fun t ht hu ↦ lim (along_small h.second ht hu) (along_real h.realU t))
    (lim h.aux h.realM)
  exact fun n ↦ Joint.sum _ fun k ↦ joint_heat c g h.nonneg h.bound
    (show 0 ≤ ((k + 1 : ℕ) : ℝ) * β by positivity) p r

lemma density_joint (h : Control c g d V U m) (hD : D ≤ 3) (hb : 0 < β)
    (hc : 0 < c) (hg : 0 < g) (S : Finset (Mom D)) (q : Mom D) :
    Joint d (cutoffDensity β c g V q S) (cutoffDensity β c g U q S)
      (density β c g S (negative m) q) := by
  let P := fun i : pairs q S ↦ (⟨i.val, (Finset.mem_filter.mp i.property).1⟩ : S)
  let R := fun i : pairs q S ↦ (⟨i.val-q, (Finset.mem_filter.mp i.property).2⟩ : S)
  have he (W : Fn D) : cutoffDensity β c g W q S = fun z ↦ density β c g S (along W z) q :=
    funext fun z ↦ (density_along β c g W q S z).symm
  rw [he V, he U]
  exact Joint.sum Finset.univ fun i ↦ h.population_joint hD hb hc hg (P i) (R i)

lemma mode_bound (h : Control c g d V U m) (hD : D ≤ 3) (hb : 0 < β)
    (hc : 0 < c) (hg : 0 < g) (ht : 0 < t) (hu : t ≤ 1) (q : Mom D) :
    ‖error β c g (along V t) q - error β c g (along U t) q‖ ≤
      t ^ 2 * d * ‖continuum β c g (negative m) q‖ := by
  have hv := remainder_limit hD hb hc hg h.first h.realV ht.le hu q
  have hw := remainder_limit hD hb hc hg h.second h.realU ht.le hu q
  have hm := mode_limit hD hb hc hg h.aux h.realM q
  refine le_of_tendsto_of_tendsto (hv.sub hw).norm (hm.norm.const_mul _) ?_
  refine Eventually.of_forall fun S ↦ ?_
  simp only [remainder, (cutoff_deriv hb hc hg V q S).deriv,
    (cutoff_deriv hb hc hg U q S).deriv, mul_assoc (t ^ 2)]
  exact (h.density_joint hD hb hc hg S q).remainder h.nonneg ht hu
    (cutoff_deriv hb hc hg V q S) (cutoff_deriv hb hc hg U q S)

theorem error_bound (h : Control c g d V U m) (hD : D ≤ 3) (hb : 0 < β)
    (hc : 0 < c) (hg : 0 < g) (ht : 0 < t) (hu : t ≤ 1) :
    let E := error β c g (along V t) - error β c g (along U t)
    MemHsB 2 E ∧ normHsBSq 2 E ≤ (t ^ 2 * d) ^ 2 * densityConstant D β c g := by
  intro E
  obtain ⟨hm,hk⟩ := continuum_bound hD hb hc hg h.aux h.realM
  let A := (t ^ 2 * d) ^ 2
  have hle (q : Mom D) : w q ^ 2 * ‖E q‖ ^ 2 ≤
      A * (w q ^ 2 * ‖continuum β c g (negative m) q‖ ^ 2) := by
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      (h.mode_bound hD hb hc hg ht hu q) 2) (sq_nonneg (w q))) ?_
    rw [mul_pow (t ^ 2 * d), mul_left_comm]
  simp only [MemHsB, normHsBSq, Real.rpow_two] at hm hk ⊢
  have hsum := hm.mul_left A
  have hs := hsum.of_nonneg_of_le (fun q ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)) hle
  refine ⟨hs, (hs.tsum_le_tsum hle hsum).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hk (sq_nonneg _)

end Control

end DFT.Continuum.Torus.Bose.Box
