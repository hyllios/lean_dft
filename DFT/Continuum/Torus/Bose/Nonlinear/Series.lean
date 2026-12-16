/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.Bose.Nonlinear.Heat

/-!
# Summing the heat kernels for the Bose matrix

## Main results

* `population_series` recovers the finite occupation matrix by a convergent heat series.
* `population_major` transfers entrywise comparison to all orders of that matrix.
-/

noncomputable section

namespace DFT.Continuum.Torus.Bose.Box

open ForMathlib QM.ManyBody.BoseMode Filter Topology Real

variable {D : ℕ} {β c g : ℝ}

open Matrix
open scoped Matrix.Norms.L2Operator

variable {S : Finset (Mom D)} {V : Fn D}

private lemma scalar_series (hb : 0 < β) {x : ℝ} (hx : 0 < x) :
    HasSum (fun n : ℕ ↦ (Real.exp (-((n + 1 : ℕ) * β) * x) : ℂ))
      (depletion β x : ℂ) := by
  let r := exp (-(β * x))
  have hr : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have he : (1 - r)⁻¹ * r = depletion β x := by
    have := depletion_den_pos hb hx
    unfold r depletion
    rw [Real.exp_neg, ← div_eq_inv_mul]
    field_simp
  have hh := (hasSum_geometric_of_lt_one (Real.exp_pos _).le hr).mul_right r
  rw [he] at hh
  have hk (n : ℕ) : exp (-((n + 1 : ℕ) * β) * x) = r ^ n * r := by
    rw [← pow_succ]
    unfold r
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  simp_rw [hk]
  exact hh.mapL Complex.ofRealCLM

theorem population_series (hb : 0 < β) (h : (operator c g S V).IsHermitian)
    (hp : ∀ j, 0 < h.eigenvalues j) (p r : S) :
    HasSum (fun n : ℕ ↦ NormedSpace.exp
      (((-((n + 1 : ℕ) * β) : ℝ) : ℂ) • operator c g S V) p r)
      (population β c g S V p r) := by
  rw [occupation_formula hb h hp]
  have he (t : ℝ) : NormedSpace.exp ((t : ℂ) • operator c g S V) p r =
      ∑ j : S, h.eigenvectorUnitary.val p j * (Real.exp (t * h.eigenvalues j) : ℂ) *
        star (h.eigenvectorUnitary.val r j) := by
    rw [exp_spectral h, Unitary.conjStarAlgAut_apply, Matrix.mul_apply]
    simp only [mul_diagonal, star_eq_conjTranspose, conjTranspose_apply]
  simp_rw [he]
  refine hasSum_sum fun j _ ↦ ?_
  exact ((scalar_series hb (hp j)).mul_left _).mul_right _

theorem population_major (hD : D ≤ 3) (hb : 0 < β) (hc : 0 < c) (hg : 0 < g)
    (hs : Small c g V) (hr : IsReal V) (p r : S) :
    Major (fun z ↦ population β c g S (along V z) p r) (population β c g S (attractive V) p r) := by
  let K := fun (W : Fn D) (n : ℕ) ↦ NormedSpace.exp
    (((-((n + 1 : ℕ) * β) : ℝ) : ℂ) • operator c g S W) p r
  have lim {W : Fn D} (hw : Small c g W) (hre : IsReal W) :
      Tendsto (fun n ↦ ∑ k ∈ Finset.range n, K W k) atTop (𝓝 (population β c g S W p r)) :=
    (population_series hb (operator_hermitian c g S hre) (fun j ↦
      (half_pos hg).trans_le (uniform_gap hD hc hg hw _ j)) p r).tendsto_sum_nat
  refine Major.lim (A := fun n ↦ ∑ k ∈ Finset.range n, K (attractive V) k)
    (F := fun n z ↦ ∑ k ∈ Finset.range n, K (along V z) k) ?_
    (fun t ht hu ↦ lim (along_small hs ht hu) (along_real hr t))
    (lim (attractive_small hs) (attractive_real hr))
  exact fun n ↦ Major.sum _ fun k ↦ heat_major c g V
    (show 0 ≤ ((k + 1 : ℕ) : ℝ) * β by positivity) p r

end DFT.Continuum.Torus.Bose.Box
