/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.TDDFT.Geometric.Projection
import DFT.Lattice.TDDFT.Prop9General

/-!
# Forbidden acceleration for geometric propagation

At the common ground state the two empty configurations have zero
initial amplitude and zero derivative even after a diagonal complex
correction. Their probabilities are therefore little-o of time squared.
Only differentiability at the initial time is needed.

## Main results

* `imbalance_limit` gives the second-order obstruction.
* `forbidden` excludes the very same paths as `prop9_general`.
-/

namespace DFT.Lattice.TDDFT.Geometric

open Matrix DFT.Lattice.HK Filter Topology

noncomputable section

private lemma imbalance (x : State (Fin 6)) :
    wsq ⬝ᵥ tdens occ4 x =
      2 * ((x.1 0 ^ 2 + x.2 0 ^ 2) - (x.1 5 ^ 2 + x.2 5 ^ 2)) := by
  simp [wsq, tdens, occ4, Qf, Nmat, mulVec_diagonal, dotProduct, Fin.sum_univ_succ]
  ring

private lemma little {f : ℝ → ℝ} {t₀ : ℝ} (h : HasDerivAt f 0 t₀) (h0 : f t₀ = 0) :
    Tendsto (fun t => f t ^ 2 / (t - t₀) ^ 2) (𝓝[≠] t₀) (𝓝 0) := by
  simpa only [slope_fun_def_field, h0, sub_zero, div_pow, zero_pow (by decide : 2 ≠ 0)]
    using h.tendsto_slope.pow 2

variable {x : ℝ → State (Fin 6)} {a t₀ : ℝ} {v w : Fin 4 → ℝ}

/-- The limit holds for arbitrary finite real and imaginary site fields at the initial time. -/
theorem imbalance_limit (hx : x t₀ = (a • ψsq, 0))
    (hd : HasDerivAt x (schr H0sq occ4 v (x t₀) + normal occ4 (x t₀) w) t₀) :
    Tendsto (fun t => (wsq ⬝ᵥ tdens occ4 (x t)) / (t - t₀) ^ 2) (𝓝[≠] t₀) (𝓝 0) := by
  rw [hx] at hd
  have ha (c : Fin 6) (hc : c = 0 ∨ c = 5) :
      Tendsto (fun t => (x t).1 c ^ 2 / (t - t₀) ^ 2) (𝓝[≠] t₀) (𝓝 0) := by
    refine little ((hasDerivAt_pi.mp (hasDerivAt_fst' hd) c).congr_deriv ?_) ?_
    · rcases hc with rfl | rfl <;> simp [schr, normal, act, ψsq]
    · rcases hc with rfl | rfl <;> simp [hx, ψsq]
  have hb (c : Fin 6) (hc : c = 0 ∨ c = 5) :
      Tendsto (fun t => (x t).2 c ^ 2 / (t - t₀) ^ 2) (𝓝[≠] t₀) (𝓝 0) := by
    refine little ((hasDerivAt_pi.mp (hasDerivAt_snd' hd) c).congr_deriv ?_) (by simp [hx])
    simp only [schr, Prod.snd_add, Pi.add_apply, Pi.neg_apply, hamN_mulVec_apply]
    rcases hc with rfl | rfl <;>
      simp [normal, act, mulVec, H0sq, dotProduct, ψsq, Fin.sum_univ_succ]
  have h := ((ha 0 (.inl rfl)).add (hb 0 (.inl rfl))).sub
    ((ha 5 (.inr rfl)).add (hb 5 (.inr rfl)))
  simpa only [imbalance, mul_div_assoc, sub_div, add_div, add_zero, sub_zero, mul_zero] using
    h.const_mul 2

private lemma source_orthogonal (a : ℝ) :
    wsq ⬝ᵥ qsrc H0sq occ4 (a • ψsq, 0) = 0 := by
  rw [dotProduct, Fin.sum_univ_four]
  simp only [qsrc, Qf, sub_mulVec, ← mulVec_mulVec, Nmat, mulVec_zero,
    dotProduct_zero, add_zero]
  simp only [mulVec, dotProduct, Pi.sub_apply, diagonal_apply]
  norm_num [H0sq, ψsq, wsq, occ4, Fin.sum_univ_succ, vecMul, dotProduct]
  ring

/-- Geometric projection cannot produce the square counterexample from the same
state, even with arbitrary additional real local potentials. -/
theorem forbidden (hx : x t₀ = (a • ψsq, 0))
    (hd : HasDerivAt x (schr H0sq occ4 v (x t₀) + normal occ4 (x t₀) w) t₀)
    {u : Fin 4 → ℝ} (hu : wsq ⬝ᵥ u ≠ 0) :
    ¬ ∀ᶠ t in 𝓝 t₀, tdens occ4 (x t) = ftDensU a u t₀ t := by
  intro h
  have hz : wsq ⬝ᵥ tdens occ4 (a • ψsq, 0) = 0 := by simp [imbalance, ψsq]
  have hm : (0 : ℝ) = -(wsq ⬝ᵥ u) / 2 := by
    apply tendsto_nhds_unique_of_eventuallyEq (imbalance_limit hx hd) tendsto_const_nhds
    filter_upwards [h.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht0
    have hne : t - t₀ ≠ 0 := sub_ne_zero.mpr ht0
    have hform : ftDensU a u t₀ t = tdens occ4 (a • ψsq, 0) +
        ((t - t₀) ^ 2 / 2) • (qsrc H0sq occ4 (a • ψsq, 0) - u) := rfl
    simp only [ht, hform, dotProduct_add, hz, zero_add, dotProduct_smul, smul_eq_mul,
      dotProduct_sub, source_orthogonal, zero_sub]
    field_simp
  exact hu (by linarith)

end

end DFT.Lattice.TDDFT.Geometric
