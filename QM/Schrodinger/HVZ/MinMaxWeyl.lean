/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Unbounded.EssentialSpectrum.Defs

/-!
# Finite-dimensional trials at a Weyl threshold

## Main results

* `LinearPMap.exists_orthonormal_approx_of_essential` produces any prescribed finite number
  of orthonormal approximate eigenvectors at a singular energy.
-/

open Filter Topology Module Submodule
open PhyslibAlpha.ProbabilisticTheory.QuantumMechanics.Essential

namespace LinearPMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A : H →ₗ.[ℂ] H} {lam : ℝ} {hA : IsSelfAdjoint A}

/-- Removing the components along an existing orthonormal family preserves the limiting
norm and defect of a singular sequence. -/
theorem exists_orthonormal_approx_of_essential (h : lam ∈ essSpectrum hA) {δ : ℝ} (hδ : 0 < δ)
    (k : ℕ) : ∃ v : Fin k → A.domain, Orthonormal ℂ (fun i ↦ (v i : H)) ∧
      ∀ i, ‖A (v i) - (lam : ℂ) • (v i : H)‖ < δ := by
  induction k with
  | zero => exact ⟨Fin.elim0, Orthonormal.of_isEmpty _, fun i ↦ i.elim0⟩
  | succ k ih =>
    obtain ⟨v, hv, hd⟩ := ih
    obtain ⟨u, hn, hw, he⟩ := h
    let a (j : ℕ) (i : Fin k) := inner ℂ (v i : H) (u j : H)
    let p (j : ℕ) : A.domain := ∑ i, a j i • v i
    have hp : Tendsto (fun j ↦ (p j : H)) atTop (𝓝 0) := by
      simpa [p] using tendsto_finsetSum Finset.univ
        (fun (i : Fin k) _ ↦ (hw (v i : H)).smul_const (v i : H))
    have hAp : Tendsto (fun j ↦ A (p j)) atTop (𝓝 0) := by
      change Tendsto (fun j ↦ A.toFun (∑ i, a j i • v i)) _ _
      simpa [p, a, map_sum, map_smul] using tendsto_finsetSum Finset.univ
        (fun (i : Fin k) _ ↦ (hw (v i : H)).smul_const (A (v i)))
    let z (j : ℕ) := u j - p j
    have hzn : Tendsto (fun j ↦ ‖(z j : H)‖) atTop (𝓝 1) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun j ↦ ‖(u j : H)‖ - ‖(p j : H)‖)
        (h := fun j ↦ ‖(u j : H)‖ + ‖(p j : H)‖) (by simpa using hn.sub hp.norm)
        (by simpa using hn.add hp.norm)
      · intro j
        exact norm_sub_norm_le _ _
      · intro j
        exact norm_sub_le _ _
    have hze : Tendsto (fun j ↦ ‖A (z j) - (lam : ℂ) • (z j : H)‖) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mp
      have hb := (tendsto_zero_iff_norm_tendsto_zero.mpr he).sub (hAp.sub (hp.const_smul (lam : ℂ)))
      simp only [smul_zero, sub_zero] at hb
      exact hb.congr fun j ↦ by
        dsimp only [z]; rw [LinearPMap.map_sub, Submodule.coe_sub, smul_sub]; abel
    obtain ⟨j, hj, hj'⟩ := ((hzn.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).and
      (hze.eventually (gt_mem_nhds (half_pos hδ)))).exists
    let c : ℂ := ((‖(z j : H)‖⁻¹ : ℝ) : ℂ)
    have hc : ‖c‖ = ‖(z j : H)‖⁻¹ := by simp [c]
    have hz : 0 < ‖(z j : H)‖ := by linarith
    let w := c • z j
    have hwn : ‖(w : H)‖ = 1 := by
      rw [show (w : H) = c • (z j : H) from rfl, norm_smul, hc, inv_mul_cancel₀ hz.ne']
    have hwo (i : Fin k) : inner ℂ (w : H) (v i : H) = 0 := by
      apply inner_eq_zero_symm.mp
      change inner ℂ (v i : H) (c • ((u j : H) - (p j : H))) = 0
      rw [inner_smul_right, inner_sub_right]
      have hproj : inner ℂ (v i : H) (p j : H) = a j i := by
        simpa [p] using hv.inner_right_fintype (a j) i
      rw [hproj, show a j i = inner ℂ (v i : H) (u j : H) from rfl, sub_self, mul_zero]
    refine ⟨Matrix.vecCons w v, ?_, Fin.forall_fin_succ.mpr ⟨?_, hd⟩⟩
    · convert (orthonormal_vecCons_iff.mpr ⟨hwn, hwo, hv⟩) using 1
      funext i; exact Fin.cases rfl (fun _ ↦ rfl) i
    · change ‖A (c • z j) - (lam : ℂ) • (c • (z j : H))‖ < δ
      rw [LinearPMap.map_smul, smul_comm (lam : ℂ) c, ← smul_sub, norm_smul, hc,
        inv_mul_lt_iff₀ hz]
      nlinarith [mul_lt_mul_of_pos_right hj hδ]

end LinearPMap
