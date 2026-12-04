/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import Mathlib.Algebra.Order.Star.Real
import DFT.Scope.Degeneracy
import DFT.Lattice.KohnSham.Representability
import DFT.Lattice.HK.Examples

/-!
# Ensemble-only densities on the two-fermion triangle

The three ground vectors with one zero configuration amplitude give an explicit
ensemble throughout the triangle where every site density exceeds one half.

## Main results

* `triangle_open` gives a neighbourhood of the uniform density in the particle-number plane.
-/

open DFT.Lattice.HK DFT.Lattice.KohnSham

open QM.Finite

namespace DFT.Lattice.Degeneracy

open Matrix Set DFT.Scope
open scoped Matrix

noncomputable section

private lemma symm_tri : H0tri.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Two real spinless fermions in the configuration basis 12, 13, 23. -/
def triangle : Scope ℝ (Fin 3) (Fin 3) :=
  latticeScope H0tri symm_tri occ3

private abbrev F : Matrix (Fin 3) (Fin 3) ℝ := !![1, 1, 0; 1, 0, 1; 0, -1, 1]

private lemma tri_ham : triangle.ham 0 = H0tri := by simp [Scope.ham, triangle, latticeScope]

private lemma tri_lower : (triangle.ham 0 - (3 : ℝ) • 1).PosSemidef := by
  let u : Fin 3 → ℝ := ![1, -1, 1]
  rw [show triangle.ham 0 - (3 : ℝ) • 1 = vecMulVec u (star u) by
    rw [tri_ham]; ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [H0tri, u, vecMulVec, Matrix.one_apply]]
  exact posSemidef_vecMulVec_self_star _

private lemma tri_mix (ρ : Fin 3 → ℝ) (hs : ∑ i, ρ i = 2) (hp : ∀ i, 1 / 2 ≤ ρ i) :
    ∃ Γ, triangle.IsEnsGS 0 Γ ∧ triangle.dens Γ = ρ ∧ triangle.E 0 = 3 := by
  let D := diagonal (fun i => ρ i - 1 / 2)
  let Γ := F * D * Fᴴ
  have hd : D.PosSemidef := PosSemidef.diagonal fun i => sub_nonneg.mpr (hp i)
  have he : triangle.ham 0 * F = (3 : ℝ) • F := by
    rw [tri_ham]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [F, H0tri, mul_apply, Fin.sum_univ_three]
  have hΓ : triangle.ham 0 * Γ = (3 : ℝ) • Γ := by
    simp only [Γ, ← Matrix.mul_assoc, he, Matrix.smul_mul]
  rw [Fin.sum_univ_three] at hs
  have entry (i : Fin 3) : Γ i i = ∑ j, F i j * (ρ j - 1 / 2) * F i j := by
    change ((F * D) * Fᴴ) i i = _
    rw [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [D]
    rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
    rfl
  have ht : Γ.trace = 1 := by
    simp only [trace, diag_apply, entry, Fin.sum_univ_three]
    norm_num [F]
    linarith
  obtain ⟨hE, hgs⟩ := triangle.isEnsGS_of_matrix_certificate tri_lower
    ⟨hd.mul_mul_conjTranspose_same F, ht⟩ hΓ
  refine ⟨Γ, hgs, ?_, hE⟩
  change (latticeScope H0tri _ occ3).dens Γ = ρ
  rw [latticeScope_dens symm_tri Γ]
  funext i
  simp only [ensDens, entry, Fin.sum_univ_three]
  fin_cases i <;> norm_num [F, occ3] <;> linarith

/-- The uniform density has an open neighbourhood in the full two-particle density plane
consisting of ensemble ground-state densities with no pure representative at any potential. -/
theorem triangle_open :
    ∃ ε > 0, ∀ ρ : Fin 3 → ℝ, ∑ i, ρ i = 2 → ‖ρ - (fun _ => 2 / 3)‖ < ε →
      triangle.IsEnsVRep ρ ∧ ¬ triangle.IsPureVRep ρ := by
  let r : Fin 3 → ℝ := fun _ => 2 / 3
  obtain ⟨Γ, hΓ, hρ, hE⟩ := tri_mix r (by norm_num [r]) (by intro i; norm_num [r])
  have noPure : ¬ triangle.IsPureVRep r := by
    rintro ⟨w, ψ, hψ, he⟩
    have hg := triangle.isGS_of_same_ensemble_density hΓ hψ (he.trans hρ.symm)
    have hv := congrFun hg.mulVec_eq 0
    rw [tri_ham, hE] at hv
    simp [H0tri, mulVec, dotProduct, Fin.sum_univ_three] at hv
    change (latticeScope H0tri _ occ3).densPure ψ = r at he
    rw [latticeScope_densPure symm_tri occ3 ψ] at he
    have h0 := congrFun he 0
    have h1 := congrFun he 1
    have h2 := congrFun he 2
    simp [DFT.Lattice.HK.dens, occ3, Fin.sum_univ_three, r] at h0 h1 h2
    have hsq : ψ 0 ^ 2 = ψ 2 ^ 2 := by linarith
    have hlin : ψ 1 = ψ 0 + ψ 2 := by linarith
    rw [hlin] at h0
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h <;> rw [h] at h0 h1 <;> nlinarith
  obtain ⟨δ, hδ, hex⟩ := triangle.exists_ball_not_isPureVRep (v := 0) noPure
  refine ⟨min δ (1 / 6), lt_min hδ (by norm_num), ?_⟩
  intro ρ hs hb
  obtain ⟨Γ', hg, hd, -⟩ := tri_mix ρ hs (fun i => by
    have h := (norm_le_pi_norm (ρ - r) i).trans_lt (lt_min_iff.mp hb).2
    change |ρ i - 2 / 3| < 1 / 6 at h
    linarith [(abs_lt.mp h).1])
  exact ⟨⟨0, Γ', hg, hd⟩, hex ρ ⟨Γ', hg, hd⟩ (lt_min_iff.mp hb).1⟩

end
end DFT.Lattice.Degeneracy
