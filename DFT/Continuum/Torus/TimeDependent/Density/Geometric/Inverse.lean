/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Continuum.Torus.TimeDependent.Density.Geometric.Gap
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# The full geometric inverse and uniform plane-wave bounds

Only the multiplier space is compressed. The product of multiplier and
wavefunction is taken in the full many-body space.

## Main results

* `multiplication` realizes the one-body action as a bounded map from L² to L².
* `Reference.inverse` gives a unique solution with an estimate independent
  of the closed subspace of multipliers.
-/

open ForMathlib QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density.Geometric

open scoped lp InnerProductSpace
open ContinuousLinearMap

noncomputable section

abbrev Fields (D : ℕ) := ℓ²(Mom D, ℂ)
abbrev States (N D : ℕ) := ℓ²(Fin N → Mom D, ℂ)

variable {D N : ℕ} {ψ : Wf N D}

lemma norm_field (W : Fields D) : ‖W‖ ^ 2 = normL2Sq W := by
  simpa [normL2Sq] using lp.norm_rpow_eq_tsum (p := 2) (by norm_num) W

lemma norm_state (x : States N D) : ‖x‖ ^ 2 = normL2SqN x := by
  simpa [normL2SqN] using lp.norm_rpow_eq_tsum (p := 2) (by norm_num) x

lemma field_mem (W : Fields D) : MemL2 W := by
  have h : Memℓp (⇑W) 2 := W.property
  rw [memℓp_gen_iff (by norm_num)] at h
  simpa [MemL2] using h

private lemma smul_field (W : Fn D) (c : ℂ) (ψ : Wf N D) :
    potAct (c • W) ψ = c • potAct W ψ := by
  funext p
  simp only [potAct, Pi.smul_apply, smul_eq_mul, mul_assoc, tsum_mul_left, Finset.mul_sum]

variable [NeZero N]

theorem multiplication (hD : D ≤ 3) (hψ : MemHsN 2 ψ) :
    ∃ T : Fields D →L[ℂ] States N D, ∀ W, ⇑(T W) = potAct W ψ := by
  obtain ⟨C, hC, h⟩ := nx_potAct_L2 (N := N) hD
  have hm (W : Fields D) : Memℓp (potAct W ψ) 2 := by
    rw [memℓp_gen_iff (by norm_num)]
    simpa [MemL2N] using (h W ψ (field_mem W) hψ).1
  let L : Fields D →ₗ[ℂ] States N D := {
    toFun := fun W => ⟨_, hm W⟩
    map_add' := by
      intro W U
      have he := ne_potAct_sub_left (field_mem (W + U)) (field_mem U) hψ.memL2N
      rw [show (⇑(W + U) : Fn D) - ⇑U = ⇑W by
        change ⇑(W + U - U) = _
        rw [add_sub_cancel_right]] at he
      exact Subtype.ext (sub_eq_iff_eq_add'.mp he.symm |>.trans (add_comm _ _))
    map_smul' := fun c W => Subtype.ext (smul_field W c ψ) }
  have hb (W : Fields D) : ‖L W‖ ≤ √(C * normHsSqN 2 ψ) * ‖W‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hC (ne_normHsSqN_nonneg _ _)),
      norm_state, norm_field, mul_right_comm]
    exact (h W ψ (field_mem W) hψ).2
  exact ⟨L.mkContinuous _ hb, fun _ => rfl⟩

/-- The Galerkin equation with an ambient right-hand side. -/
def Solves (T : Fields D →L[ℂ] States N D) (M : Submodule ℂ (Fields D))
    (b : Fields D) (W : M) : Prop :=
  ∀ U : M, ⟪T (U : Fields D), T (W : Fields D)⟫_ℂ = ⟪(U : Fields D), b⟫_ℂ

omit [NeZero N] in
lemma estimate {T : Fields D →L[ℂ] States N D} {g : ℝ} (hg : 0 < g)
    (ht : ∀ U, g / 4 * ‖U‖ ^ 2 ≤ ‖T U‖ ^ 2)
    {M : Submodule ℂ (Fields D)} {b : Fields D} {W : M} (h : Solves T M b W) :
    ‖W‖ ≤ 4 / g * ‖b‖ := by
  by_cases hw : W = 0
  · rw [hw, norm_zero]
    positivity
  have he := (ht W).trans (show ‖T (W : Fields D)‖ ^ 2 ≤ ‖W‖ * ‖b‖ by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), h W]
    exact re_inner_le_norm _ _)
  change g / 4 * ‖W‖ ^ 2 ≤ _ at he
  rw [div_mul_eq_mul_div, le_div_iff₀ hg]
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hw)
  linarith

omit [NeZero N] in
lemma variational {T : Fields D →L[ℂ] States N D} {g : ℝ} (hg : 0 < g)
    (ht : ∀ U, g / 4 * ‖U‖ ^ 2 ≤ ‖T U‖ ^ 2)
    (M : Submodule ℂ (Fields D)) [CompleteSpace M] (b : Fields D) :
    ∃! W : M, Solves T M b W := by
  let A := T.comp M.subtypeL
  let G := (adjoint A).comp A
  have spec (U W : M) : ⟪U, G W⟫_ℂ = ⟪T (U : Fields D), T (W : Fields D)⟫_ℂ :=
    adjoint_inner_right A U (A W)
  have bound (W : M) : ‖W‖ ≤ 4 / g * ‖G W‖ := by
    apply estimate hg ht (M := M) (b := (G W : Fields D))
    exact fun U => (spec U W).symm
  have hanti : AntilipschitzWith (4 / g).toNNReal G := by
    apply G.antilipschitz_of_bound
    rw [Real.coe_toNNReal _ (by positivity)]
    exact bound
  have hcl : IsClosed (G.range : Set M) := hanti.isClosed_range G.uniformContinuous
  have horth : G.rangeᗮᗮ = G.range :=
    G.range.orthogonal_orthogonal_eq_closure.trans hcl.submodule_topologicalClosure_eq
  have hr : G.range = ⊤ := by
    rw [← horth, Submodule.eq_top_iff']
    intro U W hW
    have hz : ⟪G W, W⟫_ℂ = 0 := hW _ ⟨W, rfl⟩
    have h0 : ⟪T (W : Fields D), T (W : Fields D)⟫_ℂ = 0 := by
      rw [← spec, ← inner_conj_symm, hz, map_zero]
    have hn := ht (W : Fields D)
    rw [inner_self_eq_zero.mp h0, norm_zero] at hn
    have hw : W = 0 := by
      by_contra hw
      have hh : 0 < g / 4 * ‖W‖ ^ 2 := by
        have := norm_pos_iff.mpr hw
        positivity
      exact (not_lt.mpr hn) (by simpa using hh)
    rw [hw, inner_zero_left]
  have iff (W : M) : Solves T M b W ↔ G W = adjoint M.subtypeL b := by
    constructor
    · intro h
      exact ext_inner_left ℂ fun U => by rw [spec, h U, adjoint_inner_right]; rfl
    · intro he U
      rw [← spec, he, adjoint_inner_right]
      rfl
  obtain ⟨W, he⟩ := (show adjoint M.subtypeL b ∈ G.range by rw [hr]; trivial)
  exact ⟨W, (iff W).mpr he, fun U hu => hanti.injective (((iff U).mp hu).trans he.symm)⟩

/-- A common inverse bound for the full system and all closed compressions. -/
theorem Reference.inverse (r : Reference ψ) (hD : D ≤ 3) :
    ∃ δ > 0, ∀ Φ : Wf N D, MemHsN 2 Φ → normHsSqN 2 (Φ - ψ) ≤ δ →
      ∃ T : Fields D →L[ℂ] States N D, (∀ W, ⇑(T W) = potAct W Φ) ∧
        (∀ W, r.lower / 4 * ‖W‖ ^ 2 ≤ ‖T W‖ ^ 2) ∧
        ∀ (M : Submodule ℂ (Fields D)), IsClosed (M : Set (Fields D)) →
          ∀ b : Fields D, (∃! W : M, Solves T M b W) ∧
            ∀ W : M, Solves T M b W → ‖W‖ ≤ 4 / r.lower * ‖b‖ := by
  obtain ⟨δ, hδ, h⟩ := r.nearby hD
  refine ⟨δ, hδ, ?_⟩
  intro Φ hΦ hnear
  obtain ⟨T, he⟩ := multiplication hD hΦ
  have ht (U : Fields D) : r.lower / 4 * ‖U‖ ^ 2 ≤ ‖T U‖ ^ 2 := by
    rw [norm_field, norm_state, he]
    exact h Φ hΦ hnear U (field_mem U)
  refine ⟨T, he, ht, ?_⟩
  intro M hm b
  have : CompleteSpace M := hm.completeSpace_coe
  exact ⟨variational r.positive ht M b, fun _ hw => estimate r.positive ht hw⟩

end

end DFT.Continuum.Torus.TimeDependent.Density.Geometric
