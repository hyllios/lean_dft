/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.Schrodinger.Kato.DensityCusp
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The one-electron density is the marginal of `|ψ̃|²`

The map `(r, y) ↦ embedPos i r y` is a linear isometry `ℝ³ × ℝ^{3N-3} ≃ ℝ^{3N}`
(`embedEquiv`), hence volume preserving. By Fubini the density `oneDensity` is the marginal of
`|ψ̃|²`. For bounded measurable `g`, `∫ g ρ = Σ_i ∫ g(x_i) |ψ̃(x)|² dx`, and in particular
`∫ ρ = N ∫ |ψ̃|²` (blueprint `lem:one-density-marginal`).

## Main results

* `embedEquiv`, `measurePreserving_embedPos`.
* `integral_comp_embedPos`: `∫ f = ∫_r ∫_y f(r, y)`.
* `integral_mul_oneDensity`, `integral_oneDensity`.
-/

open QuantumMechanics QuantumMechanics.SpaceDQuantumSystem

open MeasureTheory Set Filter Topology

namespace QM.Schrodinger.Kato

variable {N : ℕ}

lemma otherProj_embedPos (i : Fin N) (r : R3) (y : OtherSpace i) :
    otherProj i (embedPos i r y) = y := by
  ext a
  simp only [otherProj, embedPos, inner_add_right, inner_basis_posAdj, inner_basis_otherAdj]
  rw [dite_eq_left_of_eq_true (eq_true a.2),
    Finset.sum_eq_zero fun α _ => ite_eq_right_iff.mpr fun h => absurd h (a.2 α), zero_add]
  rfl

lemma embedPos_pos_otherProj (i : Fin N) (x : Space (N * 3)) :
    embedPos i (pos i x) (otherProj i x) = x := by
  refine InnerProductSpace.ext_inner_left_basis Space.basis.toBasis fun b => ?_
  simp only [OrthonormalBasis.coe_toBasis, embedPos]
  rw [inner_add_right, inner_basis_posAdj, inner_basis_otherAdj]
  by_cases h : ∀ α, b ≠ idx i α
  · rw [dite_eq_left_of_eq_true (eq_true h),
      Finset.sum_eq_zero fun α _ => ite_eq_right_iff.mpr fun he => absurd he (h α),
      zero_add]
    rfl
  · push Not at h
    obtain ⟨α, rfl⟩ := h
    rw [dite_eq_right_iff.mpr fun h' => absurd rfl (h' α), add_zero, Finset.sum_eq_single α]
    · simp [pos, coord]
    · intro β _ hβ
      exact ite_eq_right_iff.mpr fun he => absurd (idx_eq_idx.mp he).2 (Ne.symm hβ)
    · simp

lemma inner_posAdj_otherAdj (i : Fin N) (r : R3) (y : OtherSpace i) :
    inner ℝ (posAdj i r) (otherAdj i y) = 0 := by
  simp only [posAdj, sum_inner, inner_smul_left, inner_basis_otherAdj, RCLike.conj_to_real]
  refine Finset.sum_eq_zero fun α _ => ?_
  rw [dite_eq_right_iff.mpr fun h => absurd rfl (h α), mul_zero]

lemma norm_otherAdj_sq (i : Fin N) (y : OtherSpace i) : ‖otherAdj i y‖ ^ 2 = ‖y‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq]
  nth_rewrite 1 [otherAdj]
  rw [sum_inner]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [inner_smul_left, inner_basis_otherAdj, dite_eq_left_of_eq_true (eq_true a.2),
    Real.norm_eq_abs, sq_abs,
    RCLike.conj_to_real, sq]
  rfl

lemma norm_embedPos_sq (i : Fin N) (r : R3) (y : OtherSpace i) :
    ‖embedPos i r y‖ ^ 2 = ‖r‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [embedPos, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
    inner_posAdj_otherAdj, real_inner_comm (posAdj i r) (otherAdj i y), inner_posAdj_otherAdj,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, norm_posAdj, norm_otherAdj_sq]
  ring

lemma embedPos_add (i : Fin N) (r r' : R3) (y y' : OtherSpace i) :
    embedPos i (r + r') (y + y') = embedPos i r y + embedPos i r' y' := by
  simp only [embedPos, posAdj, otherAdj, PiLp.add_apply, add_smul, Finset.sum_add_distrib]
  abel

lemma embedPos_smul (i : Fin N) (c : ℝ) (r : R3) (y : OtherSpace i) :
    embedPos i (c • r) (c • y) = c • embedPos i r y := by
  simp only [embedPos, posAdj, otherAdj, PiLp.smul_apply, smul_eq_mul, mul_smul,
    ← Finset.smul_sum, smul_add]

/-- **Splitting off electron `i`** as a linear isometry `ℝ³ × ℝ^{3N-3} ≃ ℝ^{3N}`. -/
noncomputable def embedEquiv (i : Fin N) : WithLp 2 (R3 × OtherSpace i) ≃ₗᵢ[ℝ] Space (N * 3) where
  toFun p := embedPos i (WithLp.ofLp p).1 (WithLp.ofLp p).2
  invFun x := WithLp.toLp 2 (pos i x, otherProj i x)
  map_add' p q := by simpa using embedPos_add i _ _ _ _
  map_smul' c p := by simpa using embedPos_smul i c _ _
  left_inv p := by simp only [pos_embedPos_self, otherProj_embedPos]
  right_inv x := by simp [embedPos_pos_otherProj]
  norm_map' p := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
    exact norm_embedPos_sq i _ _

/-- **`(r, y) ↦ embedPos i r y` preserves volume.** -/
theorem measurePreserving_embedPos (i : Fin N) :
    MeasurePreserving (fun p : R3 × OtherSpace i => embedPos i p.1 p.2) := by
  have h := (embedEquiv i).measurePreserving.comp (WithLp.volume_preserving_toLp R3 (OtherSpace i))
  exact h

/-- **Fubini in the electron `i` coordinates**: `∫ f = ∫_r ∫_y f(r, y)`. -/
theorem integral_comp_embedPos (i : Fin N) {f : Space (N * 3) → ℝ} (hf : Integrable f) :
    ∫ x, f x = ∫ r : R3, ∫ y : OtherSpace i, f (embedPos i r y) := by
  have hmp := measurePreserving_embedPos i
  have hemb : MeasurableEmbedding fun p : R3 × OtherSpace i => embedPos i p.1 p.2 :=
    ((embedEquiv i).toHomeomorph.toMeasurableEquiv.measurableEmbedding.comp
      (MeasurableEquiv.toLp 2 (R3 × OtherSpace i)).measurableEmbedding)
  rw [← hmp.integral_comp hemb]
  exact integral_prod _ ((hmp.integrable_comp_emb hemb).mpr hf)

/-- Weighted marginal identity for any weight integrable against each electron's
configuration-space probability. Includes absolute integrability of the density pairing. -/
theorem oneDensity_pairing_of_integrable {ψt : Space (N * 3) → ℂ} {g : R3 → ℝ}
    (hint : ∀ i : Fin N, Integrable fun x => g (pos i x) * ‖ψt x‖ ^ 2) :
    Integrable (fun r => g r * oneDensity ψt r) ∧
      ∫ r, g r * oneDensity ψt r = ∑ i, ∫ x, g (pos i x) * ‖ψt x‖ ^ 2 := by
  have hsplit : ∀ i : Fin N, ∫ x, g (pos i x) * ‖ψt x‖ ^ 2 =
      ∫ r, g r * ∫ y : OtherSpace i, ‖ψt (embedPos i r y)‖ ^ 2 := fun i => by
    rw [integral_comp_embedPos i (hint i)]
    refine integral_congr_ae (ae_of_all _ fun r => ?_)
    simp only [pos_embedPos_self]
    exact integral_const_mul _ _
  have hfib : ∀ i : Fin N, Integrable fun r => g r * ∫ y : OtherSpace i,
      ‖ψt (embedPos i r y)‖ ^ 2 := fun i => by
    have h := ((measurePreserving_embedPos i).integrable_comp_emb
      ((embedEquiv i).toHomeomorph.toMeasurableEquiv.measurableEmbedding.comp
        (MeasurableEquiv.toLp 2 (R3 × OtherSpace i)).measurableEmbedding)).mpr (hint i)
    refine h.integral_prod_left.congr (ae_of_all _ fun r => ?_)
    simp only [Function.comp_apply, pos_embedPos_self]
    exact integral_const_mul _ _
  constructor
  · simpa only [oneDensity, Finset.mul_sum] using
      integrable_finsetSum Finset.univ (fun i _ => hfib i)
  · simp_rw [hsplit, oneDensity, Finset.mul_sum]
    exact integral_finsetSum _ fun i _ => hfib i

/-- **The density is the marginal of `|ψ̃|²`** (blueprint `lem:one-density-marginal`). For
`|ψ̃|²` integrable and `g` bounded and measurable, `∫ g ρ = Σ_i ∫ g(x_i) |ψ̃(x)|² dx`. -/
theorem integral_mul_oneDensity {ψt : Space (N * 3) → ℂ}
    (hψ : Integrable fun x => ‖ψt x‖ ^ 2) {g : R3 → ℝ} (hgm : Measurable g) {M : ℝ}
    (hgM : ∀ r, |g r| ≤ M) :
    ∫ r, g r * oneDensity ψt r = ∑ i, ∫ x, g (pos i x) * ‖ψt x‖ ^ 2 := by
  have hint : ∀ i : Fin N, Integrable fun x => g (pos i x) * ‖ψt x‖ ^ 2 := fun i =>
    hψ.bdd_mul (c := M) ((hgm.comp (contDiff_pos i).continuous.measurable).aestronglyMeasurable)
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hgM _)
  exact (oneDensity_pairing_of_integrable hint).2

/-- **`∫ ρ = N ∫ |ψ̃|²`.** -/
theorem integral_oneDensity {ψt : Space (N * 3) → ℂ} (hψ : Integrable fun x => ‖ψt x‖ ^ 2) :
    ∫ r, oneDensity ψt r = N * ∫ x, ‖ψt x‖ ^ 2 := by
  have h := integral_mul_oneDensity hψ (g := fun _ => 1) measurable_const (M := 1)
    (fun _ => by simp)
  simp only [one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  exact h

end QM.Schrodinger.Kato
