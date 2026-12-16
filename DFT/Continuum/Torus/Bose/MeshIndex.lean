/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.Bose.MeshCompact

/-!
# Comparing numbers of levels by negative directions

## Main results

* `FormIndex.card_le` compares the dimensions of negative spaces.
* `index_stability` transfers an index across a converging sequence of
  potentials if the limiting index is constant across the cutoff.
-/

noncomputable section

namespace DFT.Continuum.Torus.Bose

open MeasureTheory Set ForMathlib SturmLiouville DFT.Continuum.Line.GroundState
open DFT.Continuum.Torus.GroundState DFT.Lattice.Bridge.BoseLattice QM.ManyBody.Torus.Ring

variable {M : ℕ} [NeZero M] {β : ℝ}

open Filter Topology

/-- A negative diagonal family and a matching number of linear constraints
on whose common kernel the form is nonnegative. -/
structure FormIndex (w : RingDual) (ι : Type) [DecidableEq ι] : Prop where
  lower : ∃ (f : ι → periodicSpace) (d : ι → ℝ), (∀ i, d i < 0) ∧
    ∀ i j, orbitalForm w (f i) (f j) = if i = j then d i else 0
  upper : ∃ T : periodicSpace →ₗ[ℝ] (ι → ℝ), ∀ g, T g = 0 → 0 ≤ orbitalForm w g g

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {w v : RingDual}

lemma FormIndex.card_le (hw : FormIndex w ι) (hv : FormIndex v κ)
    (imp : ∀ f, orbitalForm w f f < 0 → orbitalForm v f f < 0) :
    Fintype.card ι ≤ Fintype.card κ := by
  obtain ⟨f, d, neg, diag⟩ := hw.lower
  obtain ⟨T, up⟩ := hv.upper
  let F := Fintype.linearCombination ℝ f
  have hn (a) (ha : a ≠ 0) : orbitalForm w (F a) (F a) < 0 := by
    have eq : orbitalForm w (F a) (F a) = ∑ i, a i * (a i * d i) := by
      simp only [F, Fintype.linearCombination_apply, map_sum, map_smul, sum_apply,
        smul_apply, smul_eq_mul, diag, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true]
    rw [eq]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
    refine Finset.sum_neg' (fun j _ ↦ ?_) ⟨i, Finset.mem_univ _, ?_⟩
    · rw [← mul_assoc, ← sq]
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (neg j).le
    · rw [← mul_assoc, ← sq]
      exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hi) (neg i)
  have hi : Function.Injective (T.comp F) := by
    apply LinearMap.ker_eq_bot.mp
    refine LinearMap.ker_eq_bot'.mpr fun a ha ↦ by_contra fun h ↦ ?_
    exact (imp _ (hn a h)).not_ge (up _ ha)
  simpa only [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective hi

private lemma perturb {ε : ℝ} (he : 0 < ε) {a : ℕ → RingDual}
    (ha : Tendsto a atTop (𝓝 w)) :
    ∀ᶠ j in atTop, ∀ f : periodicSpace,
      (orbitalForm (w + ε • ringIntegral) f f < 0 → orbitalForm (a j) f f < 0) ∧
      (orbitalForm (a j) f f < 0 → orbitalForm (w - ε • ringIntegral) f f < 0) := by
  obtain ⟨b, hb⟩ := ring_coercive w
  obtain ⟨t, ht, hu⟩ := exists_between (by positivity : 0 < min (1 / 2) (ε / 2 / (|b| + 1)))
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hu
  have ht' : t * b ≤ ε / 2 := by
    have H := (lt_div_iff₀ (by positivity : 0 < |b| + 1)).mp h₂
    linarith [mul_le_mul_of_nonneg_left (le_abs_self b) ht.le]
  have small := ((tendsto_iff_norm_sub_tendsto_zero (E := RingDual)).mp ha).mul_const
    (1 + 2 * ‖evE‖)
  rw [zero_mul] at small
  filter_upwards [small.eventually (gt_mem_nhds (by positivity : 0 < t * (2 / 5)))] with j hj
  intro f
  have bound := (product_bound (a j - w) f f).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hj.le (norm_nonneg _)) (norm_nonneg _))
  have bnd : |orbitalForm (a j) f f - orbitalForm w f f| ≤
      t * orbitalForm w f f + ε / 2 * ‖JE f.val‖ ^ 2 := by
    rw [show orbitalForm (a j) f f - orbitalForm w f f =
      (a j - w) (periodicProduct f f) by simp [orbitalForm_apply]]
    refine bound.trans ?_
    linarith only [mul_le_mul_of_nonneg_left (hb f) ht.le,
      mul_le_mul_of_nonneg_right ht' (sq_nonneg ‖JE f.val‖)]
  have lo : orbitalForm (w + ε • ringIntegral) f f =
      orbitalForm w f f + ε * ‖JE f.val‖ ^ 2 := by
    simp [orbitalForm_apply, integral_periodicProduct, add_assoc]
  have hi : orbitalForm (w - ε • ringIntegral) f f =
      orbitalForm w f f - ε * ‖JE f.val‖ ^ 2 := by
    simp [orbitalForm_apply, integral_periodicProduct, ← add_sub_assoc]
  rw [lo, hi]
  obtain ⟨bl, bu⟩ := abs_le.mp bnd
  have hn := mul_nonneg he.le (sq_nonneg ‖JE f.val‖)
  constructor
  · intro h
    linarith [mul_nonpos_of_nonneg_of_nonpos ht.le (by linarith : orbitalForm w f f ≤ 0)]
  · intro h
    by_contra! h'
    linarith [mul_le_mul_of_nonneg_right h₁.le (hn.trans (sub_nonneg.mp h'))]

theorem index_stability {ε : ℝ} (he : 0 < ε) {a : ℕ → RingDual}
    (ha : Tendsto a atTop (𝓝 w)) (low : FormIndex (w + ε • ringIntegral) ι)
    (high : FormIndex (w - ε • ringIntegral) ι) :
    ∀ᶠ j in atTop, ∀ (σ : Type) [Fintype σ] [DecidableEq σ], FormIndex (a j) σ →
      Fintype.card σ = Fintype.card ι := by
  filter_upwards [perturb he ha] with j hj
  intro σ _ _ h
  exact le_antisymm (h.card_le high fun f ↦ (hj f).2) (low.card_le h fun f ↦ (hj f).1)

end DFT.Continuum.Torus.Bose
