/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.ManyBody.Bose.Cutoff

/-!
# Equality in the diagonal boson energy bound

## Main results

* `shifted_zero_iff` characterizes all zero-energy states of the shifted form.
* `bare_minimum_iff` transfers this characterization to summable shifts.
-/

noncomputable section

namespace QM.ManyBody.BoseMode.Squeezing

open Filter Topology Real

variable {ι : Type} {t E Δ L : ι → ℝ} {ψ : Config ι → ℂ}

/-- Add each mode's energy loss before summing over modes. -/
def ShiftedEnergy (E Δ L : ι → ℝ) (ψ : Config ι → ℂ) (e : ℝ) : Prop :=
  UnitState ψ ∧ ∃ f : ι → ℝ, (∀ i, ModeEnergy (E i) (Δ i) ψ i (f i)) ∧
    HasSum (fun i ↦ f i + L i) e

private lemma term_zero {f : ι → ℝ} (hf : HasSum f 0) (hn : ∀ i, 0 ≤ f i) (i) :
    f i = 0 :=
  (hf.summable.le_tsum i (fun j _ ↦ hn j) |>.trans_eq hf.tsum_eq).antisymm (hn i)

variable (h : ∀ i, Square (E i) (Δ i) (t i) (L i)) (ht : ∀ i, 0 ≤ t i)

include h ht

theorem shifted_nonneg {e : ℝ} (he : ShiftedEnergy E Δ L ψ e) : 0 ≤ e := by
  obtain ⟨hu, f, hf, hs⟩ := he
  exact hs.nonneg fun i ↦ by linarith [(h i).lower (ht i) hu (hf i)]

private lemma fibre_zero {i : ι} (hu : UnitState ψ) (he : ModeEnergy (E i) (Δ i) ψ i (-L i))
    (m : Fibre i) : ∃ x z : Ladder,
      (∀ n, x n = ψ (splitMode i (m, n))) ∧ Actions x ((t i : ℂ) • z) z := by
  obtain ⟨f, hf, ha⟩ := he
  have hh := hf.add ((hu.mass_sum i).mul_left (L i))
  rw [mul_one, neg_add_cancel] at hh
  obtain ⟨A, hA, hE, hΔ, hL⟩ := h i
  have hz (q : Fibre i) : 0 ≤ f q + L i * mass ψ i q := by
    obtain ⟨x, y, z, hx, hb, hc⟩ := ha q
    rw [hc, mass_eq hx, hE, hΔ, hL, complete_square hb A (ht i)]
    linarith [mul_nonneg hA.le (sq_nonneg ‖y - (t i : ℂ) • z‖)]
  have heq : f m + L i * mass ψ i m = 0 := term_zero hh hz m
  obtain ⟨x, y, z, hx, hb, hc⟩ := ha m
  rw [hc, mass_eq hx, hE, hΔ, hL, complete_square hb A (ht i)] at heq
  have hy : A * ‖y - (t i : ℂ) • z‖ ^ 2 = 0 := by linarith
  have hy' := sub_eq_zero.mp (norm_eq_zero.mp
    (sq_eq_zero_iff.mp ((mul_eq_zero.mp hy).resolve_left hA.ne')))
  exact ⟨x, z, hx, hy' ▸ hb⟩

theorem shifted_zero_iff : ShiftedEnergy E Δ L ψ 0 ↔ Vacuum t ψ := by
  constructor
  · rintro ⟨hu, f, hf, hs⟩
    refine ⟨fun i m hm ↦ ?_, hu⟩
    have hz := term_zero hs (fun j ↦ by
      linarith [(h j).lower (ht j) hu (hf j)]) i
    have hi : f i = -L i := eq_neg_of_add_eq_zero_left hz
    exact fibre_zero h ht hu (hi ▸ hf i) ⟨m, hm⟩
  · intro hv
    refine ⟨hv.2, fun i ↦ -L i, fun i ↦ (h i).attain (ht i) hv, ?_⟩
    simp

theorem bare_minimum_iff (hs : Summable L) :
    BareEnergy E Δ ψ (-(∑' i, L i)) ↔ Vacuum t ψ := by
  refine ⟨fun he ↦ (shifted_zero_iff h ht).mp ?_, fun hv ↦ (hv.minimum h ht hs).1⟩
  obtain ⟨hu, f, hf, ha⟩ := he
  have hb := ha.add hs.hasSum
  rw [neg_add_cancel] at hb
  exact ⟨hu, f, hf, hb⟩

end QM.ManyBody.BoseMode.Squeezing
