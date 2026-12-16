/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.Bose.Pairing.Criterion

/-!
# Ultraviolet power counting on the integer lattice

## Main results

* `power_iff` proves the exact dimension threshold for the massive dispersion.
  Large disjoint cubes also handle the borderline exponent.
-/

noncomputable section

namespace DFT.Continuum.Torus.Bose.Pairing

open ForMathlib QM.ManyBody.BoseMode.Squeezing Filter Topology Real

variable {D : ℕ} {c g κ δ : ℝ}

open Box

private lemma cube_bound (hc : 0 < c) (hg : 0 < g) {N : ℕ} (hN : 1 ≤ (N : ℝ))
    (p : Fin D → Fin N) :
    energy c g (fun i ↦ (N : ℤ) + (p i : ℕ)) ≤
      (g + c * (2 * π) ^ 2 * D * 4) * (N : ℝ) ^ 2 := by
  have hb : ∑ i, (((N : ℤ) + (p i : ℕ) : ℤ) : ℝ) ^ 2 ≤ D * (2 * (N : ℝ)) ^ 2 := by
    refine le_trans (Finset.sum_le_sum (g := fun _ ↦ (2 * (N : ℝ)) ^ 2) fun i _ ↦ ?_) ?_
    · push_cast
      have hi : ((p i).val : ℝ) < N := by exact_mod_cast (p i).isLt
      gcongr
      linarith
    · simp
  unfold energy kSq
  refine (add_le_add (show g ≤ g * (N : ℝ) ^ 2 from
    le_mul_of_one_le_right hg.le (one_le_pow₀ hN)) (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hb (sq_nonneg _)) hc.le)).trans_eq ?_
  ring

private lemma divergent {s : ℕ} (hD : 2 * s ≤ D) (hs : 0 < s) (hc : 0 < c) (hg : 0 < g)
    (hd : 0 < δ) : ¬ Summable fun p : Mom D ↦ δ ^ 2 / energy c g p ^ s := by
  intro h
  let C := g + c * (2 * π) ^ 2 * D * 4
  have hp : 0 < C := by unfold C; positivity
  obtain ⟨S, hS⟩ := summable_iff_vanishing_norm.mp h (δ ^ 2 / C ^ s) (by positivity)
  let a : Fin D := ⟨0, by omega⟩
  let N := S.sup (fun p ↦ (p a).toNat) + 1
  have hN : 1 ≤ (N : ℝ) := by exact_mod_cast Nat.succ_pos _
  let f := fun p : Fin D → Fin N ↦ (fun i ↦ (N : ℤ) + (p i : ℕ) : Mom D)
  have hi : Function.Injective f := by
    intro p q he
    funext j
    have := congrFun he j
    simp only [f, add_right_inj, Int.natCast_inj] at this
    exact Fin.ext this
  have hdj : Disjoint (Finset.univ.image f) S := by
    refine Finset.disjoint_left.mpr fun p hp hmem ↦ ?_
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hp
    have he := Finset.le_sup (f := fun p ↦ (p a).toNat) hmem
    change ((N : ℤ) + (q a : ℕ)).toNat ≤ _ at he
    have hn : N ≤ ((N : ℤ) + (q a : ℕ)).toNat := by omega
    exact Nat.not_succ_le_self _ (hn.trans he)
  apply (not_le_of_gt (hS _ hdj))
  refine le_trans ?_ (le_abs_self _)
  rw [Finset.sum_image hi.injOn]
  let b := δ ^ 2 / (C * (N : ℝ) ^ 2) ^ s
  refine le_trans ?_ (Finset.sum_le_sum (f := fun _ ↦ b) fun p _ ↦
    div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos (energy_pos hc hg (f p)) s)
      (pow_le_pow_left₀ (energy_pos hc hg (f p)).le (cube_bound hc hg hN p) s))
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hN hD)
    (show 0 ≤ b by unfold b; positivity))
  have hn : 0 < (N : ℝ) := by linarith
  unfold b
  rw [pow_mul, mul_pow]
  exact le_of_eq (by field_simp)

theorem power_iff {s : ℕ} (hs : 0 < s) (hc : 0 < c) (hg : 0 < g) (hd : 0 < δ) :
    (Summable fun p : Mom D ↦ δ ^ 2 / energy c g p ^ s) ↔ D < 2 * s := by
  refine ⟨fun h ↦ lt_of_not_ge fun hn ↦ divergent hn hs hc hg hd h, fun hD ↦ ?_⟩
  have h : Summable fun p : Mom D ↦ ((1 + kSq p) ^ s)⁻¹ := by
    simpa only [Real.rpow_neg_natCast, zpow_neg, zpow_natCast] using
      summable_bracket_rpow_neg (D := D) (σ := s) (by exact_mod_cast hD)
  have hm := lt_min hc hg
  refine (h.mul_left (δ ^ 2 / min c g ^ s)).of_nonneg_of_le
    (fun p ↦ div_nonneg (sq_nonneg _) (pow_pos (energy_pos hc hg p) s).le) fun p ↦ ?_
  have hp := kSq_nonneg p
  have he : min c g * (1 + kSq p) ≤ energy c g p := by
    rw [mul_add, mul_one]
    exact add_le_add (min_le_right _ _) (mul_le_mul_of_nonneg_right (min_le_left _ _) hp)
  rw [← div_eq_mul_inv, div_div, ← mul_pow]
  gcongr

end DFT.Continuum.Torus.Bose.Pairing
