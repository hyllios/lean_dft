/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.Bose.BoxUniform
import QM.ManyBody.Bose.VacuumLimit

/-!
# Stable diagonal bosonic pairing on a periodic box

Use one real standing wave per index (a sine and a cosine for each
nonzero opposite pair). Even multipliers give translation-invariant data.

## Main results

* `Stable.square` completes the normal-ordered pair form.
* `Stable.gap` bounds all mode frequencies away from zero.
* `Stable.bounds` compares the occupation and vacuum energy shift
  with the two ultraviolet weights.
-/

noncomputable section

namespace DFT.Continuum.Torus.Bose.Pairing

open ForMathlib QM.ManyBody.BoseMode.Squeezing Filter Topology Real

variable {D : ℕ} {c g κ δ : ℝ}

open Box

def freq (E a : ℝ) := √(E ^ 2 - a ^ 2)

def ratio (E a : ℝ) := a / (E + freq E a)

def shift (E a : ℝ) := (E + freq E a) / 2 * ratio E a ^ 2

def number (E a : ℝ) := occupation (ratio E a)

/-- Uniform subcriticality in every oscillator. -/
structure Stable (c g κ : ℝ) (Δ : Mom D → ℝ) : Prop where
  kinetic : 0 < c
  gap_pos : 0 < g
  small : κ < 1
  nonneg : ∀ p, 0 ≤ Δ p
  upper : ∀ p, Δ p ≤ κ * energy c g p

variable {Δ : Mom D → ℝ} (h : Stable c g κ Δ)

namespace Stable

include h

lemma pos (p : Mom D) : 0 < energy c g p := energy_pos h.kinetic h.gap_pos p

lemma lt (p) : Δ p < energy c g p :=
  (h.upper p).trans_lt (mul_lt_of_lt_one_left (h.pos p) h.small)

lemma k_nonneg : 0 ≤ κ :=
  nonneg_of_mul_nonneg_left ((h.nonneg 0).trans (h.upper 0)) (h.pos 0)

lemma gap (p) : 0 < (1 - κ) * g ∧ (1 - κ) * g ≤ freq (energy c g p) (Δ p) ∧
    freq (energy c g p) (Δ p) ≤ energy c g p := by
  have he := h.pos p
  have ha := h.nonneg p
  have hb := h.lt p
  have hk := sub_pos.mpr h.small
  refine ⟨mul_pos hk h.gap_pos, ?_, ?_⟩
  · refine (mul_le_mul_of_nonneg_left (energy_ge h.kinetic g p) hk.le).trans ?_
    have hl : (1 - κ) * energy c g p ≤ energy c g p - Δ p := by linarith [h.upper p]
    exact hl.trans (le_sqrt_of_sq_le (by nlinarith [mul_nonneg ha (sub_nonneg.mpr hb.le)]))
  · exact sqrt_le_iff.mpr ⟨he.le, sub_le_self _ (sq_nonneg _)⟩

lemma ratio_nonneg (p) : 0 ≤ ratio (energy c g p) (Δ p) :=
  div_nonneg (h.nonneg p) (add_nonneg (h.pos p).le (sqrt_nonneg _))

lemma ratio_le (p) : ratio (energy c g p) (Δ p) ≤ κ :=
  (div_le_iff₀ (add_pos_of_pos_of_nonneg (h.pos p) (sqrt_nonneg _))).mpr
    ((h.upper p).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (sqrt_nonneg _)) h.k_nonneg))

lemma shift_eq (p) : shift (energy c g p) (Δ p) =
    (energy c g p - freq (energy c g p) (Δ p)) / 2 := by
  have hω : freq (energy c g p) (Δ p) ^ 2 = energy c g p ^ 2 - Δ p ^ 2 :=
    sq_sqrt (sub_nonneg.mpr (pow_le_pow_left₀ (h.nonneg p) (h.lt p).le 2))
  have hd := add_pos_of_pos_of_nonneg (h.pos p)
    (show 0 ≤ freq (energy c g p) (Δ p) from sqrt_nonneg _)
  unfold shift ratio
  field_simp
  nlinarith

theorem square (p) : Square (energy c g p) (Δ p) (ratio (energy c g p) (Δ p))
    (shift (energy c g p) (Δ p)) := by
  have hd := add_pos_of_pos_of_nonneg (h.pos p) (show 0 ≤ freq (energy c g p) (Δ p) from
    sqrt_nonneg _)
  refine ⟨_, half_pos hd, ?_, ?_, rfl⟩
  · rw [mul_add, mul_one, ← shift, h.shift_eq]
    ring
  · unfold ratio
    field_simp


lemma margin : 0 < 1 - κ ^ 2 := by nlinarith [h.k_nonneg, h.small]

lemma ratio_sq (p) : (Δ p ^ 2 / energy c g p ^ 2) / 4 ≤ ratio (energy c g p) (Δ p) ^ 2 ∧
    ratio (energy c g p) (Δ p) ^ 2 ≤ Δ p ^ 2 / energy c g p ^ 2 := by
  have he := h.pos p
  have hw := (h.gap p).1.trans_le (h.gap p).2.1
  unfold ratio
  rw [div_pow]
  constructor
  · rw [div_div]
    gcongr
    nlinarith [(h.gap p).2.2, pow_le_pow_left₀ hw.le (h.gap p).2.2 2,
      mul_le_mul_of_nonneg_left (h.gap p).2.2 he.le]
  · gcongr
    exact le_add_of_nonneg_right hw.le

lemma number_bounds (p) : ratio (energy c g p) (Δ p) ^ 2 ≤ number (energy c g p) (Δ p) ∧
    number (energy c g p) (Δ p) ≤ ratio (energy c g p) (Δ p) ^ 2 * (1 - κ ^ 2)⁻¹ := by
  have hd := sub_le_sub_left (pow_le_pow_left₀ (h.ratio_nonneg p) (h.ratio_le p) 2) 1
  unfold number occupation
  rw [← div_eq_mul_inv]
  exact ⟨le_div_self (sq_nonneg _) (h.margin.trans_le hd) (sub_le_self _ (sq_nonneg _)),
    div_le_div_of_nonneg_left (sq_nonneg _) h.margin hd⟩

lemma bounds (p) : shift (energy c g p) (Δ p) ≤ energy c g p * number (energy c g p) (Δ p) ∧
    energy c g p * number (energy c g p) (Δ p) ≤
      (Δ p ^ 2 / energy c g p) * (1 - κ ^ 2)⁻¹ ∧
    Δ p ^ 2 / energy c g p ≤ 8 * shift (energy c g p) (Δ p) := by
  have he := h.pos p
  have hw := (h.gap p).1.trans_le (h.gap p).2.1
  have hi := inv_nonneg.mpr h.margin.le
  have heq : Δ p ^ 2 / energy c g p = energy c g p * (Δ p ^ 2 / energy c g p ^ 2) := by
    field_simp
  rw [heq]
  refine ⟨?_, ?_, ?_⟩
  · exact mul_le_mul (by linarith [(h.gap p).2.2]) (h.number_bounds p).1
      (sq_nonneg _) he.le
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((h.number_bounds p).2.trans
      (mul_le_mul_of_nonneg_right (h.ratio_sq p).2 hi)) he.le
  · unfold shift
    nlinarith [mul_le_mul_of_nonneg_left (h.ratio_sq p).1 he.le,
      mul_nonneg hw.le (sq_nonneg (ratio (energy c g p) (Δ p)))]

end Stable

end DFT.Continuum.Torus.Bose.Pairing
