/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.Bose.Pairing.Examples

/-!
# Inverse pairing strength at prescribed uniform depletion

## Main results

* `Profile.inverse` proves existence and uniqueness for a fixed multiplier shape.
* `nonlocal_inverse` realizes any prescribed depletion by a bare ground state.
-/

noncomputable section

namespace DFT.Continuum.Torus.Bose.Pairing

open ForMathlib QM.ManyBody.BoseMode.Squeezing Filter Topology Real

variable {D : ℕ} {c g κ δ : ℝ}

open Box Set

lemma Stable.number_eq {Δ : Mom D → ℝ} (h : Stable c g κ Δ) (p) :
    population c g Δ p = (energy c g p / freq (energy c g p) (Δ p) - 1) / 2 := by
  have hw := (h.gap p).1.trans_le (h.gap p).2.1
  have hd := h.margin.trans_le
    (sub_le_sub_left (pow_le_pow_left₀ (h.ratio_nonneg p) (h.ratio_le p) 2) 1)
  have he := h.shift_eq p
  unfold shift at he
  unfold population number occupation
  field_simp
  linarith

variable {w : Mom D → ℝ} (hw : Profile w) (hc : 0 < c) (hD : D ≤ 3)

def total (c g : ℝ) (w : Mom D → ℝ) (δ : ℝ) :=
  ∑' p, population c g (fun q ↦ δ * w q) p

namespace Profile

include hw hc

private lemma monotone {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < g) (p) :
    population c g (fun q ↦ a * w q) p ≤ population c g (fun q ↦ b * w q) p := by
  have h := hw.stable hc (ha.trans hab) hb
  rw [(hw.stable hc ha (hab.trans_lt hb)).number_eq, h.number_eq]
  have hp := (h.gap p).1.trans_le (h.gap p).2.1
  have he := h.pos p
  refine div_le_div_of_nonneg_right (sub_le_sub_right ?_ _) (by norm_num)
  exact div_le_div_of_nonneg_left he.le hp (sqrt_le_sqrt (sub_le_sub_left
    (pow_le_pow_left₀ (mul_nonneg ha (hw.nonneg p))
      (mul_le_mul_of_nonneg_right hab (hw.nonneg p)) 2) _))

include hD

lemma strict (hg : 0 < g) : StrictMonoOn (total c g w) (Ico 0 g) := by
  intro a ha b hb hab
  refine (hw.finite hD hc ha.1 ha.2).tsum_lt_tsum (i := 0)
    (hw.monotone hc ha.1 hab.le hb.2) ?_ (hw.finite hD hc hb.1 hb.2)
  rw [(hw.stable hc ha.1 ha.2).number_eq, (hw.stable hc hb.1 hb.2).number_eq]
  simp only [hw.zero, mul_one, energy_zero]
  have h₁ := ha.1
  have h₂ := hb.2
  have hh : a ^ 2 < b ^ 2 := by nlinarith
  have he : 0 < g ^ 2 - b ^ 2 := by nlinarith
  unfold freq
  gcongr

lemma continuous {b : ℝ} (hb : 0 ≤ b) (hl : b < g) :
    ContinuousOn (total c g w) (Icc 0 b) := by
  refine continuousOn_tsum (f := fun p a ↦ population c g (fun q ↦ a * w q) p) ?_
    (hw.finite hD hc hb hl) ?_
  · intro p
    have hω (a : ℝ) (ha : a ∈ Icc 0 b) : 0 < freq (energy c g p) (a * w p) :=
      let h := hw.stable hc ha.1 (ha.2.trans_lt hl)
      (h.gap p).1.trans_le (h.gap p).2.1
    refine ContinuousOn.congr (f := fun a ↦
      (energy c g p / freq (energy c g p) (a * w p) - 1) / 2) ?_
      (fun a ha ↦ (hw.stable hc ha.1 (ha.2.trans_lt hl)).number_eq p)
    exact ((continuousOn_const.div (by unfold freq; fun_prop)
      (fun a ha ↦ (hω a ha).ne')).sub continuousOn_const).div_const _
  · intro p a ha
    rw [Real.norm_of_nonneg ((hw.stable hc ha.1 (ha.2.trans_lt hl)).pop_nonneg p)]
    exact hw.monotone hc ha.1 ha.2 hl p


private lemma upper_bound {d : ℝ} (hd : 0 ≤ d) (hg : 0 < g) :
    ∃ b ∈ Ico 0 g, d ≤ total c g w b := by
  let r := g / (2 * d + 1)
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ g := div_le_self hg.le (by linarith)
  let b := √(g ^ 2 - r ^ 2)
  have hb : 0 ≤ b := sqrt_nonneg _
  have hb' : b < g := sqrt_lt' hg |>.mpr (by nlinarith)
  have he : freq g b = r := by
    unfold freq b
    rw [sq_sqrt (by nlinarith), sub_sub_cancel, sqrt_sq hr.le]
  have h := hw.stable hc hb hb'
  refine ⟨b, ⟨hb, hb'⟩, le_trans ?_
    ((hw.finite hD hc hb hb').le_tsum 0 fun p _ ↦ h.pop_nonneg p)⟩
  rw [h.number_eq]
  simp only [hw.zero, mul_one, energy_zero, he]
  unfold r
  exact le_of_eq (by field_simp; ring)

theorem inverse {d : ℝ} (hd : 0 ≤ d) (hg : 0 < g) :
    ∃! a, a ∈ Ico 0 g ∧ HasSum (population c g (fun q ↦ a * w q)) d := by
  obtain ⟨b, hb, hu⟩ := hw.upper_bound hc hD hd hg
  have hz : total c g w 0 = 0 := by
    simp [total, population, number, occupation, ratio]
  obtain ⟨a, ha, he⟩ := intermediate_value_Icc hb.1 (hw.continuous hc hD hb.1 hb.2)
    (show d ∈ Icc _ _ from ⟨hz.le.trans hd, hu⟩)
  have ha' := ha.2.trans_lt hb.2
  refine ⟨a, ⟨⟨ha.1, ha'⟩, he ▸ (hw.finite hD hc ha.1 ha').hasSum⟩, ?_⟩
  rintro a' ⟨ha₂, hsum⟩
  exact (hw.strict hc hD hg).injOn ha₂ ⟨ha.1, ha'⟩ (hsum.tsum_eq.trans he.symm)

end Profile

theorem nonlocal_inverse {d : ℝ} (hD : D ≤ 3) (hc : 0 < c) (hg : 0 < g) (hd : 0 ≤ d) :
    ∃! a, a ∈ Ico 0 g ∧ HasSum (population c g (decaying (D := D) c g a)) d ∧
      ∃ e, Ground c g (decaying (D := D) c g a) e ∧
        BareEnergy (energy c g) (decaying c g a)
          (state (squeeze c g (decaying (D := D) c g a))) e := by
  obtain ⟨a, ⟨ha, he⟩, hu⟩ := (smooth_profile hc hg).inverse hc hD hd hg
  obtain ⟨_, _, _, hb, hm⟩ := decaying_ground hD hc ha.1 ha.2
  exact ⟨a, ⟨ha, he, _, hm, hb⟩, fun b h ↦ hu b ⟨h.1, h.2.1⟩⟩

end DFT.Continuum.Torus.Bose.Pairing
