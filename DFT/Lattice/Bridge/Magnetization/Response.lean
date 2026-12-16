/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Magnetization.Strict

/-!
# Every nonsaturated staggered spin has one finite field

The variational inequalities make the binding energy Lipschitz.
Testing against zero field also controls the spin for large fields.

## Main results

* `binding_lipschitz` holds on the entire field axis.
* `inverse` gives a bijection onto the open interval.
-/

namespace DFT.Lattice.Bridge.Magnetization

noncomputable section
open Real SpinBreaking
open scoped ComplexConjugate

variable {t U h g : ℝ} {s : Sector}

variable (ht : 0 < t) (hu : 0 < U)
include ht hu

lemma interior (h : ℝ) : |staggered t U h| < 1 := by
  have hp := binding_pos ht hu h
  have ha : 0 < ionicRatio t U h := by unfold ionicRatio; positivity
  rw [staggered,abs_div,abs_of_pos (mix_positive _ _ _),div_lt_iff₀ (mix_positive _ _ _),
    one_mul,abs_lt,mixing]
  constructor <;> nlinarith [sq_pos_of_pos ha,sq_nonneg (tripletRatio t U h - 1),
    sq_nonneg (tripletRatio t U h + 1)]

lemma support (h k : ℝ) :
    binding t U h - binding t U k ≤ (h - k) * staggered t U h := by
  by_cases he : h = k
  · simp [he]
  linarith [trial ht hu he]

theorem binding_lipschitz : LipschitzWith 1 (binding t U) := by
  apply LipschitzWith.of_dist_le_mul
  intro h k
  have hl (a b : ℝ) : binding t U a - binding t U b ≤ |a - b| := by
    refine (support ht hu a b).trans ((le_abs_self _).trans ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (interior ht hu a).le
  rw [Real.dist_eq,Real.dist_eq,NNReal.coe_one,one_mul,abs_le]
  exact ⟨by linarith [hl k h,abs_sub_comm k h],hl h k⟩

theorem response_continuous : Continuous (staggered t U) := by
  have hb := (binding_lipschitz ht hu).continuous
  have hi : Continuous (ionicRatio t U) := continuous_const.div (continuous_const.add hb)
    (fun h => (add_pos hu (binding_pos ht hu h)).ne')
  have hc : Continuous (tripletRatio t U) := continuous_id.div hb
    (fun h => (binding_pos ht hu h).ne')
  exact (continuous_const.mul hc).div ((continuous_const.add (hi.pow 2)).add (hc.pow 2))
    (fun h => (mix_positive t U h).ne')

lemma large (h : ℝ) : |h| - binding t U 0 ≤ h * staggered t U h := by
  have hh := support ht hu h 0
  rw [sub_zero] at hh
  linarith [(field_sandwich ht hu h).1]

theorem inverse {m : ℝ} (hm : |m| < 1) : ∃! h, staggered t U h = m := by
  let a := binding t U 0 / (1 - |m|)
  have hp := binding_pos ht hu 0
  have hd : 0 < 1 - |m| := by linarith
  have ha : 0 < a := by unfold a; positivity
  have he : a * (1 - |m|) = binding t U 0 := div_mul_cancel₀ _ hd.ne'
  have hl := large ht hu (-a)
  have hr := large ht hu a
  rw [abs_neg,abs_of_pos ha] at hl
  rw [abs_of_pos ha] at hr
  have hb : staggered t U (-a) ≤ m := by
    apply le_of_mul_le_mul_left _ ha
    nlinarith [mul_le_mul_of_nonneg_left (neg_le_abs m) ha.le]
  have hc : m ≤ staggered t U a := by
    apply le_of_mul_le_mul_left _ ha
    nlinarith [mul_le_mul_of_nonneg_left (le_abs_self m) ha.le]
  obtain ⟨h,_,hh⟩ := intermediate_value_Icc (show -a ≤ a by linarith)
    (response_continuous ht hu).continuousOn (show m ∈ Set.Icc _ _ from ⟨hb,hc⟩)
  exact ⟨h,hh,fun k hk => (strict ht hu).injective (hk.trans hh.symm)⟩

end

end DFT.Lattice.Bridge.Magnetization
