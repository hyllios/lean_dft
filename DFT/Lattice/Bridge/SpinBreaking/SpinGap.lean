/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.SpinBreaking.Sector

/-!
# Singlet–triplet scale of the repulsive dimer

The exact exchange energy solves J(U+J) = 4 t². Its deviation
from the leading superexchange term is precisely J²/U.

## Main results

* `gap_error` gives the sign and explicit size of the correction.
* `field_root` brackets the energy in a staggered field.
-/

namespace DFT.Lattice.Bridge.SpinBreaking

noncomputable section
open Real Matrix HubbardDimer
open scoped ComplexConjugate

def J (t U : ℝ) := -E0 t U

lemma gap_eq (t U : ℝ) : J t U * (U+J t U) = 4*t^2 := by
  unfold J
  linarith [E0_quadratic (t := t) (U := U)]

variable {t U x y : ℝ}

lemma gap_positive (ht : 0 < t) (U : ℝ) : 0 < J t U := by
  unfold J E0
  linarith [cH_sub_pos (U := U) ht.ne']

theorem gap_error (ht : 0 < t) (hu : 0 < U) :
    0 < 4*t^2/U - J t U ∧ 4*t^2/U - J t U ≤ 16*t^4/U^3 := by
  have hp := gap_positive ht U
  have he : 4*t^2/U-J t U = J t U ^ 2/U := by
    field_simp
    linarith [gap_eq t U]
  have hh : J t U ≤ 4*t^2/U := by linarith [show 0 ≤ J t U ^ 2/U by positivity]
  rw [he]
  refine ⟨by positivity,?_⟩
  calc
    _ ≤ (4*t^2/U)^2/U := div_le_div_of_nonneg_right (pow_le_pow_left₀ hp.le hh 2) hu.le
    _ = _ := by ring

def rhs (t U h x : ℝ) := 4*t^2/(U+x)+h^2/x

lemma rhs_anti (hu : 0 < U) (t h : ℝ) (hx : 0 < x) (hxy : x ≤ y) :
    rhs t U h y ≤ rhs t U h x :=
  add_le_add (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith))
    (div_le_div_of_nonneg_left (sq_nonneg h) hx hxy)

lemma static_eq (ht : 0 < t) (hu : 0 < U) : 4*t^2/(U+J t U) = J t U := by
  have := gap_positive ht U
  exact (div_eq_iff (by positivity)).mpr (gap_eq t U).symm

theorem field_root (ht : 0 < t) (hu : 0 < U) (h : ℝ) :
    ∃ x ∈ Set.Icc (J t U) (J t U+|h|), x = rhs t U h x := by
  have hp := gap_positive ht U
  have hle : J t U ≤ J t U+|h| := by linarith [abs_nonneg h]
  let f := fun x => x-rhs t U h x
  have hc : ContinuousOn f (Set.Icc (J t U) (J t U+|h|)) := by
    intro x hx
    have hpos := hp.trans_le hx.1
    apply ContinuousAt.continuousWithinAt
    unfold f rhs
    fun_prop (disch := positivity)
  have hl : f (J t U) ≤ 0 := by
    dsimp [f,rhs]
    rw [static_eq ht hu]
    linarith [show 0 ≤ h^2/J t U by positivity]
  have hr : 0 ≤ f (J t U+|h|) := by
    have h1 : 4*t^2/(U+(J t U+|h|)) ≤ J t U :=
      (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (add_le_add_right hle U)).trans_eq (static_eq ht hu)
    have h2 : h^2/(J t U+|h|) ≤ |h| := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [sq_abs h,mul_nonneg (abs_nonneg h) hp.le]
    exact sub_nonneg.mpr (add_le_add h1 h2)
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc hle hc (show 0 ∈ Set.Icc _ _ from ⟨hl,hr⟩)
  exact ⟨x,hx,sub_eq_zero.mp he⟩

end

end DFT.Lattice.Bridge.SpinBreaking
