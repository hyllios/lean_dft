/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Mixing.Law
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Level population differences and their divided values

The ground-state population is constant. The thermal population
grows with the gap, while its ratio to the gap strictly decreases.

## Main results

* `cold` and `thermal` supply the two population laws.
-/

namespace DFT.Lattice.Bridge.Mixing

noncomputable section
open Real Filter Topology

variable {t K b a v x y : ℝ} {p : ℝ → ℝ}

structure Population (p : ℝ → ℝ) : Prop where
  cont : Continuous p
  range : ∀ x : ℝ, 0 < x → p x ∈ Set.Ioc (0 : ℝ) 1
  mono : MonotoneOn p (Set.Ioi 0)
  ratio : StrictAntiOn (fun x => p x / x) (Set.Ioi 0)

theorem cold : Population (fun _ => 1) :=
  ⟨continuous_const,fun _ _ => ⟨zero_lt_one,le_rfl⟩,fun _ _ _ _ _ => le_rfl,
    fun _ hx _ _ h => one_div_lt_one_div_of_lt hx h⟩

lemma tanh_deriv (x : ℝ) : HasDerivAt tanh (1 / cosh x ^ 2) x := by
  have he := (hasDerivAt_sinh x).div (hasDerivAt_cosh x) (cosh_pos x).ne'
  simp only [← sq,cosh_sq_sub_sinh_sq] at he
  rw [show tanh = sinh / cosh from funext tanh_eq_sinh_div_cosh]
  exact he

lemma tanh_strict : StrictMono tanh := by
  apply strictMono_of_deriv_pos
  intro x
  rw [(tanh_deriv x).deriv]
  have hp := cosh_pos x
  positivity

lemma tanh_ratio : StrictAntiOn (fun x => tanh x / x) (Set.Ioi 0) := by
  have hc : Continuous tanh := continuous_iff_continuousAt.mpr fun x => (tanh_deriv x).continuousAt
  refine strictAntiOn_of_deriv_neg (convex_Ioi _)
    (hc.continuousOn.div continuousOn_id (fun _ h => ne_of_gt h)) ?_
  intro x hx
  have hp : 0 < x := interior_subset hx
  have hq := cosh_pos x
  have hh := Real.self_lt_sinh_iff.mpr (by positivity : 0 < 2 * x)
  rw [Real.sinh_two_mul] at hh
  change deriv (tanh / fun x => x) x < 0
  rw [((tanh_deriv x).div (hasDerivAt_id' x) hp.ne').deriv,tanh_eq_sinh_div_cosh]
  apply div_neg_of_neg_of_pos _ (by positivity)
  field_simp
  nlinarith

theorem thermal (hb : 0 < b) : Population (fun x => tanh (b * x)) := by
  refine ⟨continuous_iff_continuousAt.mpr (fun x =>
    (tanh_deriv _).continuousAt.comp (continuousAt_const.mul continuousAt_id)),?_,?_,?_⟩
  · intro x hx
    rw [tanh_eq_sinh_div_cosh]
    exact ⟨div_pos (sinh_pos_iff.mpr (by positivity)) (cosh_pos _),
      (div_le_one (cosh_pos _)).mpr (sinh_lt_cosh _).le⟩
  · exact fun _ _ _ _ h => tanh_strict.monotone (mul_le_mul_of_nonneg_left h hb.le)
  intro x hx y hy h
  have hr := tanh_ratio (mul_pos hb hx) (mul_pos hb hy) (mul_lt_mul_of_pos_left h hb)
  change tanh (b * y) / (b * y) < tanh (b * x) / (b * x) at hr
  rw [div_mul_eq_div_div_swap,div_mul_eq_div_div_swap] at hr
  exact (div_lt_div_iff_of_pos_right hb).mp hr

end

end DFT.Lattice.Bridge.Mixing
