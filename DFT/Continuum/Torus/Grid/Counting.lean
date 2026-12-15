/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Continuum.Torus.Grid.Recovery

/-! # Exact counting measure normalization of the position grid -/

open Filter Topology MeasureTheory ForMathlib UnitAddTorus Finset
open DFT.Continuum.Torus.GroundState QM.ManyBody.Torus.Ring
open scoped Real ComplexConjugate InnerProductSpace ENNReal

namespace DFT.Continuum.Torus.Grid
noncomputable section

variable {N n spin b : ℕ}

lemma position_inj (N b : ℕ) : Function.Injective (position (N := N) b) := by
  intro i j h
  obtain ⟨c, hc⟩ := (eval_bijective N b).2 (Pi.single i (1 : ℂ))
  have he : evaluate N b c i = evaluate N b c j := by simp [evaluate, h]
  rw [hc, Pi.single_eq_same] at he
  by_contra hn
  rw [Pi.single_eq_of_ne (Ne.symm hn)] at he
  exact one_ne_zero he

lemma labels_pos (b : ℕ) (x : UnitAddTorus (Fin N)) :
    position b (labels b x) = snap b x := (snap_position b x).choose_spec

lemma position_grid (b : ℕ) (j : Fin N → Fin (sites b)) (i : Fin N) :
    sites b • position b j i = 0 := by
  apply (AddCircle.nsmul_eq_zero_iff (show 0 < sites b by unfold sites; omega)).mpr
  exact ⟨(j i).val, (j i).isLt, by simp [position]⟩

private lemma perm (b : ℕ) (x : UnitAddTorus (Fin N)) :
    Function.Bijective (fun j ↦ labels b (x + position b j)) := by
  apply Finite.injective_iff_bijective.mp
  intro i j he
  have hh := congrArg (position b) he
  dsimp only at hh
  rw [labels_pos, labels_pos, snap_shift x _ (position_grid b i),
    snap_shift x _ (position_grid b j)] at hh
  exact position_inj N b (add_left_cancel hh)

theorem average (b : ℕ) (f : (Fin N → Fin (sites b)) → ℝ) :
    (∫ x, f (labels b x) ∂torusMeasure _) = (∑ j, f j) / (sites b : ℝ) ^ N := by
  obtain ⟨v, _, h⟩ := (interpolation b (fun j ↦ (f j : ℂ))).exists
  let g (x : UnitAddTorus (Fin N)) := f (labels b x)
  have he (x) : g x = (boxPolynomial v b (snap b x)).re := by
    rw [← labels_pos, h]
    rfl
  have hi : Integrable g (torusMeasure _) := by
    have hg : Measurable g := by
      rw [funext he]
      exact Complex.continuous_re.measurable.comp
        ((boxPolynomial v b).continuous.measurable.comp (snap_meas b))
    refine .of_bound hg.aestronglyMeasurable ‖boxPolynomial v b‖ (ae_of_all _ fun x ↦ ?_)
    rw [he, Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans ((boxPolynomial v b).norm_coe_le_norm _)
  have hu (x : UnitAddTorus (Fin N)) :
      ∑ j, g (x + position b j) = ∑ j, f j := Equiv.sum_comp (Equiv.ofBijective _ (perm b x)) f
  have hh := integral_finsetSum univ (fun j _ ↦ hi.comp_add_right (position b j))
  simp_rw [hu, integral_add_right_eq_self] at hh
  rw [integral_const, probReal_univ, one_smul, sum_const, nsmul_eq_mul, card_univ,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow] at hh
  rw [eq_div_iff (pow_pos (sites_pos b) N).ne', mul_comm]
  exact hh.symm


end
end DFT.Continuum.Torus.Grid
