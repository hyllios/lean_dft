/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Schrodinger.Dirac.Massless

/-! # The shifted Hardy–Dirac inequality in three dimensions -/

noncomputable section

open MeasureTheory Filter Set Topology SchwartzMap LineDeriv
open scoped SchwartzMap InnerProductSpace ContDiff LineDeriv Real ComplexConjugate

namespace QM.Schrodinger.Dirac

lemma norm_ae {u : H} {g : X → S} (h : ⇑u =ᵐ[volume] g) :
    ‖u‖ ^ 2 = ∫ x, ‖g x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h] with x hx
  rw [real_inner_self_eq_norm_sq, hx]

namespace Frame

variable (M : Frame)

lemma field_mem (f : Test) : MemLp (M.field f) 2 volume := by
  apply (memLp_two_iff_integrable_sq_norm ?_).mpr
  · simp_rw [field_norm]
    exact (hardy_int f).div_const 4
  have hc : Continuous (fun x ↦ M.radius x (f x)) := by
    unfold radius
    fun_prop
  exact (by fun_prop : Measurable fun x : X ↦ 1 / (2 * ‖x‖ ^ 2)).aestronglyMeasurable.smul
    hc.aestronglyMeasurable

/-- The extra radial term, with the factor 1/2 included. -/
def R (f : Test) : H := (M.field_mem f).toLp _

lemma R_ae (f : Test) : ⇑(M.R f) =ᵐ[volume] M.field f := (M.field_mem f).coeFn_toLp

lemma kinetic_ae (f : Test) : ⇑(J (M.contracted f)) =ᵐ[volume] M.grad f := by
  rw [← show ⇑(M.contracted f) = M.grad f from funext (M.contracted_apply f)]
  exact ae_J _

lemma shifted_ae (f : Test) :
    ⇑(J (M.contracted f) - M.R f) =ᵐ[volume] fun x ↦ M.grad f x - M.field f x := by
  filter_upwards [Lp.coeFn_sub (J (M.contracted f)) (M.R f), M.R_ae f, M.kinetic_ae f]
    with x h a b
  rw [h, Pi.sub_apply, a, b]

private lemma square_ae {u : H} {g : X → S} (h : ⇑u =ᵐ[volume] g) :
    Integrable fun x ↦ ‖g x‖ ^ 2 := by
  have he := (Lp.memLp u).ae_eq h
  exact (memLp_two_iff_integrable_sq_norm he.aestronglyMeasurable).mp he

private lemma positive_cost {i j : Fin 3} (h : i ≠ j) (f : core) :
    0 ≤ ∫ x, cost i j (M.α j * M.α i) f x :=
  angular_bound h (M.α j * M.α i) (fun u ↦ by
    change ‖M.α j (M.α i u)‖ = ‖u‖
    rw [M.alpha_norm, M.alpha_norm]) f

theorem hardy_dirac (f : core) :
    (∫ x, ‖f.val x‖ ^ 2 / ‖x‖ ^ 2) ≤ ‖J (M.contracted f.val) - M.R f.val‖ ^ 2 := by
  have h01 := (cost_regular 0 1 (M.α 1 * M.α 0) f).2
  have h02 := (cost_regular 0 2 (M.α 2 * M.α 0) f).2
  have h12 := (cost_regular 1 2 (M.α 2 * M.α 1) f).2
  have hl := (((h01.add h02).add h12).sub (radial_int f))
  have hs := square_ae (M.shifted_ae f.val)
  have hk := square_ae (M.kinetic_ae f.val)
  have hi (i : Fin 3) (_ : i ∈ Finset.univ) := square_int (∂_{e i} f.val)
  have hd := integrable_finsetSum _ hi
  have h := integral_mono_ae hl ((hs.sub hk).add hd) (by
    filter_upwards [ae_ne_zero] with x hx
    simp only [deriv_apply]
    exact M.pointwise f x hx)
  rw [integral_sub' ((h01.add h02).add h12) (radial_int f), radial_integral,
    integral_add' (h01.add h02) h12, integral_add' h01 h02, integral_add' (hs.sub hk) hd,
    integral_sub' hs hk, ← norm_ae (M.shifted_ae _), ← norm_ae (M.kinetic_ae _),
    integral_finsetSum _ hi, M.contracted_norm] at h
  simp_rw [norm_J] at h
  linarith only [h, M.positive_cost (by decide : (0 : Fin 3) ≠ 1) f,
    M.positive_cost (by decide : (0 : Fin 3) ≠ 2) f,
    M.positive_cost (by decide : (1 : Fin 3) ≠ 2) f]

end Frame

end QM.Schrodinger.Dirac
end
