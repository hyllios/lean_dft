/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Continuum.General.Inversion.Dissociation.MeshLimit
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# What two fragment charges miss

A positive two-site state fixes the effective bias. In a
symmetric bond the same integrated charges are compatible
with arbitrarily high midpoint barriers in the tail model.

## Main results

* `bias` and `cancellation` give the dimer reconstruction.
* `unit_charges` normalizes the truncated two-tail model.
* `unbounded` keeps the charges fixed as the central excess grows.
-/

namespace DFT.Continuum.General.Inversion.Dissociation

noncomputable section
open Real Filter Topology

namespace Mesh

variable {α β p h x : ℝ}

theorem bias {u v t a b E : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hl : a * u - t * v = E * u) (hr : b * v - t * u = E * v) :
    a - b = t * (v / u - u / v) := by
  have hh : a = E + t * v / u := by rw [← sub_eq_iff_eq_add',eq_div_iff hu.ne']; linarith
  have hk : b = E + t * u / v := by rw [← sub_eq_iff_eq_add',eq_div_iff hv.ne']; linarith
  rw [hh,hk]
  ring

theorem cancellation {u v t a b c d E : ℝ} (hu : 0 < u) (hv : 0 < v) (he : u ^ 2 = v ^ 2)
    (hl : (a + c) * u - t * v = E * u) (hr : (b + d) * v - t * u = E * v) :
    c - d = -(a - b) := by
  have h := bias hu hv hl hr
  have hh := (sq_eq_sq₀ hu.le hv.le).mp he
  rw [hh,sub_self,mul_zero] at h
  linarith

def tails (α x : ℝ) := exp (-α * x) ^ 2 + exp (α * x) ^ 2

def normalized (α L x : ℝ) := (∫ y in (0 : ℝ)..L, tails α y)⁻¹ * tails α x

lemma even_tails (α x : ℝ) : tails α (-x) = tails α x := by
  simp only [tails,mul_neg,neg_mul,neg_neg,add_comm]

theorem unit_charges {L : ℝ} (hl : 0 < L) (α : ℝ) :
    (∫ x in -L..0, normalized α L x) = 1 ∧
    (∫ x in (0 : ℝ)..L, normalized α L x) = 1 := by
  have hp (x : ℝ) : 0 < tails α x := by unfold tails; positivity
  have ht : 0 < ∫ y in (0 : ℝ)..L, tails α y :=
    intervalIntegral.intervalIntegral_pos_of_pos_on
      ((show Continuous (tails α) by unfold tails; fun_prop).intervalIntegrable _ _)
      (fun x _ => hp x) hl
  have hh : (∫ x in (0 : ℝ)..L, tails α (-x)) = ∫ x in -L..0, tails α x := by
    simpa only [neg_zero] using
      intervalIntegral.integral_comp_neg (a := 0) (b := L) (tails α)
  simp_rw [even_tails] at hh
  unfold normalized
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,← hh,
    inv_mul_cancel₀ ht.ne']
  exact ⟨rfl,rfl⟩

theorem unbounded {L : ℝ} (hl : 0 < L) (M : ℝ) :
    ∃ α : ℝ, 0 < α ∧ (∫ x in -L..0, normalized α L x) = 1 ∧
      (∫ x in (0 : ℝ)..L, normalized α L x) = 1 ∧
      M < profile α α 0 0 - ion α := by
  let k := |M| + 1
  obtain ⟨hu,hv⟩ := unit_charges hl k
  refine ⟨k,by unfold k; positivity,hu,hv,?_⟩
  rw [equal_tails,sub_self,mul_zero,cosh_zero,one_pow,div_one,add_sub_cancel_left,ion]
  unfold k
  nlinarith [le_abs_self M,sq_nonneg |M|]

end Mesh

end

end DFT.Continuum.General.Inversion.Dissociation
