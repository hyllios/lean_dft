/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Continuum.General.Inversion.Dissociation.Peak
import Mathlib.Analysis.Calculus.DSlope

/-!
# Resolving the two-tail barrier on a mesh

In local coordinates the total scale drops out. The
root-mean-square increment of the two tail amplitudes
dominates their weighted mean at either neighbouring point.

## Main results

* `local_ratio` computes the neighbouring density ratio.
* `excess` identifies the strict extra term on each side.
-/

namespace DFT.Continuum.General.Inversion.Dissociation

noncomputable section
open Real Filter Topology

namespace Mesh

variable {α β p h x : ℝ}

def ratio (α β p h : ℝ) :=
  √(p*exp (-α*h)^2+(1-p)*exp (β*h)^2)

def average (α β p h : ℝ) := p*exp (-α*h)+(1-p)*exp (β*h)

def stencil (α β p h : ℝ) :=
  (ratio α β p h + ratio α β p (-h)-2)/(2*h^2)

def flat (α h : ℝ) := (cosh (α*h)-1)/h^2

theorem local_ratio {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (α β h : ℝ) :
    √((a*exp (-α*h))^2 + (b*exp (β*h))^2) / √(a^2+b^2) =
      ratio α β (a^2/(a^2+b^2)) h := by
  rw [← sqrt_div (by positivity),ratio]
  congr 1
  field_simp
  ring

lemma average_pos (hp : p ∈ Set.Icc (0 : ℝ) 1) (α β h : ℝ) :
    0 < average α β p h := by
  obtain ⟨hl,hu⟩ := hp
  rcases hl.eq_or_lt with he|hs
  · rw [← he]; simp [average,exp_pos]
  exact add_pos_of_pos_of_nonneg (mul_pos hs (exp_pos _))
    (mul_nonneg (sub_nonneg.mpr hu) (exp_pos _).le)

lemma variance (hp : p ∈ Set.Icc (0 : ℝ) 1) (α β h : ℝ) :
    (ratio α β p h - average α β p h)*(ratio α β p h + average α β p h) =
      p*(1-p)*(exp (-α*h)-exp (β*h))^2 := by
  have hl := hp.1
  have hu := sub_nonneg.mpr hp.2
  rw [mul_comm,← sq_sub_sq,ratio,sq_sqrt (by positivity),average]
  ring

theorem excess (hp : p ∈ Set.Ioo (0 : ℝ) 1) (ha : 0 < α) (hb : 0 < β) (hh : h ≠ 0) :
    average α β p h < ratio α β p h := by
  have hp' := Set.Ioo_subset_Icc_self hp
  have hn : 0 < ratio α β p h + average α β p h :=
    add_pos_of_nonneg_of_pos (sqrt_nonneg _) (average_pos hp' α β h)
  have he : exp (-α*h) ≠ exp (β*h) := fun he =>
    (show -α ≠ β by linarith) (mul_right_cancel₀ hh (exp_injective he))
  apply sub_pos.mp
  apply pos_of_mul_pos_left _ hn.le
  rw [variance hp']
  exact mul_pos (mul_pos hp.1 (sub_pos.mpr hp.2)) (sq_pos_of_ne_zero (sub_ne_zero.mpr he))

end Mesh

end

end DFT.Continuum.General.Inversion.Dissociation
