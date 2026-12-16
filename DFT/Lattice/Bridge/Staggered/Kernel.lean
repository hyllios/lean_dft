/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Staggered.Squares

/-!
# The ground line with repulsion

For d greater than one both odd forms are positive definite.
The even form forces the singly occupied configurations to
vanish and fixes the other three amplitudes relative to the vacuum.

## Main results

* `kernel` identifies all zero modes of the shifted matrix.
-/

namespace DFT.Lattice.Bridge.Staggered

noncomputable section
open Matrix QM.ManyBody PairedSites Onsite
open scoped ComplexOrder

lemma configs : ∀ s : Config,
    s = ∅ ∨ s = {2,3} ∨ s = {0,1} ∨ s = {0,1,2,3} ∨
    s = {2} ∨ s = {3} ∨ s = {0,1,2} ∨ s = {0,1,3} ∨
    s = {0} ∨ s = {1} ∨ s = {0,2,3} ∨ s = {1,2,3} ∨
    s = {0,2} ∨ s = {0,3} ∨ s = {1,2} ∨ s = {1,3} := by decide

def raw (d : ℝ) : Vec :=
  Pi.single ∅ 1 + Pi.single {0,1} (d : ℂ) - Pi.single {2,3} (d : ℂ) -
    Pi.single {0,1,2,3} 1

variable {d : ℝ}

private lemma odd_zero (hd : 1 < d) {a b c f : ℂ} (h : oddForm d a b c f = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ f = 0 := by
  have hp : 0 < d := by linarith
  have hs : 0 < d^2-d := by nlinarith
  unfold oddForm at h
  have he := (add_eq_zero_iff_of_nonneg (by positivity) (by positivity)).mp h
  have hz := (mul_eq_zero.mp he.2).resolve_left hs.ne'
  simp (disch := positivity) only [add_eq_zero_iff_of_nonneg,
    sq_eq_zero_iff,norm_eq_zero] at hz
  tauto

private lemma even_zero (hd : 1 < d) {x : Vec} (h : evenForm d x = 0) :
    x {0,1,2,3} = -x ∅ ∧ x {0,1} = d*x ∅ ∧ x {2,3} = -(d : ℂ)*x ∅ ∧
    x {0,2} = 0 ∧ x {0,3} = 0 ∧ x {1,2} = 0 ∧ x {1,3} = 0 := by
  have hp : 0 < d := by linarith
  have hs : 0 < d^2-1 := by nlinarith
  unfold evenForm at h
  simp (disch := positivity) only [add_eq_zero_iff_of_nonneg,
    mul_eq_zero,hs.ne',(show d^2+1 ≠ 0 by positivity),sq_eq_zero_iff,hp.ne',
    norm_eq_zero,false_or] at h
  obtain ⟨⟨⟨⟨⟨hf,ha⟩,hb⟩,_⟩,h1,h2⟩,h3,h4⟩ := h
  rw [h1,h2] at hb
  refine ⟨?_,?_,?_,h3,h1,h2,h4⟩
  · linear_combination hf
  · linear_combination (hb-ha-(d : ℂ)*hf)/2
  · linear_combination (hb+ha+(d : ℂ)*hf)/2

theorem kernel (hd : 1 < d) {x : Vec} (hx : shifted d *ᵥ x = 0) :
    x = x ∅ • raw d := by
  have he : energy d x = 0 := by
    apply Complex.ofReal_injective
    rw [← form,hx,dotProduct_zero,Complex.ofReal_zero]
  unfold energy at he
  rw [add_eq_zero_iff_of_nonneg (add_nonneg (even_nonneg hd.le _) (odd_nonneg hd.le _ _ _ _))
    (odd_nonneg hd.le _ _ _ _), add_eq_zero_iff_of_nonneg (even_nonneg hd.le _)
    (odd_nonneg hd.le _ _ _ _)] at he
  obtain ⟨hf,ha,hb,h02,h03,h12,h13⟩ := even_zero hd he.1.1
  obtain ⟨h2,h0,h012,h023⟩ := odd_zero hd he.1.2
  obtain ⟨h3,h1,h013,h123⟩ := odd_zero hd he.2
  funext s
  rcases configs s with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num [raw, Pi.single_apply, Finset.ext_iff, Fin.forall_fin_succ,
      hf,ha,hb,h02,h03,h12,h13,h2,h0,h012,h023,h3,h1,h013,h123,mul_comm]

end

end DFT.Lattice.Bridge.Staggered
