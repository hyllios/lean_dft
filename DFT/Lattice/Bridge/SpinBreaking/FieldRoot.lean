/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.SpinBreaking.SpinGap

/-!
# The scalar equation for the dimer in a staggered field

Positive roots are unique by monotonicity. The solution is
continuous at zero field and the fixed-field small hopping
limit is bounded by the same exchange scale.

## Main results

* `field_unique` characterizes the energy parameter.
* `field_sandwich` brackets the parameter between the two energy scales.
* `scaled_root` gives a formula regular at vanishing exchange.
-/

namespace DFT.Lattice.Bridge.SpinBreaking

noncomputable section
open Real Matrix HubbardDimer
open scoped ComplexConjugate

def binding (t U h : ℝ) :=
  if hp : 0 < t ∧ 0 < U then (field_root hp.1 hp.2 h).choose else 0

def ionicRatio (t U h : ℝ) := 2*t/(U+binding t U h)
def tripletRatio (t U h : ℝ) := h/binding t U h

def mixing (t U h : ℝ) := 1+(ionicRatio t U h)^2+(tripletRatio t U h)^2
def staggered (t U h : ℝ) := 2*tripletRatio t U h/mixing t U h

variable {t U x : ℝ} (ht : 0 < t) (hu : 0 < U)
include ht hu

lemma field_spec (h : ℝ) :
    binding t U h ∈ Set.Icc (J t U) (J t U+|h|) ∧ binding t U h = rhs t U h (binding t U h) := by
  unfold binding
  rw [dite_eq_left ⟨ht,hu⟩]
  exact (field_root ht hu h).choose_spec

lemma binding_pos (h : ℝ) : 0 < binding t U h :=
  (gap_positive ht U).trans_le (field_spec ht hu h).1.1

theorem field_unique (h : ℝ) (hx : 0 < x) (he : x = rhs t U h x) :
    x = binding t U h := by
  have hh := (field_spec ht hu h).2
  rcases le_total x (binding t U h) with hle|hle
  · linarith [rhs_anti hu t h hx hle]
  · linarith [rhs_anti hu t h (binding_pos ht hu h) hle]

theorem field_sandwich (h : ℝ) :
    |h| ≤ binding t U h ∧ binding t U h ≤ J t U+|h| ∧ J t U ≤ binding t U h := by
  obtain ⟨⟨hl,hr⟩,he⟩ := field_spec ht hu h
  have hp := binding_pos ht hu h
  have hh : h^2/binding t U h ≤ binding t U h := by
    unfold rhs at he
    linarith [show 0 ≤ 4*t^2/(U+binding t U h) by positivity]
  rw [div_le_iff₀ hp] at hh
  exact ⟨by nlinarith [sq_abs h],hr,hl⟩

lemma binding_zero : binding t U 0 = J t U := by
  have hh := (field_spec ht hu 0).1
  simpa using hh.2.antisymm (by simpa using hh.1)

def fieldRatio (t U h : ℝ) := (U+J t U)/(U+binding t U h)

theorem scaled_root (c : ℝ) :
    let h := c*J t U
    let r := fieldRatio t U h
    binding t U h / J t U = (r+√(r^2+4*c^2))/2 := by
  intro h r
  have hj := gap_positive ht U
  have hx := binding_pos ht hu h
  let y := binding t U h / J t U
  have he := (field_spec ht hu h).2
  rw [rhs,← gap_eq,mul_div_assoc] at he
  change binding t U h = J t U*r + (c*J t U)^2/binding t U h at he
  have hq : y^2 = r*y+c^2 := by
    dsimp [y]
    field_simp
    field_simp at he
    linarith
  have hr : r ≤ y := by
    apply (le_div_iff₀ hj).mpr
    linarith [show 0 ≤ (c*J t U)^2/binding t U h by positivity]
  have hy : 0 < y := div_pos hx hj
  have hs : √(r^2+4*c^2) = 2*y-r := by
    rw [show r^2+4*c^2 = (2*y-r)^2 by linarith,Real.sqrt_sq (by linarith)]
  change y = _
  rw [hs]
  ring

end

end DFT.Lattice.Bridge.SpinBreaking
