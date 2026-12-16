/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Onsite.Rotations

/-!
# Orienting the two local charge vectors

Begin with diagonal local blocks. Turning each one gives the requested
charge and real amplitude. Since the rotations are onsite, none of
these formulas uses the intersite block.

## Main results

* `local_entries` gives the two measured quantities after rotation.
* `exchanged` constructs a projection in the spin-exchanged region.
-/

namespace DFT.Lattice.Bridge.Onsite

noncomputable section
open Real Matrix QM.ManyBody

def axial (t u : ℝ) : Mat := diagonal ![t,u,1-t,1-u]

lemma seed_blocks (t u x y : ℝ) :
    let G := nambuMatrix (polarized t u x) (equalSpin y)
    G.submatrix left left = axial t u ∧ G.submatrix right right = axial t (1-u) := by
  dsimp only
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [nambuMatrix,polarized,equalSpin,left,right,slot,axial,
      Matrix.one_apply,diagonal_apply]

theorem local_entries {p a r c s t u : ℝ} (h : Angle p a r c s)
    (ht : t + u = 1 + 2 * r) :
    let A := turn c s * axial t u * (turn c s)ᴴ
    A 0 0 + A 1 1 = 2*p ∧ A 3 0 = a := by
  have hn : c^2*(t+u)+s^2*(2-t-u) = 2*p := by
    linear_combination h.unit + 2*h.number + (c^2-s^2)*ht
  have ha : c*s*(t+u-1) = a := by linear_combination h.amplitude + c*s*ht
  have hn' : (c : ℂ)^2*((t : ℂ)+u)+(s : ℂ)^2*(2-(t : ℂ)-u) = 2*p := by
    exact_mod_cast hn
  have ha' : (c : ℂ)*s*((t : ℂ)+u-1) = a := by exact_mod_cast ha
  dsimp only
  simp only [Matrix.mul_apply, Fin.sum_univ_four, conjTranspose_apply]
  constructor <;> norm_num [turn, axial, diagonal_apply]
  · linear_combination hn'
  · linear_combination ha'

theorem exchanged {p q : ℝ} {a b : ℂ} (h : radius p a + radius q b ≤ 1 / 2) :
    ∃ γ α, Projector γ α ∧ SiteData γ α p q ‖a‖ ‖b‖ := by
  let r := radius p a
  let s := radius q b
  let u := 1/2+r+s
  let v := 1/2+r-s
  obtain ⟨x,y,hp⟩ := seed (radius_nonneg p a) (radius_nonneg q b) h
  obtain ⟨c,f,hc⟩ := angle p a
  obtain ⟨d,k,hd⟩ := angle q b
  obtain ⟨γ,α,hg,he⟩ := (rotation_canonical hc.unit hd.unit).transform hp
  let G := nambuMatrix (polarized u v x) (equalSpin y)
  obtain ⟨hl,hr⟩ := rotate_local c f d k G
  have h₁ : G.submatrix left left = axial u v := (seed_blocks u v x y).1
  have h₂ : G.submatrix right right = axial u (1-v) := (seed_blocks u v x y).2
  rw [h₁, ← he] at hl
  rw [h₂, ← he] at hr
  have hA := local_entries (t := u) (u := v) hc (by unfold u v r s; ring)
  have hB := local_entries (t := u) (u := 1-v) hd (by unfold u v r s; ring)
  dsimp only at hA hB
  rw [← hl] at hA
  rw [← hr] at hB
  exact ⟨γ,α,hg,hA.1,hB.1,hA.2,hB.2⟩

end

end DFT.Lattice.Bridge.Onsite
