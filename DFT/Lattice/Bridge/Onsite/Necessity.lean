/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Onsite.Subblocks

/-!
# Necessity with no local spin constraint

Matching first and second traces of the fluctuations forces the
two unordered pairs of radii to be identical. In particular either
the charge radii agree or the charge of one side matches the spin
of the other.

## Main results

* `Moment.alternatives` proves the two possibilities.
* `necessary` eliminates all unobserved matrix entries.
-/

namespace DFT.Lattice.Bridge.Onsite

noncomputable section
open Matrix QM.ManyBody
open scoped ComplexOrder

def Region (p q : ℝ) (a b : ℂ) : Prop :=
  (radius p a = radius q b ∧ radius p a ≤ 1/2) ∨ radius p a + radius q b ≤ 1/2

structure SiteData (γ α : Mat) (p q : ℝ) (a b : ℂ) : Prop where
  leftCharge : γ 0 0 + γ 1 1 = 2 * p
  rightCharge : γ 2 2 + γ 3 3 = 2 * q
  leftPair : α 1 0 = a
  rightPair : α 3 2 = b

theorem Moment.alternatives {m n : Moment} {B : Mat}
    (hl : m.noise = B * Bᴴ) (hr : n.noise = Bᴴ * B) :
    (m.r = n.r ∧ m.r ≤ 1/2) ∨ m.r + n.r ≤ 1/2 := by
  have hp : m.noise.PosSemidef := hl.symm ▸ posSemidef_self_mul_conjTranspose B
  have hs := m.bound hp
  have hf : m.noise.trace = n.noise.trace := by rw [hl,hr,trace_mul_comm]
  have hg : (m.noise*m.noise).trace = (n.noise*n.noise).trace := by
    rw [hl,hr,Matrix.mul_assoc,trace_mul_comm B]
    simp only [Matrix.mul_assoc]
  rw [first,first,Complex.ofReal_inj] at hf
  rw [second,second,Complex.ofReal_inj] at hg
  have he : m.t = n.t := by linarith
  rw [he] at hg
  have hc : (m.r*m.u)^2 = (n.r*n.u)^2 := by linarith
  unfold t at he
  have hd : (m.r^2 - n.r^2)*(m.u^2 - n.r^2) = 0 := by
    linear_combination hc + n.r^2 * he
  rcases mul_eq_zero.mp hd with h | h
  · exact Or.inl ⟨(sq_eq_sq₀ m.r_nonneg n.r_nonneg).mp (sub_eq_zero.mp h),
      by linarith [m.u_nonneg]⟩
  · rw [← (sq_eq_sq₀ m.u_nonneg n.r_nonneg).mp (sub_eq_zero.mp h)]
    exact Or.inr hs

variable {γ α : Mat} {p q : ℝ} {a b : ℂ}

theorem necessary (h : Projector γ α) (d : SiteData γ α p q a b) : Region p q a b := by
  obtain ⟨B,h₁,h₂⟩ := gram h
  have hp : (moment γ α 0 1).p = p := by
    have he := congrArg Complex.re d.leftCharge
    simp at he
    simp only [moment]
    linarith
  have hq : (moment γ α 2 3).p = q := by
    have he := congrArg Complex.re d.rightCharge
    simp at he
    simp only [moment]
    linarith
  have hA : (moment γ α 0 1).a = a := d.leftPair
  have hB : (moment γ α 2 3).a = b := d.rightPair
  simpa only [Moment.r,hp,hq,hA,hB,Region] using Moment.alternatives h₁ h₂

end

end DFT.Lattice.Bridge.Onsite
