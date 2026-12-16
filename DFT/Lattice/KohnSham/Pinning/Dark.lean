/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.KohnSham.Pinning.Ground

/-!
# An empty site by destructive interference

The two opposite amplitudes cancel on the last site. The sign of
the remaining bond decides whether a finite field can select them.

## Main results

* `dark_ground` gives the sharp threshold.
* `restricted_only` exhibits the failure at a degenerate minimum.
-/

namespace DFT.Lattice.KohnSham.Pinning

noncomputable section
open Matrix QM.Finite

def triangle (b V : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0,b,-1; b,0,-1; -1,-1,V]

def dark : Fin 3 → ℝ := ![1,-1,0]

lemma dark_ne : dark ≠ 0 := by
  intro h
  simpa [dark] using congrFun h 0

lemma dark_eigen (b V : ℝ) : triangle b V *ᵥ dark = (-b) • dark := by
  ext i
  fin_cases i <;> simp [mulVec,dotProduct,triangle,dark,Fin.sum_univ_succ]

lemma triangle_form (b V : ℝ) (x : Fin 3 → ℝ) :
    qf (triangle b V) x + b * (x ⬝ᵥ x) =
      b * (x 0 + x 1)^2 - 2 * (x 0 + x 1) * x 2 + (V+b) * x 2^2 := by
  simp [qf,triangle,mulVec,dotProduct,Fin.sum_univ_succ]
  ring

theorem dark_ground (b V : ℝ) :
    IsGroundState (triangle b V) dark ↔ 0 < b ∧ 1 ≤ b * (V+b) := by
  have hn : dark ⬝ᵥ dark = 2 := by norm_num [dark,dotProduct,Fin.sum_univ_succ]
  have he : qf (triangle b V) dark = -b * 2 := by
    rw [qf,dark_eigen,dotProduct_smul,hn,smul_eq_mul]
  constructor
  · intro h
    have hl (u z : ℝ) : 0 ≤ b * u^2 - 2*u*z + (V+b)*z^2 := by
      have hh := h.2 ![u,0,z]
      rw [he,hn] at hh
      have ha := triangle_form b V ![u,0,z]
      change _ = b * (u+0)^2 - 2 * (u+0) * z + (V+b) * z^2 at ha
      linarith
    have hb : 0 < b := by
      rcases (show 0 ≤ b by linarith [hl 1 0]).eq_or_lt with h0|hp
      · have hh := hl (V/2+1) 1
        rw [← h0] at hh
        linarith
      exact hp
    exact ⟨hb,le_of_mul_le_mul_left (by nlinarith [hl 1 b]) hb⟩
  rintro ⟨hb,hV⟩
  refine ⟨dark_ne,fun x => ?_⟩
  rw [he,hn]
  have hl : 0 ≤ qf (triangle b V) x + b * (x ⬝ᵥ x) := by
    rw [triangle_form]
    apply nonneg_of_mul_nonneg_right _ hb
    nlinarith only [sq_nonneg (b*(x 0+x 1)-x 2),
      mul_nonneg (sub_nonneg.mpr hV) (sq_nonneg (x 2))]
  linarith

theorem restricted_only (V : ℝ) :
    triangle 0 V *ᵥ dark = 0 ∧
    (∀ x : Fin 3 → ℝ, x 2 = 0 → qf (triangle 0 V) x = 0) ∧
    ¬ IsGroundState (triangle 0 V) dark := by
  refine ⟨by simp [dark_eigen],fun x hx => ?_,by simp [dark_ground]⟩
  simpa [hx] using triangle_form 0 V x

end
end DFT.Lattice.KohnSham.Pinning
