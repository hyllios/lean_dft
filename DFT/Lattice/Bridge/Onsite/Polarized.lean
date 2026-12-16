/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Onsite.Necessity

/-!
# A spin-polarized seed with exchanged charge and spin radii

Choose the up-spin occupations equal and the down-spin occupations
complementary. A pair coherence links the up spins while a normal
coherence links the down spins. The local pair amplitudes are zero
before the two independent onsite Bogoliubov rotations.

## Main results

* `seed` realizes any two nonnegative axial radii of sum at most one half.
* `angle` selects the local rotations for nonnegative real pairing.
-/

namespace DFT.Lattice.Bridge.Onsite

noncomputable section
open Real Matrix QM.ManyBody

def polarized (t u x : ℝ) : Mat :=
  !![t,0,0,0; 0,u,0,x; 0,0,t,0; 0,x,0,1-u]

def equalSpin (y : ℝ) : Mat :=
  !![0,0,-y,0; 0,0,0,0; y,0,0,0; 0,0,0,0]

private lemma polar_projector {t u x y : ℝ}
    (ht : t ^ 2 + y ^ 2 = t) (hu : u ^ 2 + x ^ 2 = u) :
    Projector (polarized t u x) (equalSpin y) := by
  let G := polarized t u x
  let A := equalSpin y
  have ht' : (t : ℂ)^2 + (y : ℂ)^2 = t := by exact_mod_cast ht
  have hu' : (u : ℂ)^2 + (x : ℂ)^2 = u := by exact_mod_cast hu
  have he : Gᵀ = G := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hh : Aᴴ = -A := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A,equalSpin]
  have hd : G*G - A*A = G := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [G,A,polarized,equalSpin] <;>
      first | ring1 | linear_combination ht' | linear_combination hu'
  have hc : A*G = G*A := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [G,A,polarized,equalSpin] <;> ring
  refine ⟨?_,?_,?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [polarized]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [equalSpin]
  change nambuMatrix G A * nambuMatrix G A = nambuMatrix G A
  rw [nambuMatrix, fromBlocks_multiply, fromBlocks_inj, he, hh]
  simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
    Matrix.one_mul,hc]
  refine ⟨(sub_eq_add_neg _ _).symm.trans hd,by abel,by abel,?_⟩
  rw [show G*G = G + A*A from sub_eq_iff_eq_add.mp hd]
  abel

theorem seed {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (h : r + s ≤ 1 / 2) :
    ∃ x y, Projector (polarized (1/2+r+s) (1/2+r-s) x) (equalSpin y) := by
  let t := 1/2+r+s
  let u := 1/2+r-s
  have ht : 0 ≤ t*(1-t) := mul_nonneg (by unfold t; linarith) (by unfold t; linarith)
  have hu : 0 ≤ u*(1-u) := mul_nonneg (by unfold u; linarith) (by unfold u; linarith)
  refine ⟨√(u*(1-u)),√(t*(1-t)),polar_projector ?_ ?_⟩
  · rw [sq_sqrt ht]; unfold t; ring
  · rw [sq_sqrt hu]; unfold u; ring

structure Angle (p a r c s : ℝ) : Prop where
  unit : c^2 + s^2 = 1
  number : (c^2-s^2)*r = p-1/2
  amplitude : 2*c*s*r = a

theorem angle (p : ℝ) (a : ℂ) : ∃ c s, Angle p ‖a‖ (radius p a) c s := by
  let r := radius p a
  have he : r^2 = (p-1/2)^2 + ‖a‖^2 := radius_sq p a
  have hr : 0 ≤ r := radius_nonneg p a
  change ∃ c s, Angle p ‖a‖ r c s
  rcases hr.eq_or_lt with hz | hp
  · refine ⟨1,0,by norm_num,?_,?_⟩ <;> nlinarith [sq_nonneg ‖a‖, sq_nonneg (p-1/2)]
  have hl : 0 ≤ (r+(p-1/2))/(2*r) := div_nonneg
    (by nlinarith [sq_nonneg ‖a‖]) (by positivity)
  have hu : 0 ≤ (r-(p-1/2))/(2*r) := div_nonneg
    (by nlinarith [sq_nonneg ‖a‖]) (by positivity)
  refine ⟨√((r+(p-1/2))/(2*r)),√((r-(p-1/2))/(2*r)),?_,?_,?_⟩
  · rw [sq_sqrt hl,sq_sqrt hu]; field_simp; ring
  · rw [sq_sqrt hl,sq_sqrt hu]; field_simp; ring
  · apply (sq_eq_sq₀ (by positivity) (norm_nonneg _)).mp
    rw [mul_pow,mul_pow,mul_pow,sq_sqrt hl,sq_sqrt hu]
    field_simp
    nlinarith

end

end DFT.Lattice.Bridge.Onsite
