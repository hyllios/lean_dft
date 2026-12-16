/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.SpinBreaking.Sector

/-!
# Sharp relation between hopping and double occupation

The key restriction is on the covalent singlet component. Its
squared norm in a Slater determinant is at most one half, even
for complex spinors with no privileged spin axis.

## Main results

* `Sector.bond_bound` bounds the hopping of a determinant.
* `Sector.saturation` gives the charge and spin in the equality case.
-/

namespace DFT.Lattice.Bridge.SpinBreaking

noncomputable section
open Real Matrix HubbardDimer
open scoped ComplexConjugate

namespace Sector

variable {s : Sector}

private lemma parallelogram (a b : ℂ) :
    ‖a+b‖^2 + ‖a-b‖^2 = 2*(‖a‖^2+‖b‖^2) := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.sub_re,Complex.sub_im]
  ring

lemma spin_split (s : Sector) : ‖s.c+s.d‖^2 + s.spin = 2*s.neutral := by
  unfold spin neutral
  linarith [parallelogram s.c s.d]

lemma spin_pos (s : Sector) : 0 ≤ s.spin := by unfold spin; positivity

theorem covalent (hs : s.determinant) : ‖s.c+s.d‖^2 ≤ 1 := by
  have hh := norm_sub_le (s.a*s.b) (s.p*s.q)
  rw [← plucker hs,norm_mul,norm_mul,norm_mul] at hh
  have hn := hs.1
  unfold unit ionic neutral at hn
  nlinarith [sq_nonneg (‖s.a‖-‖s.b‖),sq_nonneg (‖s.p‖-‖s.q‖),
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le s.c s.d) 2]

theorem singlet_ionic (hs : s.determinant) (h : s.spin = 0) : 1/2 ≤ s.ionic := by
  have hn := hs.1
  unfold unit at hn
  linarith [spin_split s,covalent hs]

lemma bond_product (s : Sector) : s.bond^2 ≤ ‖s.a+s.b‖^2 * ‖s.c+s.d‖^2 := by
  have he := Complex.sq_norm_sub_sq_re (conj (s.a+s.b)*(s.c+s.d))
  rw [norm_mul,Complex.norm_conj,mul_pow] at he
  unfold bond
  linarith [sq_nonneg (conj (s.a+s.b)*(s.c+s.d)).im]

lemma bond_one (hs : s.unit) : s.bond ≤ 1 := by
  have he := Complex.re_le_norm (conj (s.a+s.b)*(s.c+s.d))
  rw [norm_mul,Complex.norm_conj] at he
  unfold bond
  apply he.trans
  unfold unit ionic at hs
  nlinarith [spin_split s,spin_pos s,parallelogram s.a s.b,sq_nonneg ‖s.a-s.b‖,
    sq_nonneg (‖s.a+s.b‖-‖s.c+s.d‖)]

lemma full_bond (hs : s.unit) (he : s.bond = 1) : s.ionic = 1/2 := by
  have hb := s.bond_product
  rw [he] at hb
  have hx : ‖s.a+s.b‖^2 ≤ 2*s.ionic := by
    unfold ionic
    linarith [parallelogram s.a s.b,sq_nonneg ‖s.a-s.b‖]
  have hy : ‖s.c+s.d‖^2 ≤ 2*s.neutral := by linarith [spin_split s,spin_pos s]
  rw [show s.neutral = 1-s.ionic by unfold unit at hs; linarith] at hy
  have hu := hb.trans (mul_le_mul hx hy (sq_nonneg _)
    (by unfold ionic; positivity))
  nlinarith [sq_nonneg (s.ionic-1/2)]

theorem bond_bound (hs : s.determinant) : s.bond^2 ≤ 2*s.ionic := by
  have hu := s.bond_product.trans (mul_le_of_le_one_right (sq_nonneg _) (covalent hs))
  unfold ionic
  linarith [parallelogram s.a s.b,sq_nonneg ‖s.a-s.b‖]

theorem saturation (hs : s.determinant) (hp : 0 < s.bond)
    (he : s.bond ^ 2 = 2 * s.ionic) :
    s.left = 1 ∧ s.right = 1 ∧ s.spin = 1-s.bond^2 := by
  have hx := s.bond_product.trans (mul_le_of_le_one_right (sq_nonneg _) (covalent hs))
  have ha : s.a = s.b := by
    unfold ionic at he
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    nlinarith [parallelogram s.a s.b]
  have hq : ‖s.a+s.b‖^2 = s.bond^2 := by
    unfold ionic at he
    linarith [parallelogram s.a s.b,sq_nonneg ‖s.a-s.b‖]
  have hu : 1 ≤ ‖s.c+s.d‖^2 := by
    have hh := s.bond_product
    rw [hq] at hh
    exact le_of_mul_le_mul_left (by rw [mul_one]; exact hh) (sq_pos_of_pos hp)
  have hn := hs.1
  unfold unit at hn
  refine ⟨?_,?_,by linarith [spin_split s,covalent hs]⟩ <;>
    simp only [left,right,ionic,ha] at hn ⊢ <;> linarith

end Sector

end

end DFT.Lattice.Bridge.SpinBreaking
