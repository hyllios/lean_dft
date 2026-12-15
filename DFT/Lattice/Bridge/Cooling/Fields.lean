/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Cooling.Spectrum
import QM.ManyBody.Pairing.ThermalGenerator

/-!
# Constraints on the limiting one-body generator

## Main results

* `fixed_normal` identifies the part of the one-body generator affected by hopping.
* `unique` identifies a generator from its normal constraints and its action on the defect.
-/

namespace DFT.Lattice.Bridge.PairedSites.Cooling
open Matrix QM.ManyBody Nambu Pairing DFT.Scope
open scoped Matrix.Norms.L2Operator ComplexOrder
noncomputable section

private abbrev Op := FockOp 4

def top (B : Doubled) : Block := fun i j => B (.inl i) (.inl j)
def mix (B : Doubled) : Block := fun i j => B (.inl i) (.inr j)

def residual (N : Block) := N - siteScalar (N 0 0) (N 2 2)

private lemma top_source (t : ℝ) (s : Source) (a b : Fin 4) :
    top (generator ((fixedScope t).B s)) a b =
    if s = .inl false then (siteScalar 1 0) a b else
      if s = .inl true then (siteScalar 0 1) a b else 0 := by
  have hn (i j : Fin 4) : top (generator (cre i * ann j)) a b =
      if i = b then (if a = j then 1 else 0) else 0 := by
    simpa [top, doubledField] using generator_pair (.inr i) (.inl j) (.inl a) (.inl b)
  have he (z : ℂ) (i j : Fin 4) :
      top (generator (z • (ann i * ann j) + (z • (ann i * ann j))ᴴ)) a b = 0 := by
    have h1 : generator (ann i * ann j) (.inl a) (.inl b) = 0 := by
      simpa [top, doubledField] using generator_pair (.inl i) (.inl j) (.inl a) (.inl b)
    have h2 : generator ((ann i * ann j)ᴴ) (.inl a) (.inl b) = 0 := by
      rw [conjTranspose_mul, ann, ann, conjTranspose_conjTranspose, conjTranspose_conjTranspose]
      simpa [top, doubledField] using generator_pair (.inr j) (.inr i) (.inl a) (.inl b)
    simp only [top, conjTranspose_smul, map_add, map_smul, Matrix.add_apply, Matrix.smul_apply,
      h1, h2, smul_zero, add_zero]
  rcases s with (c | (⟨i, j⟩ | ⟨i, j⟩))
  · have hh (A B : Op) : top (generator (A + B)) a b =
        top (generator A) a b + top (generator B) a b := by simp [top]
    cases c
    · change top (generator (num 0 + num 1)) a b = _
      rw [hh, num, num, hn, hn]
      fin_cases a <;> fin_cases b <;> simp [siteScalar, diagonal]
    · change top (generator (num 2 + num 3)) a b = _
      rw [hh, num, num, hn, hn]
      fin_cases a <;> fin_cases b <;> simp [siteScalar, diagonal]
  · change top (generator (ann i * ann j + (ann i * ann j)ᴴ)) a b = _
    simpa only [one_smul, reduceCtorEq, ite_false] using he 1 i j
  · have hh := he (-Complex.I) i j
    simp only [reduceCtorEq, ite_false]
    exact hh

private lemma top_hop : top (generator hop) = -swapSites := by
  ext a b
  have hn (i j : Fin 4) : generator (cre i * ann j) (.inl a) (.inl b) =
      if i = b then (if a = j then 1 else 0) else 0 := by
    simpa [top, doubledField] using generator_pair (.inr i) (.inl j) (.inl a) (.inl b)
  have he (i j : Fin 4) : (cre i * ann j)ᴴ = cre j * ann i := by simp [ann]
  simp only [top, hop, conjTranspose_add, he, map_neg, map_add,
    Matrix.neg_apply, Matrix.add_apply, hn]
  fin_cases a <;> fin_cases b <;> norm_num [swapSites]

lemma fixed_normal (t : ℝ) (v : Source → ℝ) :
    top (generator ((fixedScope t).ham v)) =
    -(t : ℂ) • swapSites + siteScalar (v (.inl false)) (v (.inl true)) := by
  rw [ham, pot, map_add, map_sum]
  change top (generator (t • hop) + _) = _
  ext i j
  have he := congrFun (congrFun top_hop i) j
  simp only [top, Matrix.add_apply, Matrix.sum_apply, ← Complex.coe_smul,
    map_smul, Matrix.smul_apply, Matrix.neg_apply] at he ⊢
  simp_rw [he, ← show ∀ H : Op, top (generator H) i j =
    generator H (.inl i) (.inl j) from fun _ => rfl, top_source]
  fin_cases i <;> simp [siteScalar, diagonal]

variable {r q : ℝ}

def oddPart (B : Doubled) : Doubled := fun i j => B i j + B j.swap i.swap

private lemma hard {B : Doubled} (h : Root r q)
    (hz : B * defect (candidate q) = 0) : B * splitMatrix = (r : ℂ) • B := by
  rw [defect, root_defect h, Matrix.mul_smul, smul_eq_zero] at hz
  have he := hz.resolve_left (Complex.ofReal_ne_zero.mpr (div_pos h.pos (by norm_num)).ne')
  rw [weight, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul, Complex.ofReal_neg,
    neg_smul, ← sub_eq_add_neg, sub_eq_zero] at he
  have hr : (r : ℂ) * r = 26 := by exact_mod_cast (pow_two r ▸ h.sq)
  apply smul_right_injective _ (Complex.ofReal_ne_zero.mpr
    (left_ne_zero_of_mul h.pos.ne'))
  dsimp only
  rw [smul_smul (r : ℂ) (r : ℂ), hr]
  exact he.symm

private lemma recover_mix {B : Doubled} (hk : B * splitMatrix = (r : ℂ) • B) :
    mix B = ((r : ℂ) • top B - top B * ((5 : ℂ) • swapSites)) * cross := by
  conv at hk =>
    lhs
    arg 1
    rw [← fromBlocks_toBlocks B]
  conv at hk =>
    rhs
    arg 2
    rw [← fromBlocks_toBlocks B]
  rw [splitMatrix, fromBlocks_multiply, fromBlocks_smul, fromBlocks_inj] at hk
  have he : top B * ((5 : ℂ) • swapSites) + mix B * cross = (r : ℂ) • top B := hk.1
  rw [← he, add_sub_cancel_left, Matrix.mul_assoc, cross_sq, Matrix.mul_one]

private lemma off_diagonal {B : Doubled} (hc : Commute B (candidate q))
    (ho : oddPart B = 0) :
    top B * -pairs + mix B * (1 - normal q) =
      normal q * mix B + (-pairs) * (-(top B)ᵀ) := by
  have hd : B.toBlocks₂₂ = -(top B)ᵀ := by
    ext i j
    exact eq_neg_of_add_eq_zero_left (congrFun (congrFun ho (.inr i)) (.inr j))
  have he := hc.eq
  rw [← fromBlocks_toBlocks B, candidate, nambuMatrix, pairs_adj, normal_transpose,
    fromBlocks_multiply, fromBlocks_multiply, fromBlocks_inj, hd] at he
  exact he.2.1

private lemma force_zero (h : Root r q) {B : Doubled}
    (hk : B * splitMatrix = (r : ℂ) • B) (hc : Commute B (candidate q))
    (ho : oddPart B = 0) (hn : residual (top B) = 0) :
    top B = 0 := by
  let a := top B 0 0
  let b := top B 2 2
  have he : top B = siteScalar a b := sub_eq_zero.mp hn
  have hz := recover_mix hk
  rw [he] at hz
  have skew : mix B 0 3 + mix B 3 0 = 0 :=
    congrFun (congrFun ho (.inl 0)) (.inr 3)
  have heq := congrFun (congrFun (off_diagonal hc ho) 0) 1
  rw [hz] at skew
  rw [he, hz] at heq
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_four,
    Matrix.smul_apply, Matrix.neg_apply, Matrix.transpose_apply, smul_eq_mul] at skew heq
  norm_num [normal, siteScalar, pairs, onsite, swapSites, cross, diagonal, Matrix.one_apply]
    at skew heq
  have hpos : 0 < 13 / 5 + 2 * r * q := by linarith [h.pos]
  have hne : (13 / 5 + 2 * (r : ℂ) * q) ≠ 0 := by
    simpa using Complex.ofReal_ne_zero.mpr hpos.ne'
  have ha : a = 0 := by
    apply mul_left_cancel₀ hne
    linear_combination heq - (q : ℂ) * skew
  have hb : b = 0 := by
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (left_ne_zero_of_mul h.pos.ne'))
    rw [ha] at skew
    linear_combination -skew
  rw [he, ha, hb]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [siteScalar, diagonal]

lemma unique (h : Root r q) {B : Doubled}
    (hz : B * defect (candidate q) = 0) (hc : Commute B (candidate q))
    (ho : oddPart B = 0) (hn : residual (top B) = 0) : B = 0 := by
  have hk := hard h hz
  have ha := force_zero h hk hc ho hn
  have hb : mix B = 0 := by rw [recover_mix hk, ha, smul_zero, Matrix.zero_mul, sub_zero,
    Matrix.zero_mul]
  have hd : B.toBlocks₂₂ = 0 := by
    ext i j
    have he : B.toBlocks₂₂ i j + top B j i = 0 :=
      congrFun (congrFun ho (.inr i)) (.inr j)
    rwa [ha, Matrix.zero_apply, add_zero] at he
  change B.toBlocks₁₁ = 0 at ha
  change B.toBlocks₁₂ = 0 at hb
  rw [← fromBlocks_toBlocks B, ha, hb, hd] at hk ⊢
  rw [splitMatrix, fromBlocks_multiply, fromBlocks_smul, fromBlocks_inj] at hk
  have he := hk.2.2.2
  rw [Matrix.zero_mul, add_zero, smul_zero] at he
  have hy : B.toBlocks₂₁ = 0 := by
    simpa only [Matrix.mul_assoc, cross_sq, Matrix.mul_one, Matrix.zero_mul] using
      congrArg (fun A => A * cross) he
  rw [hy, fromBlocks_zero]

end
end DFT.Lattice.Bridge.PairedSites.Cooling
