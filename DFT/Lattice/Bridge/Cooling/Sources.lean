/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Cooling.Absolute

/-!
# Scalar site fields and the induced intersite pair source

## Main results

* `omega_exact` simplifies the nonzero absolute gap.
* `fields` gives the two scalar and three singlet coefficients on cooling.
* `nonzero` rules out a vanishing intersite field even at zero intersite pairing.
-/

namespace DFT.Lattice.Bridge.PairedSites.Cooling
open Matrix QM.ManyBody Nambu Pairing QM.Finite Filter Topology
open scoped Matrix.Norms.L2Operator ComplexOrder
noncomputable section

variable {r q t : ℝ}

theorem omega_exact (h : Root r q) (ht : 0 < t * r) :
    omegaGap t r q = 12 * |t| / Real.sqrt 10 := by
  have hs : slope r q ^ 2 = 1690 / 9 := by
    unfold slope
    linear_combination 2704 * h.eq + 169 / 25 * h.sq
  have hn : slope r q ≠ 0 := right_ne_zero_of_mul (slope_pos h ht).ne'
  have hb : 0 < Real.sqrt 10 := by positivity
  apply (sq_eq_sq₀ (omega_pos h ht).le (by positivity)).mp
  rw [omegaGap, mul_pow, div_pow, div_pow, mul_pow, sq_abs, Real.sq_sqrt (by norm_num), hs]
  ring

def singlet (a b k : ℝ) : Block :=
  !![0,-a,0,-k; a,0,k,0; 0,-k,0,-b; k,0,b,0]

def pairA (r q : ℝ) := 52 * (7 / 15) + 2 * r * q
def pairB (r q : ℝ) := 52 * (11 / 30) - 2 * r * q
def inter (r : ℝ) := 13 * r / 3

private lemma identity (r q : ℝ) :
    let U := (26 : ℂ) • (1 : Block) + (r : ℂ) • (5 : ℂ) • swapSites
    let V := (r : ℂ) • cross
    V - (U * -pairs + V * (1 - normal q)) - (normal q * V + -pairs * U) =
      singlet (pairA r q) (pairB r q) (inter r) := by
  intro U V
  ext i j
  unfold U V
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_four,
    Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.one_apply, normal, cross, swapSites, pairs, onsite, singlet,
      pairA, pairB, inter] <;> ring

lemma limit_pair (t r q : ℝ) :
    mix (limitGen t r q) =
      (t / slope r q : ℝ) • singlet (pairA r q) (pairB r q) (inter r) := by
  rw [← identity, ← Complex.coe_smul, limitGen, weight, splitMatrix, ← fromBlocks_one,
    fromBlocks_smul, fromBlocks_smul, fromBlocks_add, smul_zero, zero_add, candidate,
    nambuMatrix, normal_transpose, pairs_adj, fromBlocks_multiply, fromBlocks_multiply]
  rfl

def shiftA (r q : ℝ) := -26/3 - 10*r*q
def shiftB (r q : ℝ) := -52/3 - 10*r*q

theorem nonzero (h : Root r q) (ht : 0 < t * r) :
    let c := t / slope r q
    c * shiftA r q < 0 ∧ c * shiftB r q < 0 ∧ 0 < c * pairA r q ∧
    0 < c * pairB r q ∧ c * inter r ≠ 0 := by
  intro c
  have hc : 0 < c := pos_of_mul_pos_right (omega_pos h ht) (by norm_num : (0 : ℝ) ≤ 52)
  have he : 0 < r * q := h.pos
  have hl := h.eq
  refine ⟨mul_neg_of_pos_of_neg hc ?_, mul_neg_of_pos_of_neg hc ?_, mul_pos hc ?_,
    mul_pos hc ?_, mul_ne_zero hc.ne' ?_⟩
  · unfold shiftA; linarith
  · unfold shiftB; linarith
  · unfold pairA; linarith
  · unfold pairB; nlinarith
  · unfold inter; exact div_ne_zero (mul_ne_zero (by norm_num) (left_ne_zero_of_mul he.ne'))
      (by norm_num)

private lemma diagonal (t : ℝ) (v : Source → ℝ) :
    let B := generator ((fixedScope t).ham v)
    (top B 0 0).re = v (.inl false) ∧ (top B 2 2).re = v (.inl true) := by
  intro B
  unfold B
  rw [fixed_normal]
  simp [siteScalar, swapSites]

private lemma endpoint (t r q : ℝ) :
    let c := t / slope r q
    (top (limitGen t r q) 0 0).re = c * shiftA r q ∧
    (top (limitGen t r q) 2 2).re = c * shiftB r q := by
  intro c
  rw [limit_normal]
  by_cases hs : slope r q = 0
  · simp [c, hs]
  norm_num [shiftA, shiftB, c, siteScalar, swapSites, Complex.div_re, Complex.div_im,
    Complex.normSq_ofNat, Complex.mul_re, Complex.mul_im]
  field_simp
  ring_nf
  simp

/-- Site potentials and the effective pair source, with no choice of redundant coordinates. -/
theorem fields (h : Root r q) (ht : 0 < t * r) (w : ℝ → Source → ℝ)
    (hw : ∀ β : ℝ, 0 < β → Matches (gibbs ((fixedScope t).ham (w β)) β)) :
    let c := t / slope r q
    Tendsto (fun β => w β (.inl false)) atTop (𝓝 (c * shiftA r q)) ∧
    Tendsto (fun β => w β (.inl true)) atTop (𝓝 (c * shiftB r q)) ∧
    Tendsto (fun β => mix (generator ((fixedScope t).ham (w β)))) atTop
      (𝓝 (c • singlet (pairA r q) (pairB r q) (inter r))) := by
  intro c
  have hh := generator_limit h ht w hw
  have hd (i : Fin 4) : Continuous (fun B : Doubled => (top B i i).re) :=
    Complex.continuous_re.comp ((continuous_apply _).comp (continuous_apply _))
  have hm : Continuous mix := continuous_pi fun _ =>
    continuous_pi fun _ => (continuous_apply _).comp (continuous_apply _)
  rw [← (endpoint t r q).1, ← (endpoint t r q).2, ← limit_pair]
  exact ⟨((hd 0).continuousAt.tendsto.comp hh).congr (fun β => (diagonal t (w β)).1),
    ((hd 2).continuousAt.tendsto.comp hh).congr (fun β => (diagonal t (w β)).2),
    hm.continuousAt.tendsto.comp hh⟩

end
end DFT.Lattice.Bridge.PairedSites.Cooling
