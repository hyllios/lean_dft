/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.Bose.BoxResponse
import QM.Finite.ThermalPerturbation

/-!
# Plane-wave cutoffs of the thermal Bose response

## Main results

* `occupation_deriv` differentiates the matrix Bose function, including repeated energies.
* `cutoff_limit` takes the limit of finite density derivatives at each momentum.
-/

noncomputable section

namespace DFT.Continuum.Torus.Bose.Box

open ForMathlib QM.ManyBody.BoseMode Filter Topology Real

variable {D : ℕ} {β c g : ℝ}

open Matrix QM.Finite
open scoped Matrix.Norms.L2Operator

private lemma weight_identity (hb : 0 < β) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    depletion β x * thermalWeight (-β) x y * depletion β y = -boseWeight β x y := by
  have hx' := depletion_den_pos hb hx
  have hy' := depletion_den_pos hb hy
  by_cases h : x = y
  · subst y
    simp only [thermalWeight, boseWeight, ↓reduceIte, neg_neg, depletion]
    field_simp
    ring
  · have := sub_ne_zero.mpr (Ne.symm h)
    simp only [thermalWeight, boseWeight, ite_eq_right h, neg_neg, depletion]
    field_simp
    ring

section MatrixFunction

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Analytic continuation near zero coupling of the finite occupation matrix. -/
def occupation (β : ℝ) (E : d → ℝ) (V : Matrix d d ℂ) (z : ℂ) :=
  Ring.inverse (NormedSpace.exp ((β : ℂ) • (diagonal (fun i ↦ (E i : ℂ)) + z • V)) - 1)

private def denominator (hb : 0 < β) {E : d → ℝ} (hE : ∀ i, 0 < E i) :
    (Matrix d d ℂ)ˣ where
  val := diagonal fun i ↦ ((Real.exp (β * E i) - 1 : ℝ) : ℂ)
  inv := diagonal fun i ↦ (depletion β (E i) : ℂ)
  val_inv := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    rw [← Complex.ofReal_mul, depletion, mul_inv_cancel₀ (depletion_den_pos hb (hE i)).ne',
      Complex.ofReal_one]
  inv_val := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    rw [← Complex.ofReal_mul, depletion, inv_mul_cancel₀ (depletion_den_pos hb (hE i)).ne',
      Complex.ofReal_one]

/-- Derivative of the Bose occupation matrix around a diagonal Hamiltonian. -/
theorem occupation_deriv (hb : 0 < β) {E : d → ℝ} (hE : ∀ i, 0 < E i)
    (V : Matrix d d ℂ) (i j : d) :
    HasDerivAt (fun z ↦ occupation β E V z i j)
      (-(boseWeight β (E i) (E j) : ℂ) * V i j) 0 := by
  let H := diagonal (fun k ↦ (E k : ℂ))
  let F := fun z : ℂ ↦ NormedSpace.exp ((β : ℂ) • (H + z • V)) - 1
  have hF : HasDerivAt F (-matsubaraInsertion H V 1 (-β)) 0 := by
    simpa only [F, Complex.ofReal_neg, neg_neg] using
      (hasDerivAt_thermalEvolution H V (-β)).sub_const 1
  have he : F 0 = ↑(denominator hb hE) := by
    simp only [F, H, zero_smul, add_zero, ← diagonal_smul, Matrix.exp_diagonal]
    change _ = Matrix.diagonal (fun k ↦ ((Real.exp (β * E k) - 1 : ℝ) : ℂ))
    rw [← diagonal_one, diagonal_sub]
    congr 1
    funext k
    simp [← Complex.exp_eq_exp_ℂ, Complex.ofReal_exp]
  have hi := hasFDerivAt_ringInverse (𝕜 := ℂ) (denominator hb hE)
  rw [← he] at hi
  have hd := hi.comp_hasDerivAt 0 hF
  let L := (entryLinearMap ℂ ℂ i j).toContinuousLinearMap
  have h := (L.hasFDerivAt.comp_hasDerivAt 0 hd)
  simp only [neg_apply, ContinuousLinearMap.mulLeftRight_apply,
    Matrix.mul_neg, Matrix.neg_mul, neg_neg] at h
  let B := diagonal fun k ↦ (depletion β (E k) : ℂ)
  change HasDerivAt (fun z ↦ occupation β E V z i j)
    ((B * matsubaraInsertion H V 1 (-β) * B) i j) 0 at h
  rw [mul_diagonal, diagonal_mul, matsubaraInsertion_one_diagonal] at h
  convert h using 1
  rw [← Complex.ofReal_neg, ← weight_identity hb (hE i) (hE j)]
  push_cast
  ring

end MatrixFunction


/-- Both momenta in the matrix element must lie inside the same cutoff. -/
def pairs (q : Mom D) (S : Finset (Mom D)) := S.filter fun p ↦ p - q ∈ S

private def leftIndex {q : Mom D} {S : Finset (Mom D)} (p : pairs q S) : S :=
  ⟨p.val, (Finset.mem_filter.mp p.property).1⟩

private def rightIndex {q : Mom D} {S : Finset (Mom D)} (p : pairs q S) : S :=
  ⟨p.val - q, (Finset.mem_filter.mp p.property).2⟩

/-- Fourier coefficient of the thermal density for a projected local potential. -/
def cutoffDensity (β c g : ℝ) (V : Fn D) (q : Mom D) (S : Finset (Mom D)) (z : ℂ) :=
  ∑ p : pairs q S, occupation β (fun i : S ↦ energy c g i.val)
    (fun i j ↦ V (i.val - j.val)) z (leftIndex p) (rightIndex p)

theorem cutoff_deriv (hb : 0 < β) (hc : 0 < c) (hg : 0 < g)
    (V : Fn D) (q : Mom D) (S : Finset (Mom D)) :
    HasDerivAt (cutoffDensity β c g V q S)
      (-(↑(∑ p ∈ pairs q S, kernel β c g q p) : ℂ) * V q) 0 := by
  rw [← Finset.sum_coe_sort, Complex.ofReal_sum, ← Finset.sum_neg_distrib, Finset.sum_mul]
  unfold cutoffDensity
  refine HasDerivAt.fun_sum fun p _ ↦ ?_
  have h := occupation_deriv hb (fun i : S ↦ energy_pos hc hg i.val)
    (fun i j ↦ V (i.val - j.val)) (leftIndex p) (rightIndex p)
  simpa only [leftIndex, rightIndex, sub_sub_cancel, kernel] using h

private lemma pairs_exhaust (q : Mom D) : Tendsto (pairs q) atTop atTop := by
  refine tendsto_atTop.mpr fun S ↦ ?_
  filter_upwards [eventually_ge_atTop (S ∪ S.image (· - q))] with T h
  intro p hp
  exact Finset.mem_filter.mpr ⟨h (Finset.mem_union_left _ hp),
    h (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp))⟩

/-- Limit of finite derivatives. No exchange of differentiation with removal
of the cutoff is required. -/
theorem cutoff_limit (hD : D ≤ 3) (hb : 0 < β) (hc : 0 < c) (hg : 0 < g)
    (V : Fn D) (q : Mom D) :
    Tendsto (fun S ↦ deriv (cutoffDensity β c g V q S) 0) atTop
      (𝓝 (-(susceptibility β c g q : ℂ) * V q)) := by
  have h : Tendsto (fun S ↦ ∑ p ∈ pairs q S, kernel β c g q p)
      atTop (𝓝 (susceptibility β c g q)) :=
    (kernel_sum hD hb hc hg q).hasSum.comp (pairs_exhaust q)
  simp_rw [(cutoff_deriv hb hc hg V q _).deriv]
  exact ((Complex.continuous_ofReal.tendsto _).comp h).neg.mul_const _

end DFT.Continuum.Torus.Bose.Box
