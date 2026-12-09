/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.ManyBody.Lattice.FluxPhaseMirror
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Periodic plaquettes and winding flux

On a two-leg cylinder the longitudinal mirror cuts every square, including the
closing square. A winding loop is an additional cycle. On an even square torus
the two seam signs specify the two winding loops independently.

## Main results

* `cylindricalLadder_flux_minimum` optimizes all plaquettes of the periodic ladder.
* `torus_plaquette_phase` and `torus_winding_phases` compute the two-dimensional
  canonical gauge including the seams.
-/

namespace QM.ManyBody

open Matrix Complex Finset

private abbrev RingSites (n : ℕ) := Fin (n + 3)

/-- Hoppings along a circle of at least three sites, including the closing bond. -/
def ringLegHop {n : ℕ} (t : RingSites n → ℂ) : Matrix (RingSites n) (RingSites n) ℂ :=
  let F : Matrix (RingSites n) (RingSites n) ℂ :=
    of fun i j => if j = finRotate _ i then t i else 0
  F + Fᴴ

private lemma ring_step {n : ℕ} (i : RingSites n) :
    finRotate _ i ≠ i ∧ finRotate _ (finRotate _ i) ≠ i := by
  have step (j : RingSites n) : (finRotate _ j).val =
      if j.val = n + 2 then 0 else j.val + 1 := by
    rw [coe_finRotate]
    simp [Fin.ext_iff]
  constructor <;> intro he <;> have he' := congrArg Fin.val he <;>
    simp only [step] at he' <;> split_ifs at he' <;> omega

private lemma ringLegHop_hermitian {n : ℕ} (t : RingSites n → ℂ) : (ringLegHop t).IsHermitian := by
  simp [ringLegHop, IsHermitian, conjTranspose_add, add_comm]

private lemma ringLegHop_diag {n : ℕ} (t : RingSites n → ℂ) (i) : ringLegHop t i i = 0 := by
  simp [ringLegHop]

private lemma ringLegHop_forward {n : ℕ} (t : RingSites n → ℂ) (i) :
    ringLegHop t i (finRotate _ i) = t i := by
  simp only [ringLegHop, Matrix.add_apply, of_apply, conjTranspose_apply,
    ite_eq_right (ring_step i).2.symm, star_zero, add_zero, ↓reduceIte]

private lemma ringLegHop_moduli {n : ℕ} {a b : RingSites n → ℂ} (h : ∀ i, ‖a i‖ = ‖b i‖) :
    ringLegHop a ∈ hoppingModuli (ringLegHop b) := by
  refine ⟨ringLegHop_hermitian _, fun i j => ?_⟩
  by_cases hf : j = finRotate _ i
  · subst j; simpa only [ringLegHop_forward] using h i
  · simp only [ringLegHop, Matrix.add_apply, of_apply, conjTranspose_apply, ite_eq_right hf,
      zero_add,
      norm_star]
    split_ifs <;> simp only [h]

/-- At fixed matching leg moduli, a global minimizer has π flux through every occupied
square on the two-leg cylinder, including the square across the seam. The optimization
ranges over all winding phases on both legs. -/
theorem cylindricalLadder_flux_minimum {n : ℕ} (t r : RingSites n → ℂ) :
    ∃ D ∈ hoppingModuli (ringLegHop t),
      (∀ a b s : RingSites n → ℂ, (∀ i, ‖a i‖ = ‖t i‖) → (∀ i, ‖b i‖ = ‖t i‖) →
        (∀ i, ‖s i‖ = ‖r i‖) → fermiSeaEnergy (reflectedHop D r) ≤
          fermiSeaEnergy (mirrorHop (ringLegHop a) (ringLegHop b) s)) ∧
      ∀ i, mirrorCircuitProduct (reflectedHop D r) ![i, finRotate _ i] =
        -(‖r i‖ * ‖r (finRotate _ i)‖ * ‖t i‖ ^ 2 : ℝ) := by
  obtain ⟨D, hD, hmin⟩ := exists_mirror_flux_minimum (ringLegHop t) r
    (ringLegHop_hermitian _) (ringLegHop_diag _)
  refine ⟨D, hD, fun a b s ha hb => hmin _ (ringLegHop_moduli ha) _ (ringLegHop_moduli hb) s, ?_⟩
  intro i
  have h := mirror_circuit_product D hD.1 r ![i, finRotate _ i]
  simpa [Fin.prod_univ_one, hD.2, ringLegHop_forward, Fin.last, -finRotate_apply] using h

/-- Seam sign for a winding cycle of length `2*(n+1)`. -/
def windingSeam (n : ℕ) (i : Fin ((n + 1) * 2)) : ℝ :=
  if i.val = (n + 1) * 2 - 1 then (-1) ^ n else 1

/-- Horizontal and vertical oriented unit hoppings of a canonical periodic square lattice. -/
def torusHorizontal {n m : ℕ} (i : Fin ((n + 1) * 2)) (_j : Fin ((m + 1) * 2)) : ℝ :=
  windingSeam n i

def torusVertical {n m : ℕ} (i : Fin ((n + 1) * 2)) (j : Fin ((m + 1) * 2)) : ℝ :=
  (-1) ^ i.val * windingSeam m j

private lemma seam_sq (n : ℕ) (i : Fin ((n + 1) * 2)) : windingSeam n i ^ 2 = 1 := by
  simp only [windingSeam]
  split_ifs
  · rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
  · norm_num

private lemma alternating_step {n : ℕ} (i : Fin ((n + 1) * 2)) :
    (-1 : ℝ) ^ (finRotate _ i).val = -((-1) ^ i.val) := by
  have he : (finRotate _ i).val = if i.val = 2 * n + 1 then 0 else i.val + 1 := by
    rw [finRotate_apply, Fin.val_add_one]
    congr 1
    simp [Fin.ext_iff]
    omega
  rw [he]
  split_ifs with h
  · rw [h, pow_add, pow_mul]
    norm_num
  · simp [pow_succ]

/-- Every elementary plaquette, including a plaquette wrapping either seam, has flux π. -/
theorem torus_plaquette_phase {n m : ℕ} (i : Fin ((n + 1) * 2)) (j : Fin ((m + 1) * 2)) :
    torusHorizontal i j * torusVertical (finRotate _ i) j *
      torusHorizontal i (finRotate _ j) * torusVertical i j = -1 := by
  simp only [torusHorizontal, torusVertical, alternating_step]
  have hs : ((-1 : ℝ) ^ i.val) ^ 2 = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
  linear_combination - ((-1 : ℝ) ^ i.val) ^ 2 * (windingSeam m j) ^ 2 * seam_sq n i -
    ((-1 : ℝ) ^ i.val) ^ 2 * seam_sq m j - hs

private lemma prod_seam (n : ℕ) : ∏ i, windingSeam n i = (-1 : ℝ) ^ n := by
  let last : Fin ((n + 1) * 2) := ⟨(n + 1) * 2 - 1, by omega⟩
  have he (i : Fin ((n + 1) * 2)) : windingSeam n i = if i = last then (-1 : ℝ) ^ n else 1 := by
    simp [windingSeam, last, Fin.ext_iff]
  simp [he]

/-- Winding signs in the horizontal and vertical directions are fixed separately.
For length `2k` the sign is `(-1)^(k-1)`. -/
theorem torus_winding_phases {n m : ℕ} (i : Fin ((n + 1) * 2)) (j : Fin ((m + 1) * 2)) :
    (∏ x : Fin ((n + 1) * 2), torusHorizontal x j) = (-1 : ℝ) ^ n ∧
      (∏ y : Fin ((m + 1) * 2), torusVertical i y) = (-1 : ℝ) ^ m := by
  constructor
  · exact prod_seam n
  · simp only [torusVertical, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, prod_seam]
    rw [← pow_mul, ← Nat.mul_assoc, Nat.mul_comm _ 2, pow_mul]
    norm_num

/-- The reflection iteration for a finite set of flux constraints. A cut through a
defective circuit repairs it in both copies. On the other circuits the two copies use
at most the defects of the original circuit and its reflected partner. The face
permutation can depend on the chosen cut. -/
theorem exists_flux_minimum_of_reflections {X F : Type*} [Finite F] (E : X → ℝ)
    (defect : X → F → ℕ) (hmin : ∃ x, ∀ y, E x ≤ E y)
    (cut : ∀ x f, 0 < defect x f → ∃ l r : X, ∃ ρ : Equiv.Perm F,
      E l + E r ≤ 2 * E x ∧ defect l f = 0 ∧ defect r f = 0 ∧
        ∀ g, g ≠ f → defect l g + defect r g ≤ defect x g + defect x (ρ g)) :
    ∃ x, (∀ y, E x ≤ E y) ∧ ∀ f, defect x f = 0 := by
  classical
  let _ := Fintype.ofFinite F
  let count := fun x => ∑ f, defect x f
  let P := fun k : ℕ => ∃ x, (∀ y, E x ≤ E y) ∧ count x = k
  have hex : ∃ k, P k := by obtain ⟨x, hx⟩ := hmin; exact ⟨_, x, hx, rfl⟩
  obtain ⟨x, hx, hc⟩ := Nat.find_spec hex
  refine ⟨x, hx, fun f => ?_⟩
  by_contra hb
  obtain ⟨l, r, ρ, he, hl, hr, hpair⟩ := cut x f (Nat.pos_of_ne_zero hb)
  have hel : E l = E x := by linarith [hx l, hx r]
  have her : E r = E x := by linarith [hx l, hx r]
  have least (y : X) (hy : E y = E x) : count x ≤ count y := by
    rw [hc]
    exact Nat.find_min' hex ⟨y, fun z => hy.trans_le (hx z), rfl⟩
  have hlt : ∑ g, (defect l g + defect r g) < ∑ g, (defect x g + defect x (ρ g)) := by
    apply Finset.sum_lt_sum
    · intro g _
      by_cases hg : g = f
      · subst g; simp [hl, hr]
      · exact hpair g hg
    · exact ⟨f, mem_univ _, by rw [hl, hr]; omega⟩
  rw [sum_add_distrib, sum_add_distrib, Equiv.sum_comp ρ (defect x)] at hlt
  change count l + count r < count x + count x at hlt
  have := least l hel
  have := least r her
  omega

end QM.ManyBody
