/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.TDDFT.Existence

/-!
# Geometric lattice TDDFT: projection of the free velocity

Real coordinates for complex states, as in `Dynamics`. Distances use the
physical sum of squared amplitudes, independent of the ambient product norm.

## Main results

* `projection` proves the Pythagorean identity even at a singular Gram matrix.
* `closest` proves uniqueness of the nearest compatible velocity.
* `multiplier_iff` solves the normal equations at a regular state.
-/

namespace DFT.Lattice.TDDFT.Geometric

open Matrix

noncomputable section

/-- Real and imaginary amplitudes. -/
abbrev State (C : Type*) := (C → ℝ) × (C → ℝ)

variable {C V : Type*} [Fintype C] [Fintype V]

/-- Real scalar product of complex states. -/
def pair (x y : State C) : ℝ := x.1 ⬝ᵥ y.1 + x.2 ⬝ᵥ y.2

/-- The diagonal density operator in real coordinates. -/
def act (d : C → ℝ) (x : State C) : State C := (d * x.1, d * x.2)

/-- Half the density velocity. -/
def half (n : V → C → ℝ) (x u : State C) : V → ℝ :=
  fun i => pair (act (n i) x) u

/-- Real Gram matrix of the constraint normals. -/
def gram (n : V → C → ℝ) (x : State C) : Matrix V V ℝ :=
  fun i j => half n x (act (n j) x) i

/-- Normal combination with real coefficients. -/
def normal (n : V → C → ℝ) (x : State C) (w : V → ℝ) : State C :=
  act (fun c => ∑ i, w i * n i c) x

/-- Defect in the prescribed half-velocity. -/
def defect (n : V → C → ℝ) (x u : State C) (s : V → ℝ) : V → ℝ :=
  fun i => s i / 2 - half n x u i

/-- The affine constraint on the velocity. -/
def Fits (n : V → C → ℝ) (x u : State C) (s : V → ℝ) : Prop :=
  ∀ i, 2 * half n x u i = s i

variable (n : V → C → ℝ) (x u v : State C) (w : V → ℝ)

lemma pair_comm (a b : State C) : pair a b = pair b a := by
  simp only [pair, dotProduct_comm a.1, dotProduct_comm a.2]

lemma pair_add (a b c : State C) : pair a (b + c) = pair a b + pair a c := by
  simp only [pair, Prod.fst_add, Prod.snd_add, dotProduct_add]
  ring

lemma pair_sub (a b c : State C) : pair a (b - c) = pair a b - pair a c := by
  simp only [pair, Prod.fst_sub, Prod.snd_sub, dotProduct_sub]
  ring

private lemma square_sum_nonneg (a : C → ℝ) : 0 ≤ a ⬝ᵥ a :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

lemma pair_self_nonneg (a : State C) : 0 ≤ pair a a := by
  exact add_nonneg (square_sum_nonneg _) (square_sum_nonneg _)

lemma pair_self_eq_zero (a : State C) : pair a a = 0 ↔ a = 0 := by
  rw [pair, add_eq_zero_iff_of_nonneg (square_sum_nonneg _) (square_sum_nonneg _),
    dotProduct_self_eq_zero, dotProduct_self_eq_zero]
  exact ⟨fun h => Prod.ext h.1 h.2, by rintro rfl; exact ⟨rfl, rfl⟩⟩

private lemma normal_dot (a b : C → ℝ) :
    ((fun c => ∑ i, w i * n i c) * a) ⬝ᵥ b =
      ∑ i, w i * ((n i * a) ⬝ᵥ b) := by
  simp only [dotProduct, Pi.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

lemma normal_pair : pair (normal n x w) u = w ⬝ᵥ half n x u := by
  unfold half normal act pair
  dsimp only
  rw [normal_dot, normal_dot]
  simp only [dotProduct, mul_add, Finset.sum_add_distrib]

lemma half_normal : half n x (normal n x w) = gram n x *ᵥ w := by
  funext i
  change pair _ _ = _
  rw [pair_comm, normal_pair]
  simp only [mulVec, dotProduct, gram, half]
  exact Finset.sum_congr rfl fun j _ => by rw [pair_comm, mul_comm]

lemma fits_iff (s : V → ℝ) :
    Fits n x (u + normal n x w) s ↔ gram n x *ᵥ w = defect n x u s := by
  rw [← half_normal, funext_iff]
  unfold Fits half defect
  simp only [half, pair_add]
  exact forall_congr' fun i => by constructor <;> intro h <;> linarith

/-- Squared change from the original velocity. -/
def cost (u v : State C) := pair (v - u) (v - u)

variable {n x u v w} {s : V → ℝ}

/-- Orthogonal decomposition for every attainable rate, with arbitrary rank. -/
theorem projection (hw : gram n x *ᵥ w = defect n x u s) (hv : Fits n x v s) :
    cost u v = cost u (u + normal n x w) + cost (u + normal n x w) v := by
  let p := u + normal n x w
  have hp : Fits n x p s := (fits_iff ..).mpr hw
  have hz : half n x (v - p) = 0 := by
    funext i
    change pair _ _ = 0
    rw [pair_sub]
    change half n x v i - half n x p i = 0
    linarith [hv i, hp i]
  have ho : pair (p - u) (v - p) = 0 := by
    rw [show p - u = normal n x w by simp [p], normal_pair, hz, dotProduct_zero]
  change cost u v = cost u p + cost p v
  unfold cost
  rw [show v - u = v - p + (p - u) by abel, pair_add, pair_comm _ (v - p),
    pair_comm _ (p - u), pair_add, pair_add, pair_comm (v - p) (p - u), ho]
  ring

/-- The closest compatible velocity is unique, even if the multiplier is not. -/
theorem closest (hw : gram n x *ᵥ w = defect n x u s) (hv : Fits n x v s) :
    cost u (u + normal n x w) ≤ cost u v ∧
    (cost u v = cost u (u + normal n x w) ↔ v = u + normal n x w) := by
  rw [projection hw hv]
  exact ⟨le_add_of_nonneg_right (pair_self_nonneg _), by
    rw [add_eq_left, cost, pair_self_eq_zero, sub_eq_zero]⟩

variable [DecidableEq V]

/-- At a regular point the real multiplier is obtained by Gram inversion. -/
def multiplier (n : V → C → ℝ) (x u : State C) (s : V → ℝ) : V → ℝ :=
  (gram n x)⁻¹ *ᵥ defect n x u s

theorem multiplier_iff (hd : (gram n x).det ≠ 0) :
    gram n x *ᵥ w = defect n x u s ↔ w = multiplier n x u s := by
  have h := isUnit_iff_ne_zero.mpr hd
  constructor
  · intro hw
    rw [multiplier, ← hw, mulVec_mulVec, nonsing_inv_mul _ h, one_mulVec]
  · rintro rfl
    rw [multiplier, mulVec_mulVec, mul_nonsing_inv _ h, one_mulVec]

end

end DFT.Lattice.TDDFT.Geometric
