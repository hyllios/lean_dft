/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.TDDFT.Existence
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# Geometric Kohn–Sham evolution of occupied orbitals

## Main results

* `effective_hermitian` and `horizontal` identify the Hermitian generator
  of the normal correction to the orbital velocities.
* `Evolves.projector` propagates orthonormality and the projector constraint.
* `Evolves.equation` gives the induced one-body equation.
* `Evolves.reverse_time` reverses the trajectory and changes the multiplier sign.
-/

namespace DFT.Lattice.TDDFT.Geometric
namespace KS

open Set Matrix Complex
noncomputable section

variable {V O L : Type*} {t s : ℝ}

/-- Entrywise real-time derivative of a rectangular complex matrix. -/
def D (A : ℝ → Matrix V O ℂ) (B : Matrix V O ℂ) (t : ℝ) :=
  ∀ i j, HasDerivAt (fun u => A u i j) (B i j) t

lemma D.adjoint {A : ℝ → Matrix V O ℂ} {B : Matrix V O ℂ} (h : D A B t) :
    D (fun u => (A u)ᴴ) Bᴴ t := fun i j => (h j i).star

lemma D.product [Fintype O] {A : ℝ → Matrix V O ℂ} {B : Matrix V O ℂ}
    {X : ℝ → Matrix O L ℂ} {Y : Matrix O L ℂ} (h : D A B t) (g : D X Y t) :
    D (fun u => A u * X u) (B * X t + A t * Y) t := by
  intro i j
  simp only [Matrix.add_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun k _ => (h i k).mul (g k j)

variable [Fintype V] [DecidableEq V] [Fintype O]

def occupied (Φ : Matrix V O ℂ) := Φ * Φᴴ

def potential (w : V → ℝ) : Matrix V V ℂ := diagonal fun i => (w i : ℂ)

/-- Geometric correction before multiplication by the imaginary unit. -/
def correction (P : Matrix V V ℂ) (w : V → ℝ) :=
  potential w * P - P * potential w

def effective (H P : Matrix V V ℂ) (w : V → ℝ) := H + I • correction P w

def generator (H P : Matrix V V ℂ) (w : V → ℝ) := (-I) • effective H P w

variable {H P : Matrix V V ℂ} {Φ : Matrix V O ℂ} {w : V → ℝ}

omit [Fintype V] in
lemma potential_hermitian (w : V → ℝ) : (potential w)ᴴ = potential w := by
  unfold potential
  rw [diagonal_conjTranspose]
  congr 1

lemma correction_apply (P : Matrix V V ℂ) (w : V → ℝ) (i j : V) :
    correction P w i j = ((w i : ℂ) - w j) * P i j := by
  simp only [correction, potential, Matrix.sub_apply, diagonal_mul, mul_diagonal]
  ring

theorem effective_hermitian (h : H.IsHermitian) (hp : P.IsHermitian) (w : V → ℝ) :
    (effective H P w).IsHermitian := by
  have hc : (correction P w)ᴴ = -correction P w := by
    simp only [correction, conjTranspose_sub, conjTranspose_mul, hp.eq,
      potential_hermitian, neg_sub]
  change (effective H P w)ᴴ = _
  rw [effective, conjTranspose_add, conjTranspose_smul, h.eq, hc]
  simp

lemma split (H P : Matrix V V ℂ) (w : V → ℝ) :
    generator H P w = (-I) • H + correction P w := by
  simp [generator, effective, smul_add, smul_smul]

lemma skew (h : H.IsHermitian) (hp : P.IsHermitian) (w : V → ℝ) :
    (generator H P w)ᴴ = -generator H P w := by
  unfold generator
  rw [conjTranspose_smul, (effective_hermitian h hp w).eq]
  simp

omit [Fintype V] [DecidableEq V] in
lemma occupied_hermitian (Φ : Matrix V O ℂ) : (occupied Φ).IsHermitian :=
  isHermitian_mul_conjTranspose_self Φ

variable [DecidableEq O]

omit [DecidableEq V] in
lemma fixes (ho : Φᴴ * Φ = 1) : occupied Φ * Φ = Φ := by
  rw [occupied, Matrix.mul_assoc, ho, Matrix.mul_one]

theorem horizontal (ho : Φᴴ * Φ = 1) (H : Matrix V V ℂ) (w : V → ℝ) :
    generator H (occupied Φ) w * Φ =
      (-I) • (H * Φ) + (1 - occupied Φ) * (potential w * Φ) := by
  rw [split, Matrix.add_mul, Matrix.smul_mul, correction, Matrix.sub_mul,
    Matrix.mul_assoc, fixes ho, Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul]

variable {J : Set ℝ} {h : ℝ → Matrix V V ℂ} {f : ℝ → V → ℝ}
  {φ : ℝ → Matrix V O ℂ}

/-- The differential equation does not assume that any orbital stays normalized. -/
structure Evolves (J : Set ℝ) (h : ℝ → Matrix V V ℂ) (f : ℝ → V → ℝ)
    (φ : ℝ → Matrix V O ℂ) : Prop where
  hermitian : ∀ t ∈ J, (h t).IsHermitian
  motion : ∀ t ∈ J, D φ (generator (h t) (occupied (φ t)) (f t) * φ t) t

theorem Evolves.projector (g : Evolves J h f φ) (ho : IsOpen J) (hc : IsPreconnected J)
    (hs : s ∈ J) (h0 : (φ s)ᴴ * φ s = 1) (ht : t ∈ J) :
    (φ t)ᴴ * φ t = 1 ∧ occupied (φ t) * occupied (φ t) = occupied (φ t) := by
  have hd (u : ℝ) (hu : u ∈ J) : D (fun v => (φ v)ᴴ * φ v) 0 u := by
    have H := (g.motion u hu).adjoint.product (g.motion u hu)
    rw [conjTranspose_mul, skew (g.hermitian u hu) (occupied_hermitian _),
      Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_neg, neg_add_cancel] at H
    exact H
  have hh : (φ t)ᴴ * φ t = 1 := by
    rw [← h0]
    ext i j
    exact ho.is_const_of_deriv_eq_zero hc
      (f := fun u => ((φ u)ᴴ * φ u) i j)
      (fun u hu => (hd u hu i j).differentiableAt.differentiableWithinAt)
      (fun u hu => (hd u hu i j).deriv) ht hs
  refine ⟨hh, ?_⟩
  rw [show occupied (φ t) * occupied (φ t) =
    occupied (φ t) * (φ t * (φ t)ᴴ) from rfl, ← Matrix.mul_assoc, fixes hh]
  rfl

omit [DecidableEq O] in
theorem Evolves.equation (g : Evolves J h f φ) (ht : t ∈ J) :
    let P := occupied (φ t)
    let G := generator (h t) P (f t)
    D (fun u => occupied (φ u)) (G * P - P * G) t := by
  have H := (g.motion t ht).product (g.motion t ht).adjoint
  rw [conjTranspose_mul, skew (g.hermitian t ht) (occupied_hermitian _),
    Matrix.mul_assoc, Matrix.mul_neg, Matrix.mul_neg, ← sub_eq_add_neg,
    ← Matrix.mul_assoc (φ t)] at H
  exact H

/-- Spinless time reversal in a real site basis. -/
def reverse (A : ℝ → Matrix V O ℂ) (t : ℝ) :=
  (A (-t)).map (starRingEnd ℂ)

omit [Fintype V] [DecidableEq V] [DecidableEq O] in
lemma reverse_occupied (φ : ℝ → Matrix V O ℂ) (t : ℝ) :
    occupied (reverse φ t) = (occupied (φ (-t))).map (starRingEnd ℂ) := by
  rw [occupied, occupied, Matrix.map_mul]
  rfl

omit [DecidableEq O] in
lemma reverse_generator (H P : Matrix V V ℂ) (w : V → ℝ) :
    generator (H.map (starRingEnd ℂ)) (P.map (starRingEnd ℂ)) (-w) =
      -(generator H P w).map (starRingEnd ℂ) := by
  rw [split, split]
  ext i j
  simp [Matrix.map_apply, correction_apply]
  ring

omit [DecidableEq O] in
theorem Evolves.reverse_time (g : Evolves J h f φ) :
    Evolves {t | -t ∈ J} (reverse h) (fun u => -f (-u)) (reverse φ) := by
  constructor
  · intro u hu
    change ((h (-u))ᴴ).map (starRingEnd ℂ) = _
    rw [(g.hermitian _ hu).eq]
    rfl
  · intro u hu
    rw [reverse_occupied, show reverse h u = (h (-u)).map (starRingEnd ℂ) from rfl,
      reverse_generator, Matrix.neg_mul,
      show reverse φ u = (φ (-u)).map (starRingEnd ℂ) from rfl, ← Matrix.map_mul]
    intro i j
    have H := ((g.motion _ hu i j).star).scomp u (hasDerivAt_id' u).neg
    simp only [neg_one_smul, Function.comp_def] at H
    exact H

omit [Fintype V] [DecidableEq V] [DecidableEq O] in
theorem reverse_density (φ : ℝ → Matrix V O ℂ) (t : ℝ) (i : V) :
    occupied (reverse φ t) i i = occupied (φ (-t)) i i := by
  rw [reverse_occupied]
  exact congrArg (fun M => M i i) (occupied_hermitian (φ (-t))).eq

end
end KS

end DFT.Lattice.TDDFT.Geometric
