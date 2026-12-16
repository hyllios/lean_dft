/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Finite.Bands.Boundary.Locality

/-!
# A dimerized chain with an adjustable end bond

Cell indices run from zero to N. The final strong bond
has weight w, zero for an open chain and one for a ring.
A local potential is applied only at the first A site.

## Main results

* `action` expresses the recurrence at a general site.
* `hermitian` allows arbitrary real hopping and field.
-/

namespace QM.Finite.Bands.Boundary

noncomputable section
open Matrix Real QM.Finite
open scoped InnerProductSpace

namespace SSH

variable {N : ℕ} {r w h e : ℝ}

abbrev Site (N : ℕ) := Bool × Fin (N + 1)
abbrev Mat (N : ℕ) := Matrix (Site N) (Site N) ℂ

def a (j : Fin (N + 1)) : Site N := (false,j)
def b (j : Fin (N + 1)) : Site N := (true,j)

def prev : Fin (N + 1) → Fin (N + 1) := Fin.cases (Fin.last N) Fin.castSucc
def next : Fin (N + 1) → Fin (N + 1) := Fin.lastCases 0 Fin.succ

def weak (x : Site N) : Site N := (!x.1,x.2)

def strong (x : Site N) : Site N :=
  if x.1 then a (next x.2) else b (prev x.2)

def seam (w : ℝ) (x : Site N) :=
  if x = a 0 ∨ x = b (Fin.last N) then w else 1

def field (h : ℝ) (x : Site N) := if x = a 0 then h else 0

def chain (N : ℕ) (r w h : ℝ) : Mat N := fun x y =>
  (if y = weak x then (r : ℂ) else 0) +
  (if y = strong x then (seam w x : ℂ) else 0) +
  (if y = x then (field h x : ℂ) else 0)

lemma pairs (x : Site N) : strong (strong x) = x ∧ seam w (strong x) = seam w x := by
  rcases x with ⟨_|_,i⟩
  · cases i using Fin.cases <;> simp [strong,prev,next,seam,a,b]
  · cases i using Fin.lastCases <;> simp [strong,prev,next,seam,a,b]

theorem action (v : Site N → ℂ) (x : Site N) :
    (chain N r w h *ᵥ v) x =
      r * v (weak x) + seam w x * v (strong x) + field h x * v x := by
  simp [chain,Matrix.mulVec,dotProduct,add_mul,ite_mul,Finset.sum_add_distrib]

theorem hermitian (N : ℕ) (r w h : ℝ) : (chain N r w h).IsHermitian := by
  ext x y
  have hw : Function.Involutive (weak (N := N)) := fun i => by simp [weak]
  have hs : Function.Involutive (strong (N := N)) := fun i => (pairs (w := w) i).1
  have h₁ : x = weak y ↔ y = weak x := by rw [← hw.eq_iff]; exact eq_comm
  have h₂ : x = strong y ↔ y = strong x := by rw [← hs.eq_iff]; exact eq_comm
  simp only [Matrix.conjTranspose_apply,chain,star_add,apply_ite,star_zero,
    Complex.star_def,Complex.conj_ofReal,h₁,h₂]
  by_cases hy : y = strong x
  · rw [hy,(pairs (w := w) x).2]
    have hz : x ≠ strong x := by rcases x with ⟨_|_,i⟩ <;> simp [strong,a,b]
    simp [hz,Ne.symm hz]
  · simp only [ite_eq_right hy,add_zero]
    by_cases hz : x = y
    · subst y; simp
    · simp [hz,Ne.symm hz]

end SSH

end

end QM.Finite.Bands.Boundary
