/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.KohnSham.Transfer.Sharp

/-!
# Neighboring sector supports

At an integer contact with both neighboring chords supported,
the chemical potentials form precisely the interval between
the two one-particle differences.

## Main results

* `chemical_iff` identifies the interval without a differentiability assumption.
* `intersects` equates its overlap with nonnegative transfer costs.
-/

namespace DFT.Lattice.KohnSham.Transfer

noncomputable section
open Finset

variable {ι : Type*} [Fintype ι] {M N : ℕ} {a b μ ν e : ℝ}

variable {A : Data M} {B : Data N} {i : Sector M} {k : Sector N}

structure Adjacent (A : Data M) (i : Sector M) where
  prev : Sector M
  succ : Sector M
  left : num prev = num i - 1
  right : num succ = num i + 1
  lower : Tilt num A (num i) (A i) (A i - A prev)
  upper : Tilt num A (num i) (A i) (A succ - A i)

def back (h : Adjacent A i) := A i - A h.prev
def ahead (h : Adjacent A i) := A h.succ - A i

lemma ordered (h : Adjacent A i) : back h ≤ ahead h := by
  have hh := h.lower h.succ
  rw [h.right] at hh
  unfold back ahead
  linarith

theorem chemical_iff (h : Adjacent A i) (μ : ℝ) :
    Tilt num A (num i) (A i) μ ↔ μ ∈ Set.Icc (back h) (ahead h) := by
  constructor
  · intro hm
    have hl := hm h.prev
    have hr := hm h.succ
    rw [h.left] at hl
    rw [h.right] at hr
    unfold back ahead
    exact ⟨by linarith,by linarith⟩
  intro hm j
  rcases le_total (num j) (num i) with hl|hr
  · exact (add_le_add le_rfl (mul_le_mul_of_nonpos_right hm.1
      (sub_nonpos.mpr hl))).trans (h.lower j)
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right hm.2
    (sub_nonneg.mpr hr))).trans (h.upper j)

def Overlap (h : Adjacent A i) (g : Adjacent B k) :=
  ∃ μ, μ ∈ Set.Icc (back h) (ahead h) ∧ μ ∈ Set.Icc (back g) (ahead g)

theorem intersects (h : Adjacent A i) (g : Adjacent B k) :
    Overlap h g ↔ back h - ahead g ≤ 0 ∧ 0 ≤ ahead h - back g := by
  constructor
  · rintro ⟨μ,⟨hl,hr⟩,⟨hu,hv⟩⟩
    exact ⟨by linarith,by linarith⟩
  rintro ⟨hl,hr⟩
  exact ⟨max (back h) (back g),⟨le_max_left _ _,max_le (ordered h) (by linarith)⟩,
    le_max_right _ _,max_le (by linarith) (ordered g)⟩

theorem mean_iff (h : Adjacent A i) (g : Adjacent B k) :
    IsLeast (Costs count (sumE A B) (num i + num k)) (A i + B k) ↔ Overlap h g := by
  rw [equilibrium_at (singleton num A i) (singleton num B k)]
  simp only [Overlap,chemical_iff h,chemical_iff g]

theorem sharp_iff (h : Adjacent A i) (g : Adjacent B k) :
    IsLeast (exactTotal A B (num i + num k)) (A i + B k) ↔ Overlap h g := by
  constructor
  · intro hm
    have hl := hm.2 (show A h.prev + B g.succ ∈ exactTotal A B (num i + num k) from
      ⟨_,_,by rw [h.left,g.right]; ring,pure A B h.prev g.succ⟩)
    have hr := hm.2 (show A h.succ + B g.prev ∈ exactTotal A B (num i + num k) from
      ⟨_,_,by rw [h.right,g.left]; ring,pure A B h.succ g.prev⟩)
    rw [intersects,back,back,ahead,ahead]
    constructor <;> linarith
  intro ho
  exact ⟨⟨_,_,rfl,pure A B i k⟩,fun _ he => ((mean_iff h g).mpr ho).2 (weaken he)⟩

end

end DFT.Lattice.KohnSham.Transfer
