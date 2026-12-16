/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Fractional.Atom

/-!
# Fragment marginals and the charge available to one site

Keeping only the two marginal laws is exact for separated sites.
An independent product realizes every pair of marginals, and a
single interval describes all possible lower-site charges.

## Main results

* `independent` constructs a joint probability with given marginals.
* `allocation` splits both spin populations at any allowed charge.
-/

namespace DFT.Lattice.Bridge.Fractional

noncomputable section
open Real

variable {t U θ ν : ℝ}

variable {x y z a b Δ : ℝ}

structure Joint where
  p : Fin 4 → Fin 4 → ℝ
  pos : ∀ i j, 0 ≤ p i j
  mass : ∑ i, ∑ j, p i j = 1

def low (P : Joint) : Law :=
  ⟨fun i => ∑ j, P.p i j,fun i => Finset.sum_nonneg fun j _ => P.pos i j,P.mass⟩

def high (P : Joint) : Law :=
  ⟨fun j => ∑ i, P.p i j,fun j => Finset.sum_nonneg fun i _ => P.pos i j,
    by rw [Finset.sum_comm]; exact P.mass⟩

theorem independent (L R : Law) : ∃ P : Joint, low P = L ∧ high P = R := by
  let P : Joint := ⟨fun i j => L.p i * R.p j,
    fun i j => mul_nonneg (L.pos i) (R.pos j),by simp [← Finset.mul_sum,R.mass,L.mass]⟩
  have he : ∀ A B : Law, A.p = B.p → A = B := by rintro ⟨_,_,_⟩ ⟨_,_,_⟩ h; congr
  exact ⟨P,he _ _ (by funext i; simp [P,low,← Finset.mul_sum,R.mass]),
    he _ _ (by funext j; simp [P,high,← Finset.sum_mul,L.mass])⟩

def capacity (x y : ℝ) := min x 1 + min y 1

def Valid (x y : ℝ) := x ∈ Set.Icc (0 : ℝ) 2 ∧ y ∈ Set.Icc (0 : ℝ) 2

lemma interval (hx : x ∈ Set.Icc (0 : ℝ) 2) :
    0 ≤ x - min x 1 ∧ x - min x 1 ≤ x / 2 ∧ x / 2 ≤ min x 1 ∧ min x 1 ≤ 1 := by
  obtain ⟨ha,hb⟩ := hx
  rcases le_total x 1 with h|h
  · rw [min_eq_left h]
    exact ⟨by linarith,by linarith,by linarith,h⟩
  rw [min_eq_right h]
  exact ⟨by linarith,by linarith,by linarith,le_rfl⟩

lemma cap_bounds (h : Valid x y) :
    (x+y)/2 ≤ capacity x y ∧ capacity x y ≤ x+y ∧ capacity x y ≤ 2 := by
  unfold capacity
  exact ⟨by linarith [(interval h.1).2.2.1,(interval h.2).2.2.1],
    add_le_add (min_le_left _ _) (min_le_left _ _),
    by linarith [min_le_right x 1,min_le_right y 1]⟩

lemma split_one (ha : x - min x 1 ≤ a) (hb : a ≤ min x 1) :
    a ∈ Set.Icc (0 : ℝ) 1 ∧ x - a ∈ Set.Icc (0 : ℝ) 1 := by
  have hh := min_le_left x 1
  have he := min_le_right x 1
  exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

theorem allocation (h : Valid x y) (hl : x + y - capacity x y ≤ z)
    (hu : z ≤ capacity x y) :
    ∃ a b, a + b = z ∧ a ∈ Set.Icc (0 : ℝ) 1 ∧ b ∈ Set.Icc (0 : ℝ) 1 ∧
      x - a ∈ Set.Icc (0 : ℝ) 1 ∧ y - b ∈ Set.Icc (0 : ℝ) 1 := by
  let a := max (x - min x 1) (z - min y 1)
  have he := (interval h.1).2.1.trans (interval h.1).2.2.1
  have hf := (interval h.2).2.1.trans (interval h.2).2.2.1
  unfold capacity at hl hu
  have ha : a ≤ min x 1 := max_le he (by linarith)
  have hb : a ≤ z - (y - min y 1) := max_le (by linarith) (by linarith)
  obtain ⟨hc,hd⟩ := split_one (le_max_left _ _) ha
  have hg : z - min y 1 ≤ a := le_max_right _ _
  obtain ⟨hi,hj⟩ := split_one (x := y) (a := z - a) (by linarith) (by linarith)
  exact ⟨a,z-a,by ring,hc,hi,hd,hj⟩

end

end DFT.Lattice.Bridge.Fractional
