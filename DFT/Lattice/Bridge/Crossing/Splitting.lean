/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Crossing.Orbitals

/-!
# Avoided crossing in an even singlet sector

The bright configuration has bare energy two and the dark configuration
lies at two plus twice the detuning. The off-diagonal coupling is positive.

## Main results

* `repulsion` gives the minimum separation and its equality case.
* `mixing` computes the mixing coefficients of the single and double.
* `transfer` characterizes the redistribution across resonance.
-/

namespace DFT.Lattice.Bridge.Crossing

noncomputable section
open Real

def radius (g x : ℝ) := √(x^2 + g^2)
def lower (g x : ℝ) := 2+x-radius g x
def upper (g x : ℝ) := 2+x+radius g x
def loWeight (g x : ℝ) := 1 + x/radius g x
def hiWeight (g x : ℝ) := 1 - x/radius g x

def a (g x : ℝ) := √(loWeight g x / 2)
def b (g x : ℝ) := √(hiWeight g x / 2)

variable {g x : ℝ}

lemma radius_sq (g x : ℝ) : radius g x ^ 2 = x^2 + g^2 :=
  sq_sqrt (by positivity)

lemma radius_pos (hg : 0 < g) (x : ℝ) : 0 < radius g x := by unfold radius; positivity

theorem repulsion (hg : 0 < g) (x : ℝ) :
    2*g ≤ upper g x - lower g x ∧ (upper g x - lower g x = 2*g ↔ x = 0) := by
  have hr := radius_pos hg x
  have he := radius_sq g x
  unfold upper lower
  refine ⟨by nlinarith, ?_⟩
  constructor
  · intro h
    rw [show radius g x = g by linarith] at he
    nlinarith
  · rintro rfl
    simp [radius, sqrt_sq hg.le]
    ring

lemma both_positive (hg : 0 < g) (x : ℝ) :
    0 < loWeight g x ∧ 0 < hiWeight g x := by
  have hr := radius_pos hg x
  have hl : -radius g x < x := by nlinarith [radius_sq g x]
  have hu : x < radius g x := by nlinarith [radius_sq g x]
  have h₁ := (lt_div_iff₀ hr).mpr (show -1 * radius g x < x by linarith)
  have h₂ := (div_lt_iff₀ hr).mpr (show x < 1 * radius g x by linarith)
  unfold loWeight hiWeight
  constructor <;> linarith

theorem transfer (hg : 0 < g) (x : ℝ) :
    loWeight g x + hiWeight g x = 2 ∧
    (loWeight g x < hiWeight g x ↔ x < 0) ∧
    (loWeight g x = hiWeight g x ↔ x = 0) ∧
    (hiWeight g x < loWeight g x ↔ 0 < x) := by
  have hr := radius_pos hg x
  unfold loWeight hiWeight
  refine ⟨by ring, ?_, ?_, ?_⟩
  · have hn : x / radius g x < 0 ↔ x < 0 := by
      rw [div_lt_iff₀ hr, zero_mul]
    rw [← hn]
    constructor <;> intro <;> linarith
  · have hz : x / radius g x = 0 ↔ x = 0 := by simp [hr.ne']
    rw [← hz]
    constructor <;> intro <;> linarith
  · rw [← div_pos_iff_of_pos_right hr]
    constructor <;> intro <;> linarith

theorem mixing (hg : 0 < g) (x : ℝ) :
    a g x ^ 2 = loWeight g x / 2 ∧ b g x ^ 2 = hiWeight g x / 2 ∧
    a g x ^ 2 + b g x ^ 2 = 1 ∧ a g x * b g x = g / (2 * radius g x) := by
  obtain ⟨hl,hu⟩ := both_positive hg x
  have hr := radius_pos hg x
  have ha : a g x ^ 2 = loWeight g x / 2 := sq_sqrt (by positivity)
  have hb : b g x ^ 2 = hiWeight g x / 2 := sq_sqrt (by positivity)
  refine ⟨ha,hb,by linarith [(transfer hg x).1],?_⟩
  have he : (a g x * b g x)^2 = (g / (2 * radius g x))^2 := by
    rw [mul_pow, ha, hb, loWeight, hiWeight]
    field_simp
    nlinarith [radius_sq g x]
  unfold a b at he ⊢
  exact (sq_eq_sq₀ (by positivity) (by positivity)).mp he

lemma rotate_eq (hg : 0 < g) (x : ℝ) :
    g * b g x = (radius g x - x) * a g x ∧
    g * a g x = (radius g x + x) * b g x := by
  obtain ⟨ha,hb,hs,hp⟩ := mixing hg x
  have hr := radius_pos hg x
  have hc : g = 2 * radius g x * (a g x * b g x) := by rw [hp]; field_simp
  constructor
  · calc
      _ = 2 * radius g x * b g x ^ 2 * a g x := by
        conv_lhs => lhs; rw [hc]
        ring
      _ = _ := by rw [hb, hiWeight]; field_simp
  · calc
      _ = 2 * radius g x * a g x ^ 2 * b g x := by
        conv_lhs => lhs; rw [hc]
        ring
      _ = _ := by rw [ha, loWeight]; field_simp

end

end DFT.Lattice.Bridge.Crossing
