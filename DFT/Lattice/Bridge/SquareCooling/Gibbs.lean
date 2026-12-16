/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.SquareCooling.Profile

/-!
# Canonical density for two field coordinates on the square

Take the central modes as the reference energy for the
Boltzmann weights. Their partition sum is symmetric in
the two bias coordinates.

## Main results

* `formula` evaluates the four occupations of the canonical state.
-/

namespace DFT.Lattice.Bridge.SquareCooling

noncomputable section
open Real Matrix Filter Topology
open DFT.Lattice.HK DFT.Lattice.KohnSham.Thermal Square
open Ensemble.SquareGOK (radius radius_pos radius_sq)

variable {u a β : ℝ}

def scale (β u : ℝ) := 2 * β * radius u

def partition (β u a : ℝ) :=
  2 + exp (scale β u) + exp (-scale β u) + exp (scale β a) + exp (-scale β a)

def contrast (β u a : ℝ) :=
  u / radius u * ((exp (scale β u) - exp (-scale β u)) / partition β u a)

lemma partition_pos (β u a : ℝ) : 0 < partition β u a := by
  unfold partition
  positivity

lemma partition_comm (β u a : ℝ) : partition β u a = partition β a u := by
  unfold partition
  ring

lemma hyperbolic (β u a : ℝ) : contrast β u a =
    2 * u * sinh (scale β u) /
    (radius u * (2 + 2 * cosh (scale β u) + 2 * cosh (scale β a))) := by
  have he : 2 + 2 * cosh (scale β u) + 2 * cosh (scale β a) = partition β u a := by
    rw [cosh_eq,cosh_eq,partition]
    ring
  rw [contrast,sinh_eq,he]
  ring

theorem formula (β u a : ℝ) :
    density squareInternal β (field u a) = profile (contrast β u a) (contrast β a u) := by
  obtain ⟨p,_,hn,hp,hd⟩ := thermal_weights _ β _ _ (eigen u a)
  have he (j : Fin 6) : p j = exp (-β * (levels u a j - 4)) * p 2 := hp j 2
  have h₀ : p 0 = exp (scale β u) * p 2 := by rw [he 0]; congr 2; simp [levels,scale]; ring
  have h₁ : p 1 = exp (scale β a) * p 2 := by rw [he 1]; congr 2; simp [levels,scale]; ring
  have h₃ : p 3 = p 2 := by rw [he 3]; simp [levels]
  have h₄ : p 4 = exp (-scale β a) * p 2 := by rw [he 4]; congr 2; simp [levels,scale]; ring
  have h₅ : p 5 = exp (-scale β u) * p 2 := by rw [he 5]; congr 2; simp [levels,scale]; ring
  have hz : p 2 = 1 / partition β u a := by
    rw [eq_div_iff (partition_pos _ _ _).ne',partition]
    norm_num [Fin.sum_univ_succ,h₀,h₁,h₃,h₄,h₅] at hn
    linarith
  funext i
  rw [hd,average _ _ _ hn,h₀,h₁,h₄,h₅,hz,contrast,contrast,partition_comm β a u]
  congr 2 <;> ring

end

end DFT.Lattice.Bridge.SquareCooling
