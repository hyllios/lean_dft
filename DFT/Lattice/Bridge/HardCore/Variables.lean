/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.HardCore.FullRank
import DFT.Scope.Thermal

/-!
# Density and two quadratures of a hard-core amplitude

The three real variables per site are the occupation and the real
and imaginary parts of the lowering expectation. The internal
Hamiltonian can include any fixed Hermitian interaction.

## Main results

* `density_iff` identifies the three real expectations with the complex data.
* `thermal_range` characterizes all thermal targets at positive temperature.
-/

namespace DFT.Lattice.Bridge.HardCore

noncomputable section
open Matrix QM.ManyBody DFT.Scope
open Complex (I)
open scoped ComplexOrder

abbrev Label (L : ℕ) := Fin L × Fin 3
abbrev Field (L : ℕ) := Label L → ℝ

variable {L : ℕ}

def quad (A : FockOp L) := (1/2 : ℂ) • (A + Aᴴ)

lemma quad_herm (A : FockOp L) : (quad A).IsHermitian := by
  rw [IsHermitian, quad, conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose]
  simp [add_comm]

def observables (p : Label L) : FockOp L :=
  ![occupation p.1,quad (lower p.1),quad (-I • lower p.1)] p.2

def scope (H : FockOp L) (hh : H.IsHermitian) : Scope ℂ (Config L) (Label L) where
  H0 := H
  B := observables
  isHermitian_H0 := hh
  isHermitian_B := by
    rintro ⟨i,k⟩
    fin_cases k
    · change ((lower i)ᴴ * lower i).IsHermitian
      rw [IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose]
    · exact quad_herm _
    · exact quad_herm _

def target (m : Fin L → ℝ) (Φ : Fin L → ℂ) : Field L :=
  fun p => ![m p.1,(Φ p.1).re,(Φ p.1).im] p.2

lemma tr_quad {ρ : FockOp L} (h : ρ ∈ densMats) (A : FockOp L) :
    trv (quad A) ρ = (ρ*A).trace.re := by
  have he : (ρ * Aᴴ).trace = star (ρ * A).trace := by
    rw [← trace_conjTranspose, conjTranspose_mul, h.1.isHermitian.eq, trace_mul_comm]
  change ((ρ * quad A).trace).re = _
  rw [quad, Matrix.mul_smul, trace_smul, smul_eq_mul, Matrix.mul_add, trace_add, he]
  simp
  ring

lemma tr_im {ρ : FockOp L} (h : ρ ∈ densMats) (A : FockOp L) :
    trv (quad (-I • A)) ρ = (ρ*A).trace.im := by
  rw [tr_quad h, Matrix.mul_smul, trace_smul, smul_eq_mul]
  simp

variable {H : FockOp L} (hh : H.IsHermitian)

theorem density_iff {ρ : FockOp L} (h : ρ ∈ densMats) (m : Fin L → ℝ) (Φ : Fin L → ℂ) :
    (scope H hh).dens ρ = target m Φ ↔ data ρ m Φ := by
  have hn (i : Fin L) : (scope H hh).dens ρ (i,0) = (ρ * occupation i).trace.re := rfl
  have hr (i : Fin L) : (scope H hh).dens ρ (i,1) = (ρ * lower i).trace.re := tr_quad h _
  have hi (i : Fin L) : (scope H hh).dens ρ (i,2) = (ρ * lower i).trace.im := tr_im h _
  constructor
  · intro he i
    rw [← hn]
    exact ⟨by rw [he]; rfl, Complex.ext (by rw [← hr,he]; rfl) (by rw [← hi,he]; rfl)⟩
  intro hd
  funext ⟨i,j⟩
  fin_cases j
  · exact (hd i).1
  · exact (hr i).trans (congrArg Complex.re (hd i).2)
  · exact (hi i).trans (congrArg Complex.im (hd i).2)

theorem thermal_range {β : ℝ} (hb : 0 < β) (m : Fin L → ℝ) (Φ : Fin L → ℂ) :
    (∃ v, (scope H hh).thermal β v = target m Φ) ↔
      ∀ i, ‖Φ i‖ ^ 2 < m i * (1 - m i) := by
  rw [Scope.thermal_iff_full_rank _ hb, ← full_rank]
  exact exists_congr fun ρ => and_congr_right fun h => and_congr_right fun _ =>
    density_iff hh h m Φ

end

end DFT.Lattice.Bridge.HardCore
