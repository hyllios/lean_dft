/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.ManyBody.Bose.Occupation

/-!
# Normal-ordered pair forms on the Fock occupation basis

## Main results

* `Square.lower` bounds one mode on arbitrary normalized states in the form domain.
* `Square.attain` attains that bound on a simultaneous vacuum.
-/

noncomputable section

namespace QM.ManyBody.BoseMode.Squeezing

open Filter Topology Real
open scoped InnerProductSpace ComplexConjugate

variable {ι : Type} {t : ι → ℝ} {κ : ℝ}

/-- Parameters for completing the square, with positive prefactor and loss L. -/
def Square (E Δ s L : ℝ) : Prop :=
  ∃ A : ℝ, 0 < A ∧ E = A * (1 + s ^ 2) ∧ Δ = 2 * A * s ∧ L = A * s ^ 2

/-- Weak form of the pair term, requiring just one ladder action on each side. -/
def form (E Δ : ℝ) (y z : Ladder) := E * ‖y‖ ^ 2 - Δ * (⟪y, z⟫_ℂ).re

/-- Evaluate on each occupation fibre and require a summable family of values. -/
def ModeEnergy (E Δ : ℝ) (ψ : Config ι → ℂ) (i : ι) (e : ℝ) : Prop :=
  ∃ f : Fibre i → ℝ, HasSum f e ∧ ∀ m, ∃ x y z : Ladder,
    (∀ n, x n = ψ (splitMode i (m, n))) ∧ Actions x y z ∧ f m = form E Δ y z

variable {E Δ s L e : ℝ} {ψ : Config ι → ℂ} {i : ι}

lemma Square.nonneg (h : Square E Δ s L) : 0 ≤ L := by
  obtain ⟨A,hA,_,_,rfl⟩ := h
  positivity

lemma complete_square {x y z : Ladder} (h : Actions x y z) (A : ℝ) (hs : 0 ≤ s) :
    form (A * (1 + s ^ 2)) (2 * A * s) y z =
      A * ‖y - (s : ℂ) • z‖ ^ 2 + -(A * s ^ 2) * ‖x‖ ^ 2 := by
  rw [form, norm_sub_sq (𝕜 := ℂ), inner_smul_right, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg hs, mul_pow, h.norm_identity]
  change _ = A * (‖y‖ ^ 2 - 2 * ((s : ℂ) * ⟪y, z⟫_ℂ).re + _) + _
  rw [Complex.re_ofReal_mul]
  ring

theorem Square.lower (h : Square E Δ s L) (hs : 0 ≤ s) (hψ : UnitState ψ)
    (he : ModeEnergy E Δ ψ i e) : -L ≤ e := by
  obtain ⟨A,hA,rfl,rfl,rfl⟩ := h
  obtain ⟨f,hf,ha⟩ := he
  have hm := (hψ.mass_sum i).mul_left (-(A * s ^ 2))
  rw [mul_one] at hm
  refine hasSum_le (fun m ↦ ?_) hm hf
  obtain ⟨x,y,z,hx,hb,hc⟩ := ha m
  rw [mass_eq hx, hc, complete_square hb A hs]
  exact le_add_of_nonneg_left (by positivity)

theorem Square.attain (h : Square E Δ (t i) L) (hs : 0 ≤ t i) (hψ : Vacuum t ψ) :
    ModeEnergy E Δ ψ i (-L) := by
  obtain ⟨A,hA,rfl,rfl,rfl⟩ := h
  have hm := (hψ.2.mass_sum i).mul_left (-(A * t i ^ 2))
  rw [mul_one] at hm
  refine ⟨_, hm, fun m ↦ ?_⟩
  obtain ⟨x,z,hx,ha⟩ := hψ.1 i m.val m.property
  refine ⟨x,_,z,hx,ha,?_⟩
  rw [mass_eq (x := x) hx, complete_square ha A hs]
  simp

end QM.ManyBody.BoseMode.Squeezing
