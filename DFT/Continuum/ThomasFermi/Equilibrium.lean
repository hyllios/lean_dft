/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Continuum.ThomasFermi.Neutral

/-!
# Monotonicity at neutrality
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology
open QM.ManyBody.LiebOxford (X)

namespace DFT.Continuum.ThomasFermi
noncomputable section

variable {c : ℝ} {V U ρ σ : X → ℝ} {K L : ℕ} {Z : Fin K → ℝ} {Y : Fin K → X}
  {W : Fin L → ℝ} {P : Fin L → X}

/-- Solution of the Thomas–Fermi equation at zero chemical potential. -/
structure Equilibrium (c : ℝ) (V ρ : X → ℝ) : Prop extends Trial ρ where
  equation : ∀ᵐ x ∂volume, ρ x = filling c (V x - field ρ x)

theorem Minimizer.equilibrium [Nonempty (Fin K)]
    (h : Minimizer c (nuclear Z Y) (∑ i, Z i) ρ) (hc : 0 < c) (hZ : ∀ i, 0 < Z i) :
    Equilibrium c (nuclear Z Y) ρ := by
  have hn := Finset.sum_pos (s := Finset.univ) (fun i _ => hZ i) Finset.univ_nonempty
  have hu := h.euler hc (molecule (fun i => (hZ i).le) Y) hn
  rw [(h.neutral hc hZ hn le_rfl).mpr rfl] at hu
  exact ⟨h.toTrial, by simpa only [add_zero] using hu⟩

theorem filling_mono (hc : 0 < c) : Monotone (filling c) := by
  intro u v huv
  exact Real.rpow_le_rpow (by positivity)
    (mul_le_mul_of_nonneg_left (max_le_max huv le_rfl) (by positivity)) (by norm_num)

theorem Equilibrium.compare (h : Equilibrium c V ρ) (k : Equilibrium c U σ)
    (hc : 0 < c) (hZ : ∀ i, 0 < Z i) (he : ∀ x, U x = V x + nuclear Z Y x)
    {x : X} (hx : ∀ i, x ≠ Y i) :
    field σ x ≤ nuclear Z Y x + field ρ x := by
  refine comparison hZ k.toTrial h.toTrial ?_ hx
  filter_upwards [h.equation, k.equation] with y hy hy'
  intro _ hl
  rw [hy, hy']
  apply filling_mono hc
  linarith only [he y, hl]

theorem Equilibrium.monotone (h : Equilibrium c V ρ) (k : Equilibrium c U σ)
    (hc : 0 < c) (hZ : ∀ i, 0 < Z i) (he : ∀ x, U x = V x + nuclear Z Y x) :
    ρ ≤ᵐ[volume] σ := by
  filter_upwards [h.equation, k.equation, ae_away Y] with x hx hx' haway
  rw [hx, hx']
  apply filling_mono hc
  linarith only [he x, h.compare k hc hZ he haway]

theorem combined_charges (Z : Fin K → ℝ) (W : Fin L → ℝ) :
    ∑ i, Fin.append Z W i = (∑ i, Z i) + ∑ j, W j := by
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]

theorem combined_potential (Z : Fin K → ℝ) (Y : Fin K → X) (W : Fin L → ℝ) (P : Fin L → X)
    (x : X) :
    nuclear (Fin.append Z W) (Fin.append Y P) x = nuclear Z Y x + nuclear W P x := by
  unfold nuclear
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]

theorem combined_pos (hZ : ∀ i, 0 < Z i) (hW : ∀ i, 0 < W i) :
    ∀ i, 0 < Fin.append Z W i := by
  intro i
  exact Fin.addCases (motive := fun i => 0 < Fin.append Z W i)
    (fun j => by simpa using hZ j) (fun j => by simpa using hW j) i

end
end DFT.Continuum.ThomasFermi
