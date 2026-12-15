/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Continuum.ThomasFermi.Teller

/-!
# Dissociation into neutral atoms

Restore all pairwise nuclear repulsions, then separate one atom at a time.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology
open QM.ManyBody.LiebOxford (X)

namespace DFT.Continuum.ThomasFermi
noncomputable section

variable {c : ℝ} {V U ρ σ : X → ℝ} {K L : ℕ} {Z : Fin K → ℝ} {Y : Fin K → X}
  {W : Fin L → ℝ} {P : Fin L → X}

/-- Total neutral minimum including all nuclear pairs. The diagonal
of the ordered double sum vanishes by the value of the kernel at zero. -/
def total (c : ℝ) (Z : Fin K → ℝ) (Y : Fin K → X) :=
  electronic c Z Y + repulsion Z Y Z Y / 2

/-- Neutral one-center electronic energy. -/
def atomic (c z : ℝ) (y : X) :=
  electronic c (fun _ : Fin 1 => z) (fun _ : Fin 1 => y)

theorem repulsion_symm (Z : Fin K → ℝ) (Y : Fin K → X) (W : Fin L → ℝ) (P : Fin L → X) :
    repulsion Z Y W P = repulsion W P Z Y := by
  simp only [repulsion, nuclear, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
    rw [point, point, norm_sub_rev, mul_left_comm]

theorem repulsion_append (Z : Fin K → ℝ) (Y : Fin K → X) (W : Fin L → ℝ) (P : Fin L → X) :
    repulsion (Fin.append Z W) (Fin.append Y P) (Fin.append Z W) (Fin.append Y P) =
      repulsion Z Y Z Y + repulsion W P W P + 2 * repulsion Z Y W P := by
  have he := repulsion_symm Z Y W P
  unfold repulsion at *
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, combined_potential, mul_add, Finset.sum_add_distrib]
  linarith

theorem total_teller [Nonempty (Fin K)] [Nonempty (Fin L)]
    (hc : 0 < c) (hZ : ∀ i, 0 < Z i) (hW : ∀ j, 0 < W j)
    (hd : ∀ i j, Y i ≠ P j) :
    total c Z Y + total c W P < total c (Fin.append Z W) (Fin.append Y P) := by
  unfold total
  rw [repulsion_append]
  linarith only [teller hc hZ hW hd]

private theorem append_last {α : Type*} (f : Fin (K + 1) → α) :
    Fin.append (fun i : Fin K => f i.castSucc) (fun _ : Fin 1 => f (Fin.last K)) = f := by
  funext i
  induction i using Fin.lastCases with
  | last => exact Fin.append_right _ _ (0 : Fin 1)
  | cast j => exact Fin.append_left _ _ j

private theorem single (c z : ℝ) (y : X) :
    total c (fun _ : Fin 1 => z) (fun _ : Fin 1 => y) = atomic c z y := by
  simp [total, repulsion, nuclear, point, atomic]

private theorem detach [Nonempty (Fin K)] {Z : Fin (K + 1) → ℝ} {Y : Fin (K + 1) → X}
    (hc : 0 < c) (hZ : ∀ i, 0 < Z i) (hd : Function.Injective Y) :
    total c (fun i : Fin K => Z i.castSucc) (fun i : Fin K => Y i.castSucc) +
      atomic c (Z (Fin.last K)) (Y (Fin.last K)) < total c Z Y := by
  have hu := total_teller hc (fun i : Fin K => hZ i.castSucc)
    (fun _ : Fin 1 => hZ (Fin.last K)) (Y := fun i : Fin K => Y i.castSucc)
    (P := fun _ => Y (Fin.last K)) (fun i _ => hd.ne (Fin.castSucc_ne_last i))
  rwa [append_last Z, append_last Y, single] at hu

private theorem atoms_le {Z : Fin (K + 1) → ℝ} {Y : Fin (K + 1) → X}
    (hc : 0 < c) (hZ : ∀ i, 0 < Z i) (hd : Function.Injective Y) :
    ∑ i, atomic c (Z i) (Y i) ≤ total c Z Y := by
  induction K with
  | zero =>
    have h₁ : Z = fun _ => Z 0 := funext fun i => congrArg Z (show i = 0 by omega)
    have h₂ : Y = fun _ => Y 0 := funext fun i => congrArg Y (show i = 0 by omega)
    rw [h₁, h₂, single]
    simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    exact (add_le_add_left (ih (fun i => hZ i.castSucc)
      (hd.comp (Fin.castSucc_injective _))) _).trans (detach hc hZ hd).le

/-- At every fixed configuration of at least two distinct nuclei, the
neutral molecular energy exceeds the sum of neutral atomic energies. -/
theorem atomization {Z : Fin (K + 2) → ℝ} {Y : Fin (K + 2) → X}
    (hc : 0 < c) (hZ : ∀ i, 0 < Z i) (hd : Function.Injective Y) :
    ∑ i, atomic c (Z i) (Y i) < total c Z Y := by
  rw [Fin.sum_univ_castSucc]
  exact (add_le_add_left (atoms_le hc (fun i : Fin (K + 1) => hZ i.castSucc)
    (hd.comp (Fin.castSucc_injective _))) _).trans_lt (detach hc hZ hd)

end
end DFT.Continuum.ThomasFermi
