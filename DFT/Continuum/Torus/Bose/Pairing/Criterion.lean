/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.Bose.Pairing.Dispersion

/-!
# Two ultraviolet criteria at zero temperature

## Main results

* `Stable.vacuum_iff` and `Stable.depletion_iff` test the vacuum and its particle number.
* `Stable.lower_iff` and `Stable.ground_iff` test stability of the unshifted form.
-/

noncomputable section

namespace DFT.Continuum.Torus.Bose.Pairing

open ForMathlib QM.ManyBody.BoseMode.Squeezing Filter Topology Real

variable {D : ℕ} {c g κ δ : ℝ}

open Box

def squeeze (c g : ℝ) (Δ : Mom D → ℝ) (p : Mom D) := ratio (energy c g p) (Δ p)

def loss (c g : ℝ) (Δ : Mom D → ℝ) (p : Mom D) := shift (energy c g p) (Δ p)

def population (c g : ℝ) (Δ : Mom D → ℝ) (p : Mom D) := number (energy c g p) (Δ p)

def Ground (c g : ℝ) (Δ : Mom D → ℝ) (e : ℝ) :=
  IsLeast {x | ∃ ψ, BareEnergy (energy c g) Δ ψ x} e

namespace Stable

variable {Δ : Mom D → ℝ} (h : Stable c g κ Δ)

include h

lemma sq_iff : Summable (fun p ↦ squeeze c g Δ p ^ 2) ↔
    Summable (fun p ↦ Δ p ^ 2 / energy c g p ^ 2) := by
  constructor
  · intro hs
    refine (hs.mul_left 4).of_nonneg_of_le (fun p ↦ by positivity) fun p ↦ ?_
    unfold squeeze
    linarith [(h.ratio_sq p).1]
  · intro hs
    exact hs.of_nonneg_of_le (fun p ↦ sq_nonneg _) fun p ↦ (h.ratio_sq p).2

theorem vacuum_iff : (∃ ψ, Vacuum (squeeze c g Δ) ψ) ↔
    Summable (fun p ↦ Δ p ^ 2 / energy c g p ^ 2) :=
  (exists_vacuum_iff h.ratio_nonneg h.ratio_le h.small).trans h.sq_iff

lemma pop_nonneg (p) : 0 ≤ population c g Δ p :=
  (sq_nonneg _).trans (h.number_bounds p).1

theorem depletion_iff : Summable (population c g Δ) ↔
    Summable (fun p ↦ Δ p ^ 2 / energy c g p ^ 2) := by
  rw [← h.sq_iff]
  exact ⟨fun hs ↦ hs.of_nonneg_of_le (fun p ↦ sq_nonneg _) fun p ↦ (h.number_bounds p).1,
    fun hs ↦ (hs.mul_right (1 - κ ^ 2)⁻¹).of_nonneg_of_le h.pop_nonneg
      fun p ↦ (h.number_bounds p).2⟩

theorem realize (hs : Summable (population c g Δ)) :
    Vacuum (squeeze c g Δ) (state (squeeze c g Δ)) ∧
    ∀ p : Mom D, HasSum (fun m ↦ (m p : ℝ) * ‖state (squeeze c g Δ) m‖ ^ 2)
      (population c g Δ p) := by
  have hv := state_vacuum h.ratio_nonneg h.ratio_le h.small
    (h.sq_iff.mpr (h.depletion_iff.mp hs))
  exact ⟨hv, fun p ↦ hv.occupation_sum p (h.ratio_nonneg p) ((h.ratio_le p).trans_lt h.small)⟩

lemma free_of_weight (hs : Summable (fun p ↦ Δ p ^ 2 / energy c g p)) :
    Summable (fun p ↦ energy c g p * population c g Δ p) :=
  (hs.mul_right (1 - κ ^ 2)⁻¹).of_nonneg_of_le
    (fun p ↦ mul_nonneg (h.pos p).le (h.pop_nonneg p)) fun p ↦ (h.bounds p).2.1

lemma loss_of_free (hs : Summable (fun p ↦ energy c g p * population c g Δ p)) :
    Summable (loss c g Δ) :=
  hs.of_nonneg_of_le (fun p ↦ (h.square p).nonneg) fun p ↦ (h.bounds p).1

lemma loss_iff : Summable (loss c g Δ) ↔ Summable (fun p ↦ Δ p ^ 2 / energy c g p) :=
  ⟨fun hs ↦ (hs.mul_left 8).of_nonneg_of_le (fun p ↦ div_nonneg (sq_nonneg _) (h.pos p).le)
    fun p ↦ (h.bounds p).2.2, fun hs ↦ h.loss_of_free (h.free_of_weight hs)⟩

theorem free_iff : Summable (fun p ↦ energy c g p * population c g Δ p) ↔
    Summable (fun p ↦ Δ p ^ 2 / energy c g p) :=
  ⟨fun hs ↦ h.loss_iff.mp (h.loss_of_free hs), h.free_of_weight⟩

theorem lower_iff :
    (∃ b, ∀ S ψ e, CutoffEnergy (energy c g) Δ S ψ e → b ≤ e) ↔
      Summable (fun p ↦ Δ p ^ 2 / energy c g p) :=
  (bounded_iff h.square h.ratio_nonneg h.ratio_le h.small).trans h.loss_iff

theorem minimum (hs : Summable (fun p ↦ Δ p ^ 2 / energy c g p)) :
    BareEnergy (energy c g) Δ (state (squeeze c g Δ)) (-(∑' p, loss c g Δ p)) ∧
    Ground c g Δ (-(∑' p, loss c g Δ p)) := by
  have hp : Summable (population c g Δ) := by
    refine ((h.free_of_weight hs).mul_left g⁻¹).of_nonneg_of_le h.pop_nonneg fun p ↦ ?_
    rw [le_inv_mul_iff₀ h.gap_pos]
    exact mul_le_mul_of_nonneg_right (energy_ge h.kinetic g p) (h.pop_nonneg p)
  exact (h.realize hp).1.minimum h.square h.ratio_nonneg (h.loss_iff.mpr hs)

theorem ground_iff : (∃ e, Ground c g Δ e) ↔ Summable (fun p ↦ Δ p ^ 2 / energy c g p) := by
  refine ⟨fun he ↦ ?_, fun hs ↦ ⟨_, (h.minimum hs).2⟩⟩
  by_contra hn
  exact no_bare_minimum h.square h.ratio_nonneg h.ratio_le h.small
    (mt h.loss_iff.mp hn) he

end Stable

end DFT.Continuum.Torus.Bose.Pairing
