/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.HardCore.Transfer

/-!
# Identical constrained searches in the paired sector

The charge on a fermion site is twice the hard-core occupation. The
complex amplitude does not change. We compare whole sets of attainable
energies so the result includes empty fibres.

## Main results

* `model_matches` covers site energies, sources, hopping and density interactions.
* `same_energies` transports the entire constrained energy set.
* `same_search` gives equality of the extended-real functionals.
-/

namespace DFT.Lattice.Bridge.HardCore

noncomputable section
open Matrix QM.ManyBody DFT.Scope

variable {L : ℕ}

/-- Coefficients in hard-core normalization. For physical Hamiltonians use
Hermitian hopping and real density interactions. -/
structure Fields (L : ℕ) where
  onsite : Fin L → ℝ
  source : Fin L → ℂ
  hopping : Fin L → Fin L → ℂ
  repulsion : Fin L → Fin L → ℝ

def model {N : ℕ} (f : Fields L) (b m : Fin L → FockOp N) : FockOp N :=
  ∑ i, ((f.onsite i : ℂ) • m i + f.source i • (b i)ᴴ + star (f.source i) • b i +
    ∑ j, (f.hopping i j • ((b i)ᴴ * b j) + (f.repulsion i j : ℂ) • (m i * m j)))

theorem model_matches (f : Fields L) :
    Matches (model f pair (fun i => (1/2 : ℂ) • charge i)) (model f lower occupation) := by
  apply Matches.sum
  intro i
  apply Matches.add
  · exact (((match_density i).smul _).add ((match_create i).smul _)).add
      ((match_pair i).smul _)
  · apply Matches.sum
    intro j
    exact (((match_create i).mul (match_pair j)).smul _).add
      (((match_density i).mul (match_density j)).smul _)

def data (ρ : FockOp L) (m : Fin L → ℝ) (Φ : Fin L → ℂ) :=
  ∀ i, (ρ * occupation i).trace.re = m i ∧ (ρ * lower i).trace = Φ i

def pairData (Γ : FockOp (L + L)) (m : Fin L → ℝ) (Φ : Fin L → ℂ) :=
  ∀ i, (Γ * charge i).trace.re = 2 * m i ∧ (Γ * pair i).trace = Φ i

theorem data_iff (ρ : FockOp L) (m : Fin L → ℝ) (Φ : Fin L → ℂ) :
    pairData (liftState ρ) m Φ ↔ data ρ m Φ := by
  apply forall_congr'
  intro i
  have he := expectation (B := (2 : ℂ) • occupation i) (charge_eq i) ρ
  rw [Matrix.mul_smul, trace_smul, smul_eq_mul] at he
  rw [he, expectation (match_pair i)]
  simp

def bosonEnergies (B : FockOp L) (m : Fin L → ℝ) (Φ : Fin L → ℂ) : Set EReal :=
  {e | ∃ ρ ∈ densMats, data ρ m Φ ∧ ((ρ * B).trace.re : EReal) = e}

def pairEnergies (A : FockOp (L + L)) (m : Fin L → ℝ) (Φ : Fin L → ℂ) : Set EReal :=
  {e | ∃ Γ ∈ restricted L, pairData Γ m Φ ∧ ((Γ * A).trace.re : EReal) = e}

variable {A : FockOp (L + L)} {B : FockOp L}

theorem same_energies (h : Matches A B) (m : Fin L → ℝ) (Φ : Fin L → ℂ) :
    pairEnergies A m Φ = bosonEnergies B m Φ := by
  ext e
  constructor
  · rintro ⟨Γ,hΓ,hd,rfl⟩
    obtain ⟨ρ,hρ,rfl⟩ := (bijection L).surjOn hΓ
    exact ⟨ρ,hρ,(data_iff ρ m Φ).mp hd,by rw [expectation h]⟩
  · rintro ⟨ρ,hρ,hd,rfl⟩
    exact ⟨_,lift_mem hρ,(data_iff ρ m Φ).mpr hd,by rw [expectation h]⟩

theorem same_search (h : Matches A B) (m : Fin L → ℝ) (Φ : Fin L → ℂ) :
    sInf (pairEnergies A m Φ) = sInf (bosonEnergies B m Φ) := by
  rw [same_energies h]

end

end DFT.Lattice.Bridge.HardCore
