/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Continuum.Coulomb.Reconstruction.Dual
import QM.Schrodinger.HVZ.Virial

/-! # Cancelling the common kinetic energy and electron repulsion -/

noncomputable section

open QuantumMechanics QuantumMechanics.SpaceDQuantumSystem SpaceDHilbertSpace
open QM.Schrodinger QM.Schrodinger.HVZ QM.Schrodinger.Kato
open MeasureTheory Set Filter

namespace DFT.Continuum.Coulomb.Reconstruction

variable {N K J : ℕ} {R : Fin K → Kato.R3} {Z : Fin K → ℝ}
  {S : Fin J → Kato.R3} {W : Fin J → ℝ} {u : MolecularTrial N} {ρ : Kato.R3 → ℝ}

lemma Ground.full (h : Ground u R Z) :
    (molecule N R Z).hamiltonianOperator.closure
      ⟨u.state.val, (u.operatorVector R Z).property⟩ =
        (fermionicEnergy R Z N : ℂ) • u.state.val :=
  congrArg Subtype.val h

private lemma operator_residual (h : Ground u R Z) (g : Ground u S W) :
    ∀ᵐ x, (((molecule N R Z).potential x : ℂ) - (molecule N S W).potential x) *
      u.state.val x = ((fermionicEnergy R Z N : ℂ) - fermionicEnergy S W N) * u.state.val x := by
  let A := molecule N R Z
  let B := molecule N S W
  let f := u.state.val
  obtain ⟨ht, hv, he⟩ := split_closed A _ (molecule_potential R Z N)
    ⟨f, (u.operatorVector R Z).property⟩
  obtain ⟨ht', hv', he'⟩ := split_closed B _ (molecule_potential S W N)
    ⟨f, (u.operatorVector S W).property⟩
  let P := A.potentialOperator ⟨f, hv⟩
  let Q := B.potentialOperator ⟨f, hv'⟩
  let T := A.kineticSA ⟨f, ht⟩
  let e : ℂ := fermionicEnergy R Z N
  let d : ℂ := fermionicEnergy S W N
  have ha : T + P = e • f := he.symm.trans h.full
  have hb : T + Q = d • f := he'.symm.trans g.full
  have hd : P - Q = (e - d) • f := by
    rw [sub_smul, ← ha, ← hb]
    abel
  have hp : ⇑P =ᵐ[volume] fun x ↦ (A.potential x : ℂ) * f x :=
    mulOperator_apply_ae (μ := volume) (f := Complex.ofReal ∘ A.potential) ⟨f, hv⟩
  have hq : ⇑Q =ᵐ[volume] fun x ↦ (B.potential x : ℂ) * f x :=
    mulOperator_apply_ae (μ := volume) (f := Complex.ofReal ∘ B.potential) ⟨f, hv'⟩
  filter_upwards [hp, hq, Lp.coeFn_sub P Q, Lp.coeFn_smul (e - d) f] with x hx hy hz hw
  rw [hd, hw, Pi.sub_apply, hx, hy, ← sub_mul] at hz
  exact hz.symm

def difference (R : Fin K → Kato.R3) (Z : Fin K → ℝ)
    (S : Fin J → Kato.R3) (W : Fin J → ℝ) (x : Kato.R3) :=
  nuclearPotential R Z x - nuclearPotential S W x

lemma Ground.cancel (h : Ground u R Z) (g : Ground u S W) :
    ∀ᵐ x, u.state.val x ≠ 0 →
      ∑ i, difference R Z S W (pos i x) = fermionicEnergy R Z N - fermionicEnergy S W N := by
  filter_upwards [operator_residual h g] with x hx
  intro hn
  have he := mul_right_cancel₀ hn hx
  rw [← Complex.ofReal_sub, ← Complex.ofReal_sub, Complex.ofReal_inj] at he
  unfold difference
  rw [Finset.sum_sub_distrib]
  simpa only [molecule, molecularPotential, nuclearPotential, add_sub_add_right_eq_sub] using he

end DFT.Continuum.Coulomb.Reconstruction
end
