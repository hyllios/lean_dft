/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Coulomb.Reconstruction.Patch

/-!
# Recovering the Coulomb pole at every point

## Main results

* `charge_limit` reads the combined charge at a site from its nuclear potential.
* `Ground.charges` identifies all charges of any second field sharing
  the ground state, even with repeated centres or signed competitors.
-/

noncomputable section

namespace DFT.Continuum.Coulomb.Reconstruction

open QuantumMechanics QuantumMechanics.SpaceDQuantumSystem SpaceDHilbertSpace
open QM.Schrodinger QM.Schrodinger.HVZ QM.Schrodinger.Kato
open MeasureTheory Set Filter Topology

variable {N K J : ℕ} {R : Fin K → Kato.R3} {Z : Fin K → ℝ}
  {S : Fin J → Kato.R3} {W : Fin J → ℝ} {u : MolecularTrial N} {ρ : Kato.R3 → ℝ}

/-- Total charge at y, allowing several labels at the same point. -/
def chargeAt (R : Fin K → Kato.R3) (Z : Fin K → ℝ) (y : Kato.R3) :=
  ∑ k, if R k = y then Z k else 0

lemma chargeAt_position (h : Function.Injective R) (Z : Fin K → ℝ) (k : Fin K) :
    chargeAt R Z (R k) = Z k := by
  simp [chargeAt, h.eq_iff]

lemma chargeAt_outside (Z : Fin K → ℝ) {y : Kato.R3} (hy : y ∉ range R) :
    chargeAt R Z y = 0 :=
  Finset.sum_eq_zero fun k _ ↦ ite_eq_right (fun he ↦ hy ⟨k, he⟩)

private lemma radius (y : Kato.R3) :
    Tendsto (fun r ↦ ‖r - y‖) (𝓝[≠] y) (𝓝 0) := by
  have ht : Tendsto (fun r ↦ r) (𝓝[≠] y) (𝓝 y) := nhdsWithin_le_nhds
  simpa using (ht.sub_const y).norm

private lemma pole_term (x y : Kato.R3) (z : ℝ) :
    Tendsto (fun r ↦ ‖r - y‖ * (-z / ‖r - x‖)) (𝓝[≠] y)
      (𝓝 (-(if x = y then z else 0))) := by
  by_cases h : x = y
  · subst x
    rw [ite_eq_left rfl]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (mul_div_cancel₀ _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hr))).symm
  · rw [ite_eq_right h, neg_zero]
    have hc : ContinuousAt (fun r ↦ -z / ‖r - x‖) y :=
      continuousAt_const.div (continuousAt_id.sub continuousAt_const).norm
        (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Ne.symm h)))
    simpa only [zero_mul] using (radius y).mul (hc.continuousWithinAt (s := {y}ᶜ)).tendsto

theorem charge_limit (R : Fin K → Kato.R3) (Z : Fin K → ℝ) (y : Kato.R3) :
    Tendsto (fun r ↦ ‖r - y‖ * nuclearPotential R Z r) (𝓝[≠] y) (𝓝 (-chargeAt R Z y)) := by
  simp only [nuclearPotential, chargeAt, Finset.mul_sum, ← Finset.sum_neg_distrib]
  exact tendsto_finsetSum _ fun k _ ↦ pole_term _ _ _

theorem Ground.charges (h : Ground u R Z) (hN : 1 ≤ N) (hr : Function.Injective R)
    (g : Ground u S W) : chargeAt R Z = chargeAt S W := by
  obtain ⟨x, c, hx, hc⟩ := h.patch hN hr g
  have he := constant_off_centres hx hc
  funext y
  have ht := (charge_limit R Z y).sub (charge_limit S W y)
  have hs : ((range R ∪ range S) \ {y}).Finite := ((finite_range R).union (finite_range S)).sdiff
  have hh : ∀ᶠ z in 𝓝 y, z ∉ (range R ∪ range S) \ {y} :=
    hs.isClosed.isOpen_compl.mem_nhds (fun hz ↦ hz.2 rfl)
  have hz : Tendsto (fun r ↦ ‖r - y‖ * nuclearPotential R Z r -
      ‖r - y‖ * nuclearPotential S W r) (𝓝[≠] y) (𝓝 0) := by
    have hu := (radius y).mul_const c
    rw [zero_mul] at hu
    refine hu.congr' ?_
    filter_upwards [nhdsWithin_le_nhds hh, self_mem_nhdsWithin] with r hr hr'
    rw [← mul_sub, ← difference, he r (fun h ↦ hr ⟨h, hr'⟩)]
  exact neg_injective (sub_eq_zero.mp (tendsto_nhds_unique ht hz))

end DFT.Continuum.Coulomb.Reconstruction
