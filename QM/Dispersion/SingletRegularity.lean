/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.Dispersion.MolecularCoordinates

/-!
# Regularity of the singlet in laboratory coordinates

## Main results

* `laboratorySinglet_regularity` proves compact support and global Lipschitz continuity,
  including at electron–nucleus coincidences.
-/

open QuantumMechanics QM.Schrodinger QM.Schrodinger.Kato QM.Schrodinger.HVZ
open MeasureTheory Metric Set Real

namespace QM.Dispersion

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "X" => (E × E)

/-- The product orbital is the composition of a smooth compact radial profile and the two norms. -/
private lemma product_lipschitz {R : ℝ} (hR : 0 < R) :
    ∃ K, LipschitzWith K (Function.uncurry (hydrogenProduct R)) := by
  let w (t : ℝ) := exp (-t) * hydrogenCutoff R t * hydrogenCutoff R (-t)
  let G (p : ℝ × ℝ) := w p.1 * w p.2 / π
  have hw (t : ℝ) (ht : R/4 < ‖t‖) : w t = 0 := by
    rw [Real.norm_eq_abs, lt_abs] at ht
    rcases ht with h | h
    · simp [w, hydrogenCutoff_zero hR h.le]
    · simp [w, hydrogenCutoff_zero hR (by linarith : R/4 ≤ -t)]
  have hc : HasCompactSupport G := by
    apply HasCompactSupport.intro (isCompact_closedBall (0 : ℝ × ℝ) (R/4))
    intro p hp
    have hh : R/4 < ‖p‖ := by simpa [mem_closedBall, dist_zero_right] using hp
    rw [Prod.norm_def, lt_max_iff] at hh
    rcases hh with h | h
    · simp [G,hw _ h]
    · simp [G,hw _ h]
  have hs : ContDiff ℝ 1 G := by
    have := contDiff_hydrogenCutoff R
    dsimp [G,w]; fun_prop
  obtain ⟨K,hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hs (by simp)
  have hnorm : LipschitzWith 1 (norm : E → ℝ) := lipschitzWith_one_norm
  have hn := hnorm.comp (LipschitzWith.prod_fst (β := E))
  have hm := hnorm.comp (LipschitzWith.prod_snd (α := E))
  have he (x : E) : w ‖x‖ = localizedSlater R x := by
    simp [w, localizedSlater, hydrogenCutoff_one hR (by linarith [norm_nonneg x] : -‖x‖ ≤ R/8)]
  have eqG : Function.uncurry (hydrogenProduct R) = G ∘ (fun p : X => (‖p.1‖,‖p.2‖)) := by
    funext p
    simp [Function.uncurry, G, he, hydrogenProduct]
  rw [eqG]
  exact ⟨_,hK.comp (hn.prodMk hm)⟩

private lemma centered_regularity {R : ℝ} (hR : 0 < R) (n : E) :
    HasCompactSupport (singletOrbital R n) ∧ ∃ K, LipschitzWith K (singletOrbital R n) := by
  let f := Function.uncurry (correlatedOrbital R n)
  have hc : HasCompactSupport f := by
    apply HasCompactSupport.intro (isCompact_closedBall (0 : X) (R/4))
    intro p hp
    have hh : R/4 < ‖p‖ := by simpa [mem_closedBall, dist_zero_right] using hp
    rw [Prod.norm_def,lt_max_iff] at hh
    rcases hh with h | h <;> simp [f, Function.uncurry,correlatedOrbital,localizedDipoleOrbital,
      hydrogenProduct,localizedSlater,hydrogenCutoff_zero hR h.le]
  let z := R • n
  let T := (Homeomorph.prodComm E E).trans (Homeomorph.addRight (z,-z))
  have he : ⇑T = exchangeElectrons z := by
    funext p; simp [T,exchangeElectrons,sub_eq_add_neg]; rfl
  have hT : Isometry T := by
    apply Isometry.of_dist_eq
    intro p q
    change dist (p.swap + (z,-z)) (q.swap + (z,-z)) = _
    rw [dist_add_right, Prod.dist_eq, Prod.dist_eq, max_comm]; rfl
  obtain ⟨_,hu⟩ := product_lipschitz hR
  obtain ⟨_,hv⟩ := localizedDipoleOrbital_lipschitz hR n
  have hf := hu.sub ((((1/R^3) • ContinuousLinearMap.id ℝ ℝ).lipschitzWith).comp hv)
  change LipschitzWith _ f at hf
  have eqs : singletOrbital R n = f + f ∘ T := by rw [he]; rfl
  rw [eqs]
  exact ⟨hc.add (hc.comp_homeomorph T), _, hf.add (hf.comp hT.lipschitzWith)⟩

/-- The full laboratory singlet is compactly supported and Lipschitz in all six coordinates. -/
theorem laboratorySinglet_regularity {R : ℝ} (hR : 0 < R) (n : E) :
    HasCompactSupport (laboratorySinglet R n) ∧ ∃ K, LipschitzWith K (laboratorySinglet R n) := by
  let z := R • n
  let P (x : Space (2*3)) := (pos 0 x, pos 1 x - z)
  have hp := (posCLM (0 : Fin 2)).lipschitzWith.prodMk
    ((posCLM (1 : Fin 2)).lipschitzWith.sub (LipschitzWith.const z))
  change LipschitzWith _ P at hp
  obtain ⟨hc,K,hK⟩ := centered_regularity hR n
  refine ⟨?_, _, hK.comp hp⟩
  let C := hydrogenConfiguration z
  have hC : Continuous C := by
    have h₁ : Continuous (fun p : X => (p.1, (Space.basis (d := 3)).repr.symm (p.2+z))) :=
      continuous_fst.prodMk ((Space.basis (d := 3)).repr.symm.continuous.comp
        (continuous_snd.add continuous_const))
    have h₂ := (WithLp.prodContinuousLinearEquiv 2 ℝ E (Space 3)).symm.continuous.comp h₁
    have h₃ := (splitEquiv (n := 1) 0).continuous.comp h₂
    exact h₃
  apply HasCompactSupport.intro (hc.image hC)
  intro x hx
  change singletOrbital R n (P x) = 0
  apply image_eq_zero_of_notMem_tsupport
  intro h
  apply hx
  refine ⟨P x,h,?_⟩
  apply pos_injective (N := 2)
  have he1 := hydrogenConfiguration_positions z (P x)
  intro j
  fin_cases j
  · exact he1.1
  · simpa [P] using he1.2

end QM.Dispersion
