/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Continuum.General.Recovery.Marginals
import ForMathlib.Analysis.Sobolev.CompactLipschitz
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! # L² derivatives and admissibility of the recovered state -/

open MeasureTheory QM.ManyBody.CoordinateScaling
open Set Filter Finset
open scoped Topology

namespace DFT.Continuum.General.Scaling.Recovery
noncomputable section

variable {d : ℕ} {ρ φ : Site d → ℝ}

private lemma gradient {f : Config d 2 → ℂ} (hl : LocallyLipschitz f) (hk : HasCompactSupport f)
    {w : Wave d 2} (hw : ⇑w =ᵐ[volume] f) (v : Config d 2) :
    ∃ g, HasL2DirectionalDerivative v w g := by
  obtain ⟨K, hK⟩ := hl.exists_lipschitzWith_of_hasCompactSupport hk
  let χ := (tsupport f).indicator (fun _ ↦ (1 : ℝ))
  have hi : Integrable χ :=
    (integrable_indicator_iff hk.isCompact.measurableSet).2
      (integrableOn_const hk.isCompact.measure_lt_top.ne)
  have hn (z) : 0 ≤ χ z := Set.indicator_nonneg (fun _ _ ↦ zero_le_one) z
  let M := ∫ z, χ z
  have hm : 0 ≤ M := integral_nonneg hn
  let R := K * ‖v‖ * Real.sqrt (M + M)
  have hb (t : ℝ) : ‖Lp.translateL2 w (t • v) - w‖ ≤ |t| * R := by
    have hr : 0 ≤ R := by unfold R; positivity
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), Lp.norm_translate_sub_sq w hw]
    let c := (K : ℝ) * ‖t • v‖
    have hc : 0 ≤ c := by unfold c; positivity
    have hbound (z) :
        ‖f (z + t • v) - f z‖ ^ 2 ≤ c ^ 2 * (χ (z + t • v) + χ z) := by
      by_cases he : f (z + t • v) - f z = 0
      · rw [he, norm_zero, zero_pow (by decide : 2 ≠ 0)]
        exact mul_nonneg (sq_nonneg _) (add_nonneg (hn _) (hn _))
      have hs : 1 ≤ χ (z + t • v) + χ z := by
        by_cases hz : z ∈ tsupport f
        · have hh : χ z = 1 := Set.indicator_of_mem hz _
          rw [hh]
          exact le_add_of_nonneg_left (hn _)
        have hz' : z + t • v ∈ tsupport f := by
          by_contra hf
          exact he (by rw [image_eq_zero_of_notMem_tsupport hf,
            image_eq_zero_of_notMem_tsupport hz, sub_zero])
        have hh : χ (z + t • v) = 1 := Set.indicator_of_mem hz' _
        rw [hh]
        exact le_add_of_nonneg_right (hn _)
      refine le_trans ?_ (le_mul_of_one_le_right (sq_nonneg _) hs)
      apply pow_le_pow_left₀ (norm_nonneg _)
      simpa [dist_eq_norm, c] using hK.dist_le_mul (z + t • v) z
    have hi' : Integrable (fun z ↦ χ (z + t • v) + χ z) := (hi.comp_add_right _).add hi
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
      (hi'.const_mul (c ^ 2)) (ae_of_all _ hbound)).trans_eq ?_
    rw [integral_const_mul, integral_add (hi.comp_add_right _) hi, integral_add_right_eq_self]
    change c ^ 2 * (M + M) = _
    simp only [c, R, norm_smul, Real.norm_eq_abs, mul_pow, Real.sq_sqrt (add_nonneg hm hm)]
    ring
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  obtain ⟨g, hg, _⟩ := exists_hasL2DirectionalDerivative_of_translate_le w v R hb
  exact ⟨g, hg⟩

namespace Localized
variable (L : Localized φ)

theorem trial [IsProbabilityMeasure (marginal φ)] (hl : LocallyLipschitz φ)
    (hk : HasCompactSupport φ)
    (hρ : ∀ x, ρ x = 2 * φ x ^ 2) :
    ∃ u : Two ρ, u.val.interaction (PairKernel.coulomb d) ≤ bill L.C L.B := by
  have hi : MemLp L.psi 2 volume :=
    (L.lip_psi hl).continuous.memLp_of_hasCompactSupport (L.compact_psi hk)
  let w : Wave d 2 := hi.toLp _
  have hw : ⇑w =ᵐ[volume] L.psi := hi.coeFn_toLp
  choose g hg using gradient (L.lip_psi hl) (L.compact_psi hk) hw
  have ha (σ : Equiv.Perm (Fin 2)) : ∀ᵐ z ∂volume,
      w (reindex σ z) = (Equiv.Perm.sign σ : ℤ) • w z := by
    have hp := volume_measurePreserving_piCongrLeft (fun _ : Fin 2 ↦ Site d) σ
    filter_upwards [hp.quasiMeasurePreserving.ae hw, hw] with z h₁ h₂
    exact h₁.trans ((L.anti σ z).trans (by rw [h₂]))
  let s : FormState d 2 := ⟨w, fun j k ↦ g (Pi.single j (Pi.single k 1)),
    fun _ _ ↦ hg _, L.normalized hl.continuous hk hρ hw, ha⟩
  obtain ⟨hf, he⟩ := L.energy hl hk (s := s) hw
  exact ⟨⟨s, L.density hl.continuous hk hρ hw, hf⟩, he⟩

end Localized

end
end DFT.Continuum.General.Scaling.Recovery
