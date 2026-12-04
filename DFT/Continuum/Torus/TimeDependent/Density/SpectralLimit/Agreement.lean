/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Literal.Section3

/-!
# Agreement on the common interval of existence

## Main results

Uniqueness for (2.8) identifies two independently constructed strong solutions on the
intersection of their existence intervals. The potentials agree in the mean-zero gauge.
Statements are (statement pending approval).
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Set Filter Topology

variable {N D : ℕ} [NeZero N] {fermionic : Bool} {Vee : Fn D} {Ψ₀ : Wf N D}
variable {ρ ρ' ρ'' : ℝ → Fn D} {T c τ θ : ℝ}
variable {Ψ Φ : ℝ → Wf N D} {V W : ℝ → Fn D}

private theorem agreement_restrict (h : IsNLS Vee ρ ρ' ρ'' Ψ₀ τ Ψ V) (hl : θ ≤ τ) :
    IsNLS Vee ρ ρ' ρ'' Ψ₀ θ Ψ V := by
  have hs : Icc 0 θ ⊆ Icc 0 τ := Icc_subset_Icc le_rfl hl
  have hder {g : ℝ → Wf N D} (hd : HasDerivL2N Ψ g τ) : HasDerivL2N Ψ g θ :=
    ⟨fun t ht => hd.1 t (hs ht), fun t ht => (hd.2 t (hs ht)).mono_left
      (nhdsWithin_mono t (sdiff_subset_sdiff_left hs))⟩
  have hcont {g : ℝ → Wf N D} (hc : ContL2N g τ) : ContL2N g θ :=
    ⟨fun t ht => hc.1 t (hs ht), fun t ht => (hc.2 t (hs ht)).mono_left (nhdsWithin_mono t hs)⟩
  obtain ⟨⟨hc, ⟨B, hb⟩, g, hd, hg⟩, ⟨C, hv⟩, hsp, _, h0, f, hf, hfc, heq⟩ := h
  have hc' : ContHsN 2 Ψ θ :=
    ⟨fun t ht => hc.1 t (hs ht), fun t ht => (hc.2 t (hs ht)).mono_left (nhdsWithin_mono t hs)⟩
  exact ⟨⟨hc', ⟨B, fun t ht => hb t (hs ht)⟩, g, hder hd, hcont hg⟩,
    ⟨C, fun t ht => hv t (hs ht)⟩, fun t ht => hsp t (hs ht), hc', h0, f, hder hf,
    hcont hfc, fun t ht => heq t (hs ht)⟩

/-- Two strong self-consistent solutions and their elliptic potentials agree on their
whole common interval. -/
theorem spectral_solution_agreement (hD : D ≤ 3) (hv : VeeAssumption Vee)
    (data : DensityData N fermionic Ψ₀ ρ ρ' ρ'' T c) (hτ : τ ∈ Ioc 0 T) (hθ : θ ∈ Ioc 0 T)
    (hΨ : IsNLS Vee ρ ρ' ρ'' Ψ₀ τ Ψ V) (hΦ : IsNLS Vee ρ ρ' ρ'' Ψ₀ θ Φ W) :
    ∀ t ∈ Icc 0 (min τ θ), Ψ t = Φ t ∧ V t = W t := by
  have hmin : min τ θ ∈ Ioc 0 T := ⟨lt_min hτ.1 hθ.1, (min_le_left _ _).trans hτ.2⟩
  have h₁ := agreement_restrict hΨ (min_le_left τ θ)
  have h₂ := agreement_restrict hΦ (min_le_right τ θ)
  have hstate := paper_lemma_3_11 hD hv data hmin h₁.1 (fun t ht => (h₁.2.2.1 t ht).2)
    h₁.2.2.2 h₂.1 (fun t ht => (h₂.2.2.1 t ht).2) h₂.2.2.2
  intro t ht
  refine ⟨hstate t ht, paper_aux_isVPsi_unique hD data ⟨ht.1, ht.2.trans hmin.2⟩
    (h₁.2.2.1 t ht).2 ?_⟩
  rw [hstate t ht]
  exact (h₂.2.2.1 t ht).2

/-- The existence witness furnished by the previous construction agrees, up to the
shorter lifespan, with any independently supplied strong solution. -/
theorem spectral_agrees_with_nls_exists (hD : D ≤ 3) (hv : VeeAssumption Vee)
    (data : DensityData N fermionic Ψ₀ ρ ρ' ρ'' T c) (hτ : τ ∈ Ioc 0 T)
    (hΨ : IsNLS Vee ρ ρ' ρ'' Ψ₀ τ Ψ V) :
    ∃ θ ∈ Ioc 0 T, ∃ (Φ : ℝ → Wf N D) (W : ℝ → Fn D), IsNLS Vee ρ ρ' ρ'' Ψ₀ θ Φ W ∧
      ∀ t ∈ Icc 0 (min τ θ), Ψ t = Φ t ∧ V t = W t := by
  obtain ⟨θ, hθ, Φ, W, hΦ⟩ := data.nls_exists hD hv
  exact ⟨θ, hθ, Φ, W, hΦ, spectral_solution_agreement hD hv data hτ hθ hΨ hΦ⟩

end DFT.Continuum.Torus.TimeDependent.Density
