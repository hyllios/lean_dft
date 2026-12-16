/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.Bose.Nonlinear.Coherent
import DFT.Continuum.Torus.Bose.Nonlinear.LocalInverse

/-!
# Local thermal inverse for both Griffin variables

## Main results

* `local_griffin` fits the full density and an arbitrary complex H¹ amplitude
  when their depletion is H²-close to any prescribed positive constant.
-/

noncomputable section

namespace DFT.Continuum.Torus.Bose.Box

open ForMathlib QM.ManyBody.BoseMode Filter Topology Real

variable {D : ℕ} {β c g : ℝ}

open scoped ComplexConjugate

/-- Fourier coefficients of the coherent contribution |Φ|². -/
def coherent (Φ : Fn D) : Fn D :=
  fun q ↦ ∑' p, Φ p * conj (Φ (p-q))

lemma coherent_summable {Φ : Fn D} (hΦ : MemHsB 1 Φ) (q : Mom D) :
    Summable fun p ↦ Φ p * conj (Φ (p-q)) := by
  let V := fun p ↦ conj (Φ (-p))
  have hl : MemL2 Φ := hΦ.of_nonneg_of_le (fun p ↦ sq_nonneg _) fun p ↦
    le_mul_of_one_le_left (sq_nonneg _) (by rw [Real.rpow_one]; exact one_le_bracket p)
  have hv : MemL2 V := by
    have hu := (Equiv.neg _).summable_iff.mpr hl
    simpa only [V, MemL2, Function.comp_def, Equiv.neg_apply, Complex.norm_conj] using hu
  simpa only [V, neg_sub] using product_summable hv hΦ q

/-- A real scalar field perturbation and a complex weak source producing
the prescribed total density and selecting exactly the prescribed amplitude. -/
def GriffinFit (β c g ρ : ℝ) (n Φ : Fn D) (P : Fn D × Fn D) : Prop :=
  InBall ρ P.1 ∧ MemHsB (-1) P.2 ∧
  coherent Φ + continuum β c g P.1 = n ∧
  weakSource c g P.1 Φ = P.2 ∧
  ∀ Ψ : Fn D, MemHsB 1 Ψ → weakSource c g P.1 Ψ = P.2 → Ψ = Φ

/-- The neighborhood concerns the depletion, leaving the H¹ amplitude unrestricted.
The scalar potential is g + P.1, with the chemical potential absorbed in g. -/
theorem local_griffin (hD : D ≤ 3) (hb : 0 < β) (hc : 0 < c) {d : ℝ} (hd : 0 < d) :
    ∃ g : ℝ, 0 < g ∧ uniformDensity D β c g = d ∧
      ∃ δ : ℝ, 0 < δ ∧ ∃ ρ : ℝ, 0 < ρ ∧
      ∀ Φ u : Fn D, MemHsB 1 Φ → MemHsB 2 u → IsReal u → h2 u ≤ δ →
        ∃! P : Fn D × Fn D, GriffinFit β c g ρ (coherent Φ + target d u) Φ P := by
  obtain ⟨g,hg,hgd,δ,hδ,ρ,hρ,_,_,hsmall,hinv,_⟩ := local_representability hD hb hc hd
  refine ⟨g,hg,hgd,δ,hδ,ρ,hρ,fun Φ u hΦ hu hr hs ↦ ?_⟩
  obtain ⟨V,⟨hv,he⟩,uniq⟩ := hinv u hu hr hs
  refine ⟨(V,weakSource c g V Φ),
    ⟨hv,weak_source_mem hD hc hg hv.mem hΦ,congrArg (coherent Φ + ·) he,rfl,?_⟩,?_⟩
  · intro Ψ hΨ heq
    exact weak_source_injective hD hc hg (hsmall V hv) hΨ hΦ heq
  · rintro ⟨W,η⟩ ⟨hw,_,hfit,hη,_⟩
    have heq : W = V := uniq W ⟨hw,add_left_cancel hfit⟩
    exact Prod.ext heq (hη.symm.trans (congrArg (fun X ↦ weakSource c g X Φ) heq))

end DFT.Continuum.Torus.Bose.Box
