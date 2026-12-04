/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.SpectralLimit.WeakSolution
import DFT.Continuum.Torus.TimeDependent.Density.Literal.LionsMagenes
import DFT.Continuum.Torus.TimeDependent.Density.Direct.Uniqueness
import DFT.Continuum.Torus.TimeDependent.Density.Position.Main

/-!
# Density representability from the weak spectral limit

Theorem 2.6 of Lauritsen–Lewin–Oldenburg (arXiv:2611.22942).

## Main results

* `paper_inverse_spectral_limit` upgrades the solution of Lemma 3.9 on its own interval.
* `inverse_problem_weak_spectral` and `inverse_problem_position_weak_spectral` give both
  forms of Theorem 2.6 by the printed existence route. Statements pending approval.
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Set ForMathlib
open scoped lp

variable {N D : ℕ} [NeZero N] {fermionic : Bool} {Vee : Fn D}
variable {ρ ρ' ρ'' : ℝ → Fn D} {T c : ℝ}

/-- Lemma 3.13 and Section 3.7 for the actual spectral limit. The reproducing potential
and its unique direct solution are identified on the full interval returned by Lemma 3.9. -/
theorem paper_inverse_spectral_limit {ι : Type}
    (b : HilbertBasis ι ℂ (exchangeSector N D fermionic)) (E : ι → ℝ)
    (hf : ∀ L : ℝ, {i | E i ≤ L}.Finite)
    (he : ∀ i, MemHsN 2 (b i).val ∧ hamAct Vee 0 (b i).val = (E i : ℂ) • (b i).val)
    (hD : D ≤ 3) (hv : VeeAssumption Vee) (x₀ : exchangeSector N D fermionic)
    (data : DensityData N fermionic x₀.val ρ ρ' ρ'' T c) :
    ∃ τ ∈ Ioc 0 T, ∃ B ≥ 0, ∃ (L : ℕ → ℝ)
      (ψ : (n : ℕ) → ℝ → (b.energyProjection E hf (L n)).range)
      (x : ℝ → exchangeSector N D fermionic),
      let Φ := fun t => ((x t).val : Wf N D)
      let V := fun t => nxV Vee ρ ρ'' t (Φ t)
      SpectralLimitData b E hf Vee ρ ρ' ρ'' T τ B x₀ L ψ x ∧ ContH12 Φ τ ∧
      AdmissiblePot V τ ∧ IsSolution Vee V x₀.val τ Φ ∧ (∀ t ∈ Icc 0 τ, density (Φ t) = ρ t) ∧
      (∀ Φ', IsSolution Vee V x₀.val τ Φ' → EqOn Φ Φ' (Icc 0 τ)) ∧
      (∀ V', AdmissiblePot V' τ → Reproduces Vee V' x₀.val ρ τ → EqOn V' V (Icc 0 τ)) := by
  obtain ⟨τ, hτ, B, hB, L, ψ, x, ds, hN, _⟩ := paper_lemma_3_9_weak b E hf he hD hv x₀ data
  let Φ := fun t => ((x t).val : Wf N D)
  let V := fun t => nxV Vee ρ ρ'' t (Φ t)
  obtain ⟨hd, _, hsol⟩ := paper_lemma_3_10_lions_magenes hD hv data hτ hN.1
    (fun t ht => (hN.2.2.1 t ht).2) hN.2.2.2
  have hNL : IsNLSV Vee ρ ρ'' x₀.val τ Φ V := ⟨hN.1, hN.2.1, hN.2.2.1, hsol⟩
  have h12 := data.regularity hD hv τ hτ V Φ hN.2.1 (fun t ht => (hN.2.2.1 t ht).1) hsol hd
  have hV := data.vpsi_continuous hD hv τ hτ Φ V h12 (fun t ht => (hN.2.2.1 t ht).2)
  refine ⟨τ, hτ, B, hB, L, ψ, x, ds, h12,
    ⟨hV, fun t ht => ⟨(hNL.2.2.1 t ht).1, (hNL.2.2.1 t ht).2.2.1⟩⟩,
    hNL.2.2.2, hd, fun Φ' hsol t ht => direct_solution_unique hD hv hV hNL.2.2.2 hsol t ht, ?_⟩
  rintro V' hV' ⟨y, hy, hdy⟩ t ht
  have hNL' := isNLSV_of_reproduces hD hv data hτ hV' hy hdy
  have hs := eq_of_isNLSV hD hv data hτ hNL hNL' (fun s hs => ⟨hd s hs, hdy s hs⟩) t ht
  have hp := (hNL'.2.2.1 t ht).2
  rw [← hs] at hp
  exact paper_aux_isVPsi_unique hD data ⟨ht.1, ht.2.trans hτ.2⟩ hp (hNL.2.2.1 t ht).2

/-- Theorem 2.6 with its potential supplied by the actual Hamiltonian spectral cutoffs. -/
theorem inverse_problem_weak_spectral (hD : D ≤ 3) (hv : VeeAssumption Vee) {f : Wf N D}
    (data : DensityData N fermionic f ρ ρ' ρ'' T c) : InverseProblem Vee f ρ T := by
  have hm : Memℓp f 2 := by
    rw [memℓp_gen_iff (by norm_num)]
    simpa [MemL2N] using data.mem_H2.memL2N
  let x₀ : exchangeSector N D fermionic := ⟨⟨f, hm⟩, data.symm⟩
  obtain ⟨ι, b, E, he, hf⟩ := exists_sector_hamiltonian_basis (N := N) hv fermionic
  obtain ⟨τ, hτ, B, hB, L, ψ, x, _, _, hV, hsol, hd, _, hu⟩ :=
    paper_inverse_spectral_limit b E hf he hD hv x₀ data
  exact ⟨τ, hτ, _, hV, ⟨_, hsol, hd⟩, fun V' hA hR t ht => hu V' hA hR ht⟩

/-- The same weak spectral construction for physical input data and the physical Schrödinger
equation of Theorem 2.6. -/
theorem inverse_problem_position_weak_spectral (hD : D ≤ 3) {v : UnitAddTorus (Fin D) → ℂ}
    (hv : PosVee v) {ψ₀ : TorusL2 (Fin N × Fin D)} {ρ ρ' ρ'' : ℝ → TorusL2 (Fin D)}
    {T c : ℝ} (h : PosData N fermionic ψ₀ ρ ρ' ρ'' T c) : PosInverseProblem v ψ₀ ρ T :=
  posInverseProblem_of_inverseProblem hD hv
    (inverse_problem_weak_spectral hD (posVee_veeAssumption hv) (posData_densityData hD h))

end DFT.Continuum.Torus.TimeDependent.Density
