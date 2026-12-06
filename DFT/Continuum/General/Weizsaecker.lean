/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import ForMathlib.Analysis.Sobolev.Translation
import QM.ManyBody.Marginal
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# The Euclidean Hoffmann–Ostenhof inequality

## Main results

* `hoffmannOstenhof` proves that the square root of the total one-particle density of
  a normalized H¹ wavefunction has weak gradient energy bounded by the kinetic energy.
  The density sums the particle marginals, so no permutation symmetry is required.
  (statement approved by Miguel 2026-12-05)
-/

noncomputable section

namespace DFT.Continuum.General

open MeasureTheory QM.ManyBody.Marginal

variable {d n : ℕ}

local notation "μd" => (volume : Measure (Fin d → ℝ))

/-- The total one-particle density of a scalar wavefunction on `(ℝᵈ)ⁿ⁺¹`. -/
def particleDensity (ψ : ConfigL2 μd (n + 1)) : (Fin d → ℝ) → ℝ :=
  totalDensity (fun _ : Unit => ψ)

/-- The Hoffmann–Ostenhof inequality for arbitrary positive particle number.
The input and output derivatives are distributional coordinate derivatives in L². -/
theorem hoffmannOstenhof (ψ : ConfigL2 μd (n + 1)) (hψ : ‖ψ‖ = 1)
    (v : Fin (n + 1) → Fin d → ConfigL2 μd (n + 1))
    (hv : ∀ j k, HasL2DirectionalDerivative (Pi.single j (Pi.single k 1)) ψ (v j k)) :
    (∫ x, particleDensity ψ x) = (n + 1 : ℕ) ∧
    ∃ (g : Lp ℝ 2 μd) (D : Fin d → Lp ℝ 2 μd),
      g =ᵐ[volume] (fun x => √(particleDensity ψ x)) ∧
      (∀ k, HasL2DirectionalDerivative (Pi.single k 1) g (D k)) ∧
      ∑ k, ‖D k‖ ^ 2 ≤ ∑ j, ∑ k, ‖v j k‖ ^ 2 := by
  let ψs := fun _ : Unit => ψ
  refine ⟨?_, ?_⟩
  · simpa [particleDensity, ψs, hψ] using integral_totalDensity ψs
  let g := (sqrt_totalDensity_mem ψs).toLp _
  have hg : g =ᵐ[volume] (fun x => √(particleDensity ψ x)) := MemLp.coeFn_toLp _
  let K := fun k => ∑ j, ‖v j k‖ ^ 2
  have hK (k : Fin d) : 0 ≤ K k := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hmove (k : Fin d) (h : ℝ) :
      ‖Lp.translateL2 g (h • Pi.single k 1) - g‖ ≤ |h| * √(K k) := by
    let a : Fin d → ℝ := h • Pi.single k 1
    have hc (j : Fin (n + 1)) : (Pi.single j a : Fin (n + 1) → Fin d → ℝ) =
        h • (Pi.single j (Pi.single k 1) : Fin (n + 1) → Fin d → ℝ) := by
      ext i
      by_cases hi : i = j <;> simp [hi, Pi.single_apply, a]
    have hb (j : Fin (n + 1)) :
        (∫ y, ‖ψ (y + Pi.single j a) - ψ y‖ ^ 2 ∂configMeasure μd (n + 1))
          ≤ h ^ 2 * ‖v j k‖ ^ 2 := by
      rw [← Lp.norm_translate_sub_sq ψ (Filter.EventuallyEq.rfl) _, hc]
      simpa only [mul_pow, sq_abs] using
        pow_le_pow_left₀ (norm_nonneg _) ((hv j k).norm_translate_sub_le h) 2
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))).mp
    rw [mul_pow, sq_abs, Real.sq_sqrt (hK k), Lp.norm_translate_sub_sq g hg]
    simp only [Real.norm_eq_abs, sq_abs]
    have hm := sqrt_density_increments ψs a
    simp only [Fintype.sum_prod_type, Fintype.sum_unique, ψs] at hm
    exact hm.trans (by
      rw [show h ^ 2 * K k = ∑ j, h ^ 2 * ‖v j k‖ ^ 2 by simp only [K, Finset.mul_sum]]
      exact Finset.sum_le_sum fun j _ => hb j)
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  choose D hD hnorm using fun k =>
    exists_hasL2DirectionalDerivative_of_translate_le g (Pi.single k 1) (√(K k)) (hmove k)
  refine ⟨g, D, hg, hD, ?_⟩
  calc
    ∑ k, ‖D k‖ ^ 2 ≤ ∑ k, K k := Finset.sum_le_sum fun k _ => by
      simpa only [Real.sq_sqrt (hK k)] using pow_le_pow_left₀ (norm_nonneg _) (hnorm k) 2
    _ = _ := Finset.sum_comm

end DFT.Continuum.General
