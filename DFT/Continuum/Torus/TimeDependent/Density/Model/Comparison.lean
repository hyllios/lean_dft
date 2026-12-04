/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Model.ClassicalRate
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Comparison up to the scalar blowup time

## Main results

* `model_H3_comparison` bounds any classical model solution by the Riccati
  comparison as long as its tangent is finite (paper, line 552).
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Set Real Complex
open scoped lp
variable {D : ℕ}
local notation "X" => ℓ²(Fin 1 → Mom D, ℂ)

private theorem riccati_arctan {E : ℝ → ℝ} {T K : ℝ} (hK : 0 ≤ K)
    (h : ∀ s ∈ Icc 0 T, ∃ e, HasDerivAt E e s ∧ e ≤ K * (1 + E s ^ 2)) {t : ℝ}
    (ht : t ∈ Icc 0 T) (hfinite : Real.arctan (E 0) + K * t < Real.pi/2) :
    E t ≤ Real.tan (Real.arctan (E 0) + K * t) := by
  let f x := Real.arctan (E x)
  have hf x (hx : x ∈ Icc 0 T) : DifferentiableAt ℝ f x ∧ deriv f x ≤ K := by
    obtain ⟨e, he, hle⟩ := h x hx
    have ha := he.arctan
    refine ⟨ha.differentiableAt, ha.deriv ▸ ?_⟩
    rw [one_div, inv_mul_le_iff₀ (by positivity)]
    linarith
  have hsub := (convex_Icc 0 T).image_sub_le_mul_sub_of_deriv_le
    (fun x hx => (hf x hx).1.continuousAt.continuousWithinAt)
    (fun x hx => (hf x (interior_subset hx)).1.differentiableWithinAt)
    (fun x hx => (hf x (interior_subset hx)).2) 0 ⟨le_rfl, ht.1.trans ht.2⟩ t ht ht.1
  apply Real.arctan_le_arctan_iff.mp
  rw [Real.arctan_tan (by linarith [Real.neg_pi_div_two_lt_arctan (E 0), mul_nonneg hK ht.1])
    hfinite]
  dsimp only [f] at hsub
  linarith

/-- Boundedness of the model H³ energy up to the pole of its scalar comparison
solution. The hypothesis asks for the model equation on the given interval
and differentiability of the H³ curve, as in the classical energy calculation. -/
theorem model_H3_comparison (hD : D ≤ 3) :
    ∃ C ≥ (0 : ℝ), ∀ (T B : ℝ) (V : ℝ → Fn D) (ψ v : ℝ → Wf 1 D) (x y : ℝ → X),
      0 ≤ B → (∀ t ∈ Icc 0 T, IsReal (V t) ∧ MemHs 2 (V t) ∧ normHsSq 2 (V t) ≤ B) →
      (∀ t ∈ Icc 0 T, MemHs 2 (divCurrent (ψ t))) →
      (∀ s p, x s p = (√(1 + kSqN p ^ 3) : ℂ) * ψ s p) →
      (∀ s p, y s p = (√(1 + kSqN p ^ 3) : ℂ) * v s p) →
      (∀ t ∈ Icc 0 T, HasDerivAt x (y t) t) →
      (∀ t ∈ Icc 0 T, ∀ p, Complex.I * v t p = (kSqN p : ℂ) * ψ t p +
        potAct (modelPotential (V t) (ψ t)) (ψ t) p) →
      ∀ t ∈ Icc 0 T, Real.arctan (normHsSqN 3 (ψ 0)) + C * (1 + B) * t < Real.pi/2 →
        normHsSqN 3 (ψ t) ≤ Real.tan (Real.arctan (normHsSqN 3 (ψ 0)) + C * (1 + B) * t) := by
  obtain ⟨C, hC, hrate⟩ := model_classical_H3_rate hD
  refine ⟨C, hC, fun T B V ψ v x y hB hV hd hx hy ht he t htm hfin => ?_⟩
  apply riccati_arctan (E := fun t => normHsSqN 3 (ψ t)) (by positivity) _ htm hfin
  intro s hs
  obtain ⟨r, hr, hb⟩ := hrate (V s) ψ (v s) x (y s) s (hV s hs).1 (hV s hs).2.1
    (hd s hs) hx (hy s) (ht s hs) (he s hs)
  refine ⟨r, hr, ?_⟩
  have hn := nx_normHsSq_nonneg 2 (divCurrent (ψ s))
  nlinarith [mul_le_mul_of_nonneg_left (hV s hs).2.2 hC,
    mul_nonneg (mul_nonneg hC hB) (sq_nonneg (normHsSqN 3 (ψ s)))]

end DFT.Continuum.Torus.TimeDependent.Density
