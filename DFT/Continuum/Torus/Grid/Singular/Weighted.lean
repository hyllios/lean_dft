/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Continuum.Torus.Grid.Singular.Sampling
import DFT.Continuum.Torus.Grid.Singular.Domination

/-!
# Weighted sampling errors

Split the squared norm into a slightly inflated continuum term
and a multiple of the squared sampling error. Only the latter
pays the full height of the softened interaction.

## Main results

* `weighted` gives the error estimate in a single spin component.
-/

namespace DFT.Continuum.Torus.Grid.Singular

noncomputable section
open Filter Topology MeasureTheory ForMathlib UnitAddTorus
open DFT.Continuum.Torus.GroundState QM.ManyBody.Torus.Ring
open Finset
open scoped ENNReal Real ComplexConjugate InnerProductSpace

variable {N n spin b : ℕ}

private lemma split_sq (a c : ℂ) {δ : ℝ} (hd : 0 < δ) :
    ‖a‖ ^ 2 ≤ (1 + δ) * ‖c‖ ^ 2 + (1 + 1 / δ) * ‖a - c‖ ^ 2 := by
  have hh : ‖a‖ ≤ ‖c‖ + ‖a - c‖ := by
    simpa [add_comm] using norm_add_le (a - c) c
  refine (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans ?_
  field_simp
  nlinarith only [sq_nonneg (δ * ‖c‖ - ‖a - c‖)]

private lemma weighted_sq {a c δ C : ℝ} (ha : 0 ≤ a) (hac : a ≤ c)
    (hb : a ≤ C * ((b : ℝ) + 1)) (hd : 0 < δ) (z w : ℂ) :
    a * ‖z‖ ^ 2 ≤ (1 + δ) * (c * ‖w‖ ^ 2) +
      (1 + 1 / δ) * (C * ((b : ℝ) + 1)) * ‖z - w‖ ^ 2 := by
  refine (mul_le_mul_of_nonneg_left (split_sq z w hd) ha).trans ?_
  rw [mul_add, ← mul_assoc, ← mul_assoc, mul_comm a, mul_comm a, mul_assoc (1 + δ)]
  gcongr

lemma probability_mass (u : TorusL2 (Fin N)) :
    (∫ x, probability u x ∂torusMeasure _) = ‖u‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [probability_ae u] with x hx
  rw [hx, real_inner_self_eq_norm_sq]

structure Dominated (W : ℕ → Potential (n + 1)) (C : ℝ) (k b : ℕ) : Prop where
  nonneg : 0 ≤ C
  comparison : ∀ x, (W k).value (snap b x) ≤ (W (sites b ^ 2)).value x
  height : ∀ x, (W k).value x ≤ C * ((b : ℝ) + 1)

variable {W : ℕ → Potential (n + 1)} {C : ℝ}

lemma weighted {k : ℕ} (hk : Dominated W C k b) (u : TorusL2 (Fin (n + 1)))
    (hu : MemWs 1 u) {δ : ℝ} (hd : 0 < δ) :
    (W k).expect (snap b) (sample b u) ≤
      (1 + δ) * (W (sites b ^ 2)).expect id u +
      (1 + 1 / δ) * (2 * C) * (n + 2 : ℝ) * (1 / ((b : ℝ) + 1)) * dirichlet u hu := by
  have hC := hk.nonneg
  let c := (1 + 1 / δ) * (C * ((b : ℝ) + 1))
  have he : c * ‖sample b u - u‖ ^ 2 ≤
      (1 + 1 / δ) * (2 * C) * (n + 2 : ℝ) * (1 / ((b : ℝ) + 1)) * dirichlet u hu := by
    have hh := sample_error b u hu
    push_cast at hh
    unfold c
    have he := mul_le_mul_of_nonneg_left hh
      (show 0 ≤ (1 + 1 / δ) * C / ((b : ℝ) + 1) by positivity)
    convert he using 1 <;> field_simp; ring
  refine le_trans ?_ (add_le_add le_rfl he)
  simp only [Potential.expect, id_eq]
  rw [← probability_mass, ← integral_const_mul, ← integral_const_mul, ← integral_add]
  · apply integral_mono_ae ((W k).integrable _ _)
    · exact ((regular_integrable _ u).const_mul _).add
        ((L1.integrable_coeFn (probability _)).const_mul _)
    filter_upwards [probability_ae (sample b u), probability_ae u,
      probability_ae (sample b u - u), Lp.coeFn_sub (sample b u) u] with x hx hy hz ht
    simp only [hx, hy, hz, ht, Pi.sub_apply]
    exact weighted_sq ((W k).nn _) (hk.comparison x) (hk.height _) hd _ _
  · exact (regular_integrable _ u).const_mul _
  exact (L1.integrable_coeFn (probability _)).const_mul _

end

end DFT.Continuum.Torus.Grid.Singular
