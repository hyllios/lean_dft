/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Continuum.Torus.Grid.Singular.Weighted

/-!
# Soft repulsion on normalized mesh trials

The scale used to normalize the projected spinor is common
to all spin components. The error after summation depends
on the kinetic energy of the original state.

## Main results

* `trial_upper` places all sufficiently fine trial costs below any strict budget.
-/

namespace DFT.Continuum.Torus.Grid.Singular

noncomputable section
open Filter Topology MeasureTheory ForMathlib UnitAddTorus
open DFT.Continuum.Torus.GroundState QM.ManyBody.Torus.Ring
open Finset
open scoped ENNReal Real ComplexConjugate InnerProductSpace

variable {N n spin b : ℕ}

lemma scale_expect (V : Potential N) (b : ℕ) (u : TorusL2 (Fin N)) (z : ℂ) :
    V.expect (snap b) (sample b (z • boxWave u b)) =
      ‖z‖ ^ 2 * V.expect (snap b) (sample b u) := by
  have he : sample b (z • boxWave u b) = z • sample b u := by
    rw [sample, sample, Finset.smul_sum]
    refine sum_congr rfl fun k hk => ?_
    rw [← torusBasis_repr, map_smul, lp.coeFn_smul, Pi.smul_apply, torusBasis_repr,
      coeff_boxWave, ite_eq_left hk, smul_eq_mul, smul_smul]
  rw [he, Potential.expectation, Potential.expectation, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul z (sample b u)] with x hx
  rw [hx, Pi.smul_apply, norm_smul, mul_pow]
  ring

variable {W : ℕ → Potential (n + 1)} {C : ℝ} (v : UnitFermion n spin)

lemma trial_interaction {k : ℕ → ℕ} (hk : ∀ᶠ b in atTop, Dominated W C (k b) b)
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ b in atTop, gridW (W (k b)) b (trial v b) ≤
      ‖scale v b‖ ^ 2 * ((1 + δ) * interaction (W (sites b ^ 2)) v +
        (1 + 1 / δ) * (2 * C) * (n + 2 : ℝ) * (1 / ((b : ℝ) + 1)) * stateKinetic v) := by
  filter_upwards [trial_eq v, hk] with b hb hkb
  rw [gridW, interaction, kinetic_eq, mul_sum, mul_sum, ← sum_add_distrib, mul_sum]
  refine sum_le_sum fun s _ => ?_
  rw [samples, hb, scale_expect]
  exact mul_le_mul_of_nonneg_left (weighted hkb _ (v.val.prop.1 s) hd) (sq_nonneg _)

theorem trial_upper {k : ℕ → ℕ} (hk : ∀ᶠ b in atTop, Dominated W C (k b) b)
    {a c : ℝ} (ha : ∀ j, energy (W j) v ≤ a) (hc : a < c) :
    ∀ᶠ b in atTop, gridEnergy (W (k b)) b (trial v b) < c := by
  let T := stateKinetic v
  obtain ⟨δ, hd, he⟩ : ∃ δ : ℝ, 0 < δ ∧ T + (1 + δ) * (a - T) < c := by
    have hh : Tendsto (fun d : ℝ => T + (1 + d) * (a - T)) (𝓝[>] 0) (𝓝 a) := by
      have hx : Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      simpa [add_comm T] using ((hx.const_add 1).mul_const (a - T)).const_add T
    have hp : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d := self_mem_nhdsWithin
    exact (hp.and (hh.eventually (gt_mem_nhds hc))).exists
  have hr := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
    ((1 + 1 / δ) * (2 * C) * (n + 2 : ℝ))).mul_const T
  have ht := (gridK_limit v).add (((scale_limit v).norm.pow 2).mul
    (hr.const_add ((1 + δ) * (a - T))))
  rw [norm_one, one_pow, mul_zero, zero_mul, add_zero, one_mul] at ht
  filter_upwards [trial_interaction v hk hd, ht.eventually (gt_mem_nhds he)] with b hb hb'
  refine lt_of_le_of_lt (add_le_add le_rfl (hb.trans ?_)) hb'
  have hu : interaction (W (sites b ^ 2)) v ≤ a - T := by
    rw [le_sub_iff_add_le', show T = stateKinetic v from rfl]
    exact ha _
  exact mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hu (by positivity)) le_rfl) (sq_nonneg _)

end

end DFT.Continuum.Torus.Grid.Singular
