/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Continuum.Torus.Grid.Sampling
import DFT.Continuum.Torus.Grid.Kinetic
import DFT.Continuum.Torus.GroundState.EnergyForms

/-! # Interaction and one-body density of grid spinors -/

open Filter Topology MeasureTheory ForMathlib UnitAddTorus Finset
open DFT.Continuum.Torus.GroundState QM.ManyBody.Torus.Ring
open scoped Real ComplexConjugate InnerProductSpace ENNReal

namespace DFT.Continuum.Torus.Grid
noncomputable section

variable {N n spin b : ℕ}

/-- Nonnegative continuous diagonal many-particle interaction. -/
structure Potential (N : ℕ) where
  value : C(UnitAddTorus (Fin N), ℝ)
  nn : ∀ x, 0 ≤ value x

/-- Configuration probability in one spin component. -/
def probability (u : TorusL2 (Fin N)) : Lp ℝ 1 (torusMeasure (Fin N)) :=
  (innerSL ℝ (E := ℂ)).holderL (torusMeasure (Fin N)) 2 2 1 u u

lemma probability_ae (u : TorusL2 (Fin N)) :
    ⇑(probability u) =ᵐ[torusMeasure _] fun x ↦ ‖u x‖ ^ 2 :=
  ((innerSL ℝ (E := ℂ)).coeFn_holder (r := 1) u u).mono fun x hx ↦
    hx.trans (real_inner_self_eq_norm_sq (u x))

lemma prob_limit {u : ℕ → TorusL2 (Fin N)} {v : TorusL2 (Fin N)}
    (hu : Tendsto u atTop (𝓝 v)) :
    Tendsto (fun i ↦ probability (u i)) atTop (𝓝 (probability v)) :=
  by
    let B := (innerSL ℝ (E := ℂ)).holderL (torusMeasure (Fin N)) 2 2 1
    have ht := B.continuous₂.continuousAt.tendsto.comp (hu.prodMk_nhds hu)
    exact ht

namespace Potential
variable (W : Potential N)

/-- Expectation with the potential evaluated at the indicated positions. -/
def expect (x : UnitAddTorus (Fin N) → UnitAddTorus (Fin N)) (u : TorusL2 (Fin N)) :=
  ∫ z, W.value (x z) * probability u z ∂torusMeasure _

lemma expectation (x : UnitAddTorus (Fin N) → UnitAddTorus (Fin N)) (u : TorusL2 (Fin N)) :
    W.expect x u = ∫ z, W.value (x z) * ‖u z‖ ^ 2 ∂torusMeasure _ :=
  integral_congr_ae ((probability_ae u).mono fun _ hz ↦ congrArg (_ * ·) hz)

lemma nonneg (x : UnitAddTorus (Fin N) → UnitAddTorus (Fin N)) (u : TorusL2 (Fin N)) :
    0 ≤ W.expect x u := by
  rw [expectation]
  exact integral_nonneg fun _ ↦ mul_nonneg (W.nn _) (sq_nonneg _)

private lemma integrable (b : ℕ) (u : TorusL2 (Fin N)) :
    Integrable (fun z ↦ W.value (snap b z) * probability u z) (torusMeasure _) :=
  (L1.integrable_coeFn (probability u)).bdd_mul (c := ‖W.value‖)
    (f := fun z ↦ W.value (snap b z))
    (W.value.continuous.measurable.comp (snap_meas b)).aestronglyMeasurable
    (ae_of_all _ fun _ ↦ W.value.norm_coe_le_norm _)

private lemma compare (b : ℕ) (u v : TorusL2 (Fin N)) :
    ‖W.expect (snap b) u - W.expect (snap b) v‖ ≤ ‖W.value‖ * ‖probability u - probability v‖ := by
  rw [expect, expect, ← integral_sub (W.integrable b u) (W.integrable b v),
    L1.norm_eq_integral_norm, ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_ae
    ((W.integrable b u).sub (W.integrable b v)).norm
    ((L1.integrable_coeFn (probability u - probability v)).norm.const_mul ‖W.value‖) ?_)
  filter_upwards [Lp.coeFn_sub (probability u) (probability v)] with z hz
  simp only [Pi.sub_apply, hz, ← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_right (W.value.norm_coe_le_norm _) (norm_nonneg _)

lemma fixed (v : TorusL2 (Fin N)) :
    Tendsto (fun b ↦ W.expect (snap b) v) atTop (𝓝 (W.expect id v)) := by
  apply tendsto_integral_filter_of_dominated_convergence
    (fun z ↦ ‖W.value‖ * ‖probability v z‖)
  · exact Eventually.of_forall fun b ↦ (W.integrable b v).aestronglyMeasurable
  · filter_upwards with b
    filter_upwards with z
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (W.value.norm_coe_le_norm _) (norm_nonneg _)
  · exact (L1.integrable_coeFn (probability v)).norm.const_mul ‖W.value‖
  exact ae_of_all _ fun z ↦ ((W.value.continuous.tendsto z).comp (snap_limit z)).mul_const _

lemma limit {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    {u : ℕ → TorusL2 (Fin N)} {v : TorusL2 (Fin N)} (hu : Tendsto u atTop (𝓝 v)) :
    Tendsto (fun i ↦ W.expect (snap (m i)) (u i)) atTop (𝓝 (W.expect id v)) := by
  have ht := ((prob_limit hu).sub_const (probability v)).norm.const_mul ‖W.value‖
  rw [sub_self, norm_zero, mul_zero] at ht
  have he : Tendsto (fun i ↦ W.expect (snap (m i)) (u i) - W.expect (snap (m i)) v)
      atTop (𝓝 0) :=
    squeeze_zero_norm (fun i ↦ W.compare (m i) (u i) v) ht
  simpa [Function.comp_def] using he.add ((W.fixed v).comp hm)

end Potential

/-- Piecewise constant spinor, with the physical lattice normalization. -/
def samples (b : ℕ) (u : UnitFermion n spin) : RingSpinor (n + 1) spin :=
  fun s ↦ sample b (u.val.val s)

/-- One-body density on the cells. -/
def gridDensity (b : ℕ) (u : UnitFermion n spin) : CircleL1 :=
  densityPairing (samples b u) (samples b u)

/-- One-body density of a continuum state as an L¹ function. -/
def density (u : UnitFermion n spin) : CircleL1 := densityEmbedding (stateDensity u)

lemma normalized (u : UnitFermion n spin) (hb : OnGrid b u) :
    ∑ s, ‖samples b u s‖ ^ 2 = 1 := by
  refine Eq.trans (sum_congr rfl fun s _ ↦ ?_) u.prop
  exact (sample_sq b _).trans (congrArg (fun w : TorusL2 _ ↦ ‖w‖ ^ 2) (hb s))

variable (W : Potential (n + 1))

/-- Sampled interaction, summed over all spin configurations. -/
def gridW (b : ℕ) (u : UnitFermion n spin) := ∑ s, W.expect (snap b) (samples b u s)

def gridEnergy (b : ℕ) (u : UnitFermion n spin) := gridK b u + gridW W b u

def interaction (u : UnitFermion n spin) := ∑ s, W.expect id (u.val.val s)

def energy (u : UnitFermion n spin) := stateKinetic u + interaction W u

lemma kinetic_le (b : ℕ) (u : UnitFermion n spin) : gridK b u ≤ gridEnergy W b u :=
  le_add_of_nonneg_right (sum_nonneg fun _ _ ↦ W.nonneg _ _)

lemma grid_nn (b : ℕ) (u : UnitFermion n spin) : 0 ≤ gridEnergy W b u :=
  (gridK_nn b u).trans (kinetic_le W b u)

lemma energy_nn (u : UnitFermion n spin) : 0 ≤ energy W u := by
  unfold energy stateKinetic spinorKinetic interaction
  exact add_nonneg (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _)
    (sum_nonneg fun _ _ ↦ W.nonneg _ _)

variable {m : ℕ → ℕ} {u : ℕ → UnitFermion n spin} {v : UnitFermion n spin}

lemma samples_limit (hm : Tendsto m atTop atTop)
    (hu : ∀ s, Tendsto (fun i ↦ (u i).val.val s) atTop (𝓝 (v.val.val s))) :
    Tendsto (fun i ↦ samples (m i) (u i)) atTop (𝓝 v.val.val) :=
  tendsto_pi_nhds.mpr fun s ↦ sample_congr hm (hu s)

lemma density_limit (hm : Tendsto m atTop atTop)
    (hu : ∀ s, Tendsto (fun i ↦ (u i).val.val s) atTop (𝓝 (v.val.val s))) :
    Tendsto (fun i ↦ gridDensity (m i) (u i)) atTop (𝓝 (density v)) := by
  have ht := samples_limit hm hu
  have hh := densityPairing.continuous₂.continuousAt.tendsto.comp (ht.prodMk_nhds ht)
  rw [density, stateDensity, densityEmbedding_diagonal v.val]
  exact hh

lemma interaction_limit (hm : Tendsto m atTop atTop)
    (hu : ∀ s, Tendsto (fun i ↦ (u i).val.val s) atTop (𝓝 (v.val.val s))) :
    Tendsto (fun i ↦ gridW W (m i) (u i)) atTop (𝓝 (interaction W v)) := by
  exact tendsto_finsetSum univ fun s _ ↦ W.limit hm (sample_congr hm (hu s))

lemma energy_lower (hm : Tendsto m atTop atTop)
    (hu : ∀ s, Tendsto (fun i ↦ (u i).val.val s) atTop (𝓝 (v.val.val s)))
    {a : ℝ} (he : ∀ i, gridEnergy W (m i) (u i) ≤ a) : energy W v ≤ a := by
  rw [energy, ← le_sub_iff_add_le]
  exact lower hm hu ((tendsto_const_nhds (x := a)).sub (interaction_limit W hm hu))
    fun i ↦ le_sub_iff_add_le.mpr (he i)

end
end DFT.Continuum.Torus.Grid
