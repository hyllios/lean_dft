/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Continuum.Torus.Grid.Singular.Lower

/-!
# Identifying the extended interaction integral

The supremum of the regularized energies depends only on
the limiting multiplication potential up to null sets.

## Main results

* `cost_eq` identifies the state cost, including infinite values.
* `congr_ae` proves independence of the regularization.
-/

namespace DFT.Continuum.Torus.Grid.Singular

noncomputable section
open Filter Topology MeasureTheory ForMathlib UnitAddTorus
open DFT.Continuum.Torus.GroundState QM.ManyBody.Torus.Ring
open scoped ENNReal

variable {n spin : ℕ} (W : ℕ → Potential (n + 1))

def potential (x : UnitAddTorus (Fin (n + 1))) :=
  ⨆ j, ENNReal.ofReal ((W j).value x)

def term (u : TorusL2 (Fin (n + 1))) :=
  ∫⁻ x, potential W x * ENNReal.ofReal (‖u x‖ ^ 2) ∂torusMeasure _

lemma regular_integrable {N : ℕ} (V : Potential N) (u : TorusL2 (Fin N)) :
    Integrable (fun x => V.value x * probability u x) (torusMeasure _) :=
  (L1.integrable_coeFn (probability u)).bdd_mul (c := ‖V.value‖)
    V.value.continuous.measurable.aestronglyMeasurable
    (ae_of_all _ fun _ => V.value.norm_coe_le_norm _)

lemma expectation (u : TorusL2 (Fin (n + 1))) (V : Potential (n + 1)) :
    ENNReal.ofReal (V.expect id u) =
      ∫⁻ x, ENNReal.ofReal (V.value x) * ENNReal.ofReal (‖u x‖ ^ 2) ∂torusMeasure _ := by
  have hi := regular_integrable V u
  simp only [Potential.expect, id_eq]
  rw [ofReal_integral_eq_lintegral_ofReal hi]
  · apply lintegral_congr_ae
    filter_upwards [probability_ae u] with x hx
    rw [hx, ENNReal.ofReal_mul (V.nn x)]
  filter_upwards [probability_ae u] with x hx
  change 0 ≤ V.value x * probability u x
  rw [hx]
  exact mul_nonneg (V.nn x) (sq_nonneg _)

variable {W} (hw : Increasing W)
include hw

lemma expect_limit (u : TorusL2 (Fin (n + 1))) :
    Tendsto (fun j => ENNReal.ofReal ((W j).expect id u)) atTop (𝓝 (term W u)) := by
  let f := fun j x => ENNReal.ofReal ((W j).value x) * ENNReal.ofReal (‖u x‖ ^ 2)
  have he (j) : AEMeasurable (f j) (torusMeasure _) :=
    (W j).value.continuous.measurable.ennreal_ofReal.aemeasurable.mul
      (((Lp.aestronglyMeasurable u).aemeasurable).norm.pow_const 2).ennreal_ofReal
  have hm (x) : Monotone fun j => f j x :=
    fun _ _ h => mul_le_mul_left (ENNReal.ofReal_le_ofReal (hw x h)) _
  have hid : term W u = ⨆ j, ∫⁻ x, f j x ∂torusMeasure _ := by
    rw [← lintegral_iSup' he (ae_of_all _ hm)]
    exact lintegral_congr_ae (ae_of_all _ fun x => ENNReal.iSup_mul _ _)
  rw [hid]
  simp_rw [expectation]
  exact tendsto_atTop_iSup (f := fun j => ∫⁻ x, f j x ∂torusMeasure _)
    (fun _ _ h => lintegral_mono fun x => hm x h)

theorem cost_eq (u : UnitFermion n spin) :
    (⨆ j, ENNReal.ofReal (energy (W j) u)) =
      ENNReal.ofReal (stateKinetic u) + ∑ s, term W (u.val.val s) := by
  have hm : Monotone fun j => ENNReal.ofReal (energy (W j) u) := by
    intro i j h
    apply ENNReal.ofReal_le_ofReal
    exact le_of_tendsto_of_tendsto (state_recovery (W i) u).2.2.2
      (state_recovery (W j) u).2.2.2
      (Eventually.of_forall fun _ => grid_mono hw _ _ h)
  refine tendsto_nhds_unique (tendsto_atTop_iSup hm) ?_
  have hk : 0 ≤ stateKinetic u := by
    unfold stateKinetic spinorKinetic
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hh (j) : ENNReal.ofReal (energy (W j) u) =
      ENNReal.ofReal (stateKinetic u) + ∑ s, ENNReal.ofReal ((W j).expect id (u.val.val s)) := by
    have hn (s) := (W j).nonneg id (u.val.val s)
    rw [energy, interaction, ENNReal.ofReal_add hk (Finset.sum_nonneg fun s _ => hn s),
      ENNReal.ofReal_sum_of_nonneg fun s _ => hn s]
  simp_rw [hh]
  exact tendsto_const_nhds.add (tendsto_finsetSum _ fun s _ => expect_limit hw _)

theorem congr_ae {V : ℕ → Potential (n + 1)} (hv : Increasing V)
    (h : potential W =ᵐ[torusMeasure _] potential V) (spin : ℕ) :
    search W spin = search V spin := by
  funext ρ
  unfold search
  refine iInf_congr fun u => iInf_congr fun _ => ?_
  rw [cost_eq hw, cost_eq hv]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun s _ => lintegral_congr_ae ?_)
  filter_upwards [h] with x hx
  rw [hx]

end

end DFT.Continuum.Torus.Grid.Singular
