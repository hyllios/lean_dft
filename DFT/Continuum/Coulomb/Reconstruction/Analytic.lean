/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Coulomb.Reconstruction.Residual
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Analytic continuation of a difference of nuclear potentials

## Main results

* `constant_off_centres` extends constancy on a single open patch to
  the complement of both sets of nuclear positions.
-/

noncomputable section

namespace DFT.Continuum.Coulomb.Reconstruction

open QuantumMechanics QuantumMechanics.SpaceDQuantumSystem SpaceDHilbertSpace
open QM.Schrodinger QM.Schrodinger.HVZ QM.Schrodinger.Kato
open MeasureTheory Set Filter Topology

variable {N K J : ℕ} {R : Fin K → Kato.R3} {Z : Fin K → ℝ}
  {S : Fin J → Kato.R3} {W : Fin J → ℝ} {u : MolecularTrial N} {ρ : Kato.R3 → ℝ}

private lemma analytic_distance {x y : Kato.R3} (h : x ≠ y) :
    AnalyticAt ℝ (fun r ↦ ‖r - y‖) x := by
  have ha : AnalyticAt ℝ (fun r ↦ ‖r - y‖ ^ 2) x := by
    simp_rw [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    refine Finset.analyticAt_fun_sum _ fun i _ ↦ ?_
    exact (((EuclideanSpace.proj i : Kato.R3 →L[ℝ] ℝ).analyticAt x).sub
      (analyticAt_const (v := y i))).pow 2
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  have hl := (analyticAt_log (pow_pos hp 2)).comp (f := fun r ↦ ‖r - y‖ ^ 2) ha
  have he := (hl.div (analyticAt_const (v := (2 : ℝ))) (by norm_num)).rexp
  refine he.congr ?_
  filter_upwards [continuousAt_id.eventually_ne h] with z hz
  change z ≠ y at hz
  change Real.exp (Real.log (‖z - y‖ ^ 2) / 2) = ‖z - y‖
  rw [Real.log_pow, Nat.cast_ofNat, mul_div_cancel_left₀ _ (by norm_num),
    Real.exp_log (norm_pos_iff.mpr (sub_ne_zero.mpr hz))]

lemma analytic_nuclear {x : Kato.R3} (hx : x ∉ range R) (Z : Fin K → ℝ) :
    AnalyticAt ℝ (nuclearPotential R Z) x := by
  unfold nuclearPotential
  refine Finset.analyticAt_fun_sum _ fun k _ ↦ ?_
  have h : x ≠ R k := fun he ↦ hx ⟨k, he.symm⟩
  exact analyticAt_const.div (analytic_distance h) (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h))

theorem constant_off_centres {x : Kato.R3} {c : ℝ} (hx : x ∉ range R ∪ range S)
    (he : ∀ᶠ y in 𝓝 x, difference R Z S W y = c) :
    ∀ y, y ∉ range R ∪ range S → difference R Z S W y = c := by
  have hr : 1 < Module.rank ℝ Kato.R3 :=
    Module.one_lt_rank_of_one_lt_finrank (by simp [Kato.R3])
  have hc := ((finite_range R).union (finite_range S)).countable.isConnected_compl_of_one_lt_rank hr
  have ha : AnalyticOnNhd ℝ (difference R Z S W) (range R ∪ range S)ᶜ := by
    intro y hy
    exact (analytic_nuclear (fun h ↦ hy (Or.inl h)) Z).sub
      (analytic_nuclear (fun h ↦ hy (Or.inr h)) W)
  exact fun _ hy ↦ ha.eqOn_of_preconnected_of_eventuallyEq
    (g := fun _ ↦ c) (fun _ _ ↦ analyticAt_const) hc.isPreconnected hx he hy

end DFT.Continuum.Coulomb.Reconstruction
