/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Scope.Thermal
import QM.Finite.Ensemble.Cooling

/-!
# Entropy selection at fixed expectations

## Main results

* `cooling_selection` gives the common limit of all Gibbs fits of prescribed
  interior data for a finite collection of Hermitian observables.
-/

namespace DFT.Scope

open Matrix QM.Finite Filter Topology
open scoped ComplexOrder
noncomputable section

variable {d m : Type} [Fintype d] [Nonempty d] [DecidableEq d] [Fintype m]
  (S : Scope ℂ d m) {x : m → ℝ}

/-- Select a minimum internal energy state with maximal entropy. -/
def Selected (x : m → ℝ) (X : MState d) :=
  Ensemble.Cooling.Selected S.H0 (fun Y => S.dens Y.m = x) X

private lemma constrained_minimum {β : ℝ} (hb : 0 < β) {v : m → ℝ}
    (h : S.thermal β v = x) (Y : MState d) (hy : S.dens Y.m = x) :
    let G := gibbsState (S.isHermitian_ham v) β
    Ensemble.Cooling.energy S.H0 G - β⁻¹ * Sᵥₙ G ≤
      Ensemble.Cooling.energy S.H0 Y - β⁻¹ * Sᵥₙ Y := by
  intro G
  have he := (freeEnergy_gibbsState (S.isHermitian_ham v) hb).trans_le
    (freeEnergy_le (S.isHermitian_ham v) hb Y)
  change trv (S.ham v) G.m - β⁻¹ * Sᵥₙ G ≤ trv (S.ham v) Y.m - β⁻¹ * Sᵥₙ Y at he
  have hg : S.dens G.m = x := h
  rw [S.trv_ham, S.trv_ham, hg, hy] at he
  change trv S.H0 G.m - _ ≤ trv S.H0 Y.m - _
  linarith

private lemma selected_ground {X : MState d} (h : S.Selected x X)
    (hx : x ∈ intrinsicInterior ℝ S.Be) : ∃ v, S.IsEnsGS v X.m := by
  obtain ⟨v, Γ, hg, hd, _⟩ := S.ensemble_vrep hx
  have hX : X.m ∈ densMats := ⟨HermitianMat.zero_le_iff.mp X.nonneg, X.tr'⟩
  let Y : MState d := {
    M := ⟨Γ, hg.1.1.isHermitian.isSelfAdjoint⟩
    nonneg := HermitianMat.zero_le_iff.mpr hg.1.1
    tr := by
      refine (HermitianMat.trace_eq_re_trace (⟨Γ, hg.1.1.isHermitian.isSelfAdjoint⟩ :
        HermitianMat d ℂ)).trans ?_
      change Γ.trace.re = 1
      rw [hg.1.2, Complex.one_re] }
  have le : trv S.H0 X.m ≤ trv S.H0 Γ := (h.2 Y hd).1
  refine ⟨v, hX, le_antisymm ?_ (S.E_le_trv v hX)⟩
  rw [← hg.2, S.trv_ham, S.trv_ham, h.1, hd]
  exact add_le_add_left le _

/-- Cooling a fitted Gibbs state selects a unique ensemble. This holds for every
field path, with no regularity or boundedness assumption on the fields. -/
theorem cooling_selection (hx : x ∈ intrinsicInterior ℝ S.Be) :
    ∃ X : MState d, S.Selected x X ∧ (∀ Y, S.Selected x Y → Y = X) ∧
      (∃ v, S.IsEnsGS v X.m) ∧
      ∀ w : ℝ → m → ℝ, (∀ β : ℝ, 0 < β → S.thermal β (w β) = x) →
        Tendsto (fun β => gibbs (S.ham (w β)) β) atTop (𝓝 X.m) := by
  have hfit (β : ℝ) : ∃ v, 0 < β → S.thermal β v = x := by
    by_cases h : 0 < β
    · obtain ⟨v, hv⟩ := (show x ∈ Set.range (S.thermal β) by rwa [S.thermal_range h])
      exact ⟨v, fun _ => hv⟩
    exact ⟨0, fun hp => (h hp).elim⟩
  choose v hv using hfit
  let G (β : ℝ) := gibbsState (S.isHermitian_ham (v β)) β
  have hc : IsClosed {Y : MState d | S.dens Y.m = x} :=
    isClosed_eq (S.continuous_dens.comp MState.Continuous_Matrix) continuous_const
  have hm : Ensemble.Cooling.MidpointClosed (fun Y : MState d => S.dens Y.m = x) := by
    intro X Y Z hX hY he
    change Z.m = (1 / 2 : ℝ) • X.m + (1 / 2 : ℝ) • Y.m at he
    rw [he, S.dens_add, S.dens_smul, S.dens_smul, hX, hY, ← add_smul]
    norm_num
  obtain ⟨X, hX, hu, ht⟩ := Ensemble.Cooling.cooling S.H0 hc hm G
    (fun β hb => ⟨hv β hb, S.constrained_minimum hb (hv β hb)⟩)
  refine ⟨X, hX, hu, S.selected_ground hX hx, fun w hw => ?_⟩
  refine ((MState.Continuous_Matrix.tendsto X).comp ht).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with β hb
  exact S.gibbs_eq_of_thermal_eq hb ((hv β hb).trans (hw β hb).symm)

end
end DFT.Scope
