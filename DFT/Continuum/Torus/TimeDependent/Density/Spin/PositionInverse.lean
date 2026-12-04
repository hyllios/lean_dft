/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Position.MixedTime
import DFT.Continuum.Torus.TimeDependent.Density.Spin.Inverse
import DFT.Continuum.Torus.TimeDependent.Density.Spin.PositionData

/-!
# The local inverse problem for finite spin in position space

## Main results

* `spin_inverse_problem_position` constructs a common field for a general
  jointly exchanging spinor and proves uniqueness from the physical marginal.
  Statement pending approval.
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Set MeasureTheory ForMathlib UnitAddTorus Filter Topology
variable {D N : ℕ} [NeZero N] {σ : Type*} [Fintype σ]
local notation "Ispin" => (Fin N → σ)
local notation "X" => TorusL2 (Fin N × Fin D)
local notation "Y" => TorusL2 (Fin D)

/-- The finite-spin extension in Remark 2.9, with componentwise strong position
equations, a.e. spatial marginal at every time, and uniqueness of the state
and real mean-zero potential on the same closed time interval. -/
theorem spin_inverse_problem_position (hD : D ≤ 3) {v : UnitAddTorus (Fin D) → ℂ}
    (hv : PosVee v) {f : Ispin → X} {fermi : Bool} {ρ ρ' ρ'' : ℝ → Y} {T c : ℝ}
    (d : SpinPosData f fermi ρ ρ' ρ'' T c) :
    ∃ τ ∈ Ioc 0 T, ∃ (V : ℝ → Y) (x : ℝ → Ispin → X),
      PosAdmissible V τ ∧ (∀ i, IsPosSolution v V (f i) τ (fun t => x t i)) ∧
      (∀ i, ContinuousInMixedWs (fun t => x t i) τ) ∧
      (∀ t ∈ Icc 0 τ, SpinPositionExchange fermi (x t)) ∧
      (∀ t ∈ Icc 0 τ, spinDensityFn (x t) =ᵐ[torusMeasure (Fin D)] ρ t) ∧
      ∀ W y, PosAdmissible W τ → (∀ i, IsPosSolution v W (f i) τ (fun t => y t i)) →
        (∀ t ∈ Icc 0 τ, spinDensityFn (y t) =ᵐ[torusMeasure (Fin D)] ρ t) →
        EqOn y x (Icc 0 τ) ∧ EqOn W V (Icc 0 τ) := by
  classical
  obtain ⟨τ,hτ,A,u,hA,hu,hm,hex,hr,huniq⟩ :=
    spin_inverse_problem hD (posVee_veeAssumption hv) (spin_position_data hD d)
  let V : ℝ → Y := fun t => if h : MemL2 (A t) then fnToL2 (A t) h else 0
  let x : ℝ → Ispin → X := fun t i => if h : MemL2N (u t i) then wfToL2 (u t i) h else 0
  have hV t (ht : t ∈ Icc 0 τ) : mFourierCoeff (V t) = A t := by
    funext p
    simp only [V,(hA.1.1 t ht).memL2,↓reduceDIte,mFourierCoeff_fnToL2]
  have hx t (ht : t ∈ Icc 0 τ) i : toWf (x t i) = u t i := by
    simp only [x,((hu i).1.1 t ht).memL2N,↓reduceDIte,toWf_wfToL2]
  have hx' t (ht : t ∈ Icc 0 τ) : (fun i => toWf (x t i)) = u t := funext (hx t ht)
  have hc := hA.1.congr_Icc hV
  refine ⟨τ,hτ,V,x,⟨hc,fun t ht => ⟨?_,?_⟩⟩,
    fun i => ?_,fun i => ?_,fun t ht => ?_,fun t ht => ?_,?_⟩
  · have e := (isReal_iff_ae _ (hc.1 t ht).memL2).1 (by
      change IsReal (mFourierCoeff (V t))
      rw [hV t ht]
      exact (hA.2 t ht).1)
    rwa [fnToL2_mFourierCoeff] at e
  · rw [← mFourierCoeff_zero_eq_integral,hV t ht]
    exact (hA.2 t ht).2
  · exact (isPosSolution_iff hD hv hc.1 _ _).2
      ((hu i).congr_Icc hτ.1.le hV fun t ht => hx t ht i)
  · apply (contH12_iff_position _ _).1
    refine ⟨fun t ht => ?_,fun t ht => ?_⟩
    · change MemH12 (toWf (x t i))
      rw [hx t ht i]
      exact (hm i).1 t ht
    · apply ((hm i).2 t ht).congr'
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [hx s hs i,hx t ht i]
  · apply (spin_exchange_iff_position _ _).1
    rw [hx' t ht]
    exact hex t ht
  · apply (spin_density_iff_ae _ _ (integrable_torusL2 _)).1
    rw [hx' t ht]
    exact hr t ht
  · intro W y hW hy hyr
    have hWc : AdmissiblePot (fun t => mFourierCoeff (W t)) τ := by
      refine ⟨hW.1,fun t ht => ⟨(isReal_iff_ae _ (hW.1.1 t ht).memL2).2 ?_,?_⟩⟩
      · rw [fnToL2_mFourierCoeff]
        exact (hW.2 t ht).1
      · exact (mFourierCoeff_zero_eq_integral _).trans (hW.2 t ht).2
    obtain ⟨h₁,h₂⟩ := huniq (fun t => mFourierCoeff (W t)) (fun t i => toWf (y t i)) hWc
      (fun i => (isPosSolution_iff hD hv hW.1.1 _ _).1 (hy i))
      (fun t ht => (spin_density_iff_ae _ _ (integrable_torusL2 _)).2 (hyr t ht))
    refine ⟨fun t ht => funext fun i =>
      toWf_injective ((congrFun (h₁ ht) i).trans (hx t ht i).symm),
      fun t ht => eq_of_mFourierCoeff_eq (fun p => congrFun ((h₂ ht).trans (hV t ht).symm) p)⟩

end DFT.Continuum.Torus.TimeDependent.Density
