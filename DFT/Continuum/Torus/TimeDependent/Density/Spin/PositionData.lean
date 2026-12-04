/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Spin.InverseUpgrade
import DFT.Continuum.Torus.TimeDependent.Density.Position.DensityTime
import DFT.Continuum.Torus.TimeDependent.Density.Position.Main
import QM.ManyBody.Torus.Position.SpinMarginal

/-!
# Finite-spin data in position space

## Main results

* `spin_current_iff_position` identifies compatibility in the sense of distributions.
* `spin_position_data` transfers the original physical hypotheses to Fourier space.
  Statements pending approval.
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Set ForMathlib UnitAddTorus MeasureTheory
open scoped ComplexOrder lp

variable {D N : ℕ} [NeZero N] {σ : Type*} [Fintype σ]
local notation "Ispin" => (Fin N → σ)
local notation "X" => TorusL2 (Fin N × Fin D)
local notation "Y" => TorusL2 (Fin D)

/-- Representatives of the distributional negative divergences of the orbital currents
sum to the prescribed density velocity. At the initial mixed regularity each is in L². -/
def SpinPositionCurrent (ψ : Ispin → X) (r : Y) : Prop :=
  ∃ (j : Ispin → Y) (g : Ispin → Fin D → X), (∑ i, j i) = r ∧
    (∀ i a, HasWeakDerivMulti (Pi.single (0,a) 1) (ψ i) (g i a)) ∧
    ∀ i (φ : (Fin D → ℝ) → ℂ), IsTorusTest φ →
      ∫ z in torusBox (Fin D), j i (torusProj z) * φ z = ∑ a, ∫ z in torusBox (Fin D),
        (currentFn (ψ i) (fun b => ⇑(g i b)) a (torusProj z) : ℂ) * pderiv a φ z

/-- Weak compatibility uses the true spin sum without individual reproduction. -/
theorem spin_current_iff_position (hD : D ≤ 3) (ψ : Ispin → X) (r : Y)
    (hs : ∀ i, MemWs 2 (ψ i)) (hm : ∀ i, MemH12Pos (ψ i)) :
    (∑ i, -divCurrent (toWf (ψ i))) = mFourierCoeff r ↔ SpinPositionCurrent ψ r := by
  classical
  let x i := toWf (ψ i)
  have h2 i : MemHsN 2 (x i) := (memHsN_iff_memWs 2 _ (memL2N_toWf _)).2
    (by rw [wfToL2_toWf]; exact hs i)
  have h12 i : MemH12 (x i) := (memH12Pos_iff _ (memL2N_toWf _)).1
    (by rw [wfToL2_toWf]; exact hm i)
  have he (j : Ispin → Y) (m : Mom D) :
      mFourierCoeff (⇑(∑ i, j i)) m = ∑ i, mFourierCoeff (j i) m := by
    simp only [← torusBasis_repr, map_sum, lp.coeFn_sum, Finset.sum_apply]
  have test (i : Ispin) (j : Y) (g : Fin D → X)
      (hg : ∀ a, HasWeakDerivMulti (Pi.single (0,a) 1) (ψ i) (g a)) :=
    neg_divCurrent_iff_weak (h2 i) g (by simpa [x,wfToL2_toWf] using hg) j
  constructor
  · intro h
    have hL i := (divCurrent_memHs_zero hD (h12 i)).neg.memL2
    let j i := fnToL2 (-divCurrent (x i)) (hL i)
    have hcoeff i m : mFourierCoeff (j i) m = -divCurrent (x i) m := mFourierCoeff_fnToL2 _ _ _
    have hg i (a : Fin D) := hs i (Pi.single (0,a) 1) (by simp)
    choose g hg using hg
    refine ⟨j,g,eq_of_mFourierCoeff_eq (fun m => ?_),hg,fun i => ?_⟩
    · rw [he]
      simpa only [hcoeff, Finset.sum_apply, Pi.neg_apply,x] using congrFun h m
    · have ht := (test i (j i) (g i) (hg i)).1 (hcoeff i)
      simpa only [x,wfToL2_toWf] using ht
  · rintro ⟨j,g,hr,hg,ht⟩
    funext m
    rw [←hr,he]
    simp only [Finset.sum_apply,Pi.neg_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact ((test i (j i) (g i) (hg i)).2 (by simpa only [x,wfToL2_toWf] using ht i) m).symm

/-- Simultaneous coordinate and spin exchange in the physical Hilbert space. -/
def SpinPositionExchange (fermi : Bool) (ψ : Ispin → X) : Prop :=
  ∀ (π : Equiv.Perm (Fin N)) i, Lp.compMeasurePreserving
    (fun y : UnitAddTorus (Fin N × Fin D) => y ∘ particlePerm π)
    (measurePreserving_comp_equiv (particlePerm π)) (ψ (i ∘ π)) =
      (if fermi then ((Equiv.Perm.sign π : ℤ) : ℂ) else 1) • ψ i

omit [NeZero N] [Fintype σ] in
/-- Joint spatial and spin exchange agrees in both representations on the full L² domain. -/
theorem spin_exchange_iff_position (fermi : Bool) (ψ : Ispin → X) :
    SpinExchange fermi (fun i => toWf (ψ i)) ↔ SpinPositionExchange fermi ψ := by
  constructor
  · intro h π i
    apply eq_of_mFourierCoeff_eq
    intro n
    rw [← wfToL2_toWf (ψ (i ∘ π)),← wfToL2_toWf (ψ i),mFourierCoeff_comp_particlePerm,
      mFourierCoeff_smul_wfToL2]
    exact h π i (Function.curry n)
  · intro h π i p
    have hs := h π i
    rw [←wfToL2_toWf (ψ (i ∘ π)),←wfToL2_toWf (ψ i)] at hs
    have e := congrArg (fun z : X => mFourierCoeff (⇑z) (Function.uncurry p)) hs
    simpa only [mFourierCoeff_comp_particlePerm,mFourierCoeff_smul_wfToL2,
      Function.curry_uncurry] using e

/-- Physical data for the finite-spin extension of Theorem 2.6. -/
structure SpinPosData (ψ : Ispin → X) (fermi : Bool) (ρ ρ' ρ'' : ℝ → Y) (T c : ℝ) : Prop where
  time_pos : 0 < T
  lower_pos : 0 < c
  spatial : ∀ i, MemWs 2 (ψ i)
  mixed : ∀ i, MemH12Pos (ψ i)
  exchange : SpinPositionExchange fermi ψ
  unit : ∑ i, ‖ψ i‖ ^ 2 = 1
  trajectory : ContinuousInWs 4 ρ T ∧ HasDerivativeInWs 2 ρ ρ' T ∧ ContinuousInWs 2 ρ' T ∧
    HasDerivativeInWs 0 ρ' ρ'' T ∧ ContinuousInWs 0 ρ'' T
  mass : ∀ t ∈ Icc 0 T, ∫ z, ρ t z ∂torusMeasure (Fin D) = N
  positive : ∀ t ∈ Icc 0 T, ∀ᵐ z ∂torusMeasure (Fin D), (c : ℂ) ≤ ρ t z
  density : spinDensityFn ψ =ᵐ[torusMeasure (Fin D)] ρ 0
  current : SpinPositionCurrent ψ (ρ' 0)

/-- The physical data imply precisely the hypotheses used in the coupled proof. -/
theorem spin_position_data (hD : D ≤ 3) {ψ : Ispin → X} {fermi : Bool} {ρ ρ' ρ'' : ℝ → Y} {T c : ℝ}
    (d : SpinPosData ψ fermi ρ ρ' ρ'' T c) :
    SpinInverseData (fun i => toWf (ψ i)) fermi (fun t => mFourierCoeff (ρ t))
      (fun t => mFourierCoeff (ρ' t)) (fun t => mFourierCoeff (ρ'' t)) T c := by
  have htraj := (inD_iff_position ρ ρ' ρ'' T).2 d.trajectory
  have hL (t : ℝ) : MemL2 (mFourierCoeff (ρ t)) := summable_sq_mFourierCoeff (ρ t)
  have m t (ht : t ∈ Icc 0 T) : mFourierCoeff (ρ t) 0 = N :=
    (mFourierCoeff_zero_eq_integral _).trans (d.mass t ht)
  refine ⟨⟨d.time_pos,d.lower_pos,htraj,fun t ht => ?_,fun t ht => ?_,
    fun t ht => (m t ht).trans (m 0 ⟨le_rfl,d.time_pos.le⟩).symm⟩,?_,fun i => ?_,fun i => ?_,?_,m,
    (spin_density_iff_ae ψ _ (integrable_torusL2 _)).2 d.density,
    (spin_current_iff_position hD ψ _ d.spatial d.mixed).2 d.current⟩
  · apply (isReal_iff_ae _ (hL t)).2
    rw [fnToL2_mFourierCoeff]
    filter_upwards [d.positive t ht] with z hz
    exact ((Complex.le_def.1 hz).2).symm.trans (by simp)
  · apply (forall_le_pointValue_iff_ae _ (summable_of_memHs_two hD (memHs_two_of_memHs_four
      (htraj.1.1 t ht))) (hL t) c).2
    rw [fnToL2_mFourierCoeff]
    filter_upwards [d.positive t ht] with z hz
    exact (Complex.le_def.1 hz).1
  · exact (spin_exchange_iff_position fermi ψ).2 d.exchange
  · apply (memHsN_iff_memWs 2 _ (memL2N_toWf _)).2
    simpa only [wfToL2_toWf] using d.spatial i
  · apply (memH12Pos_iff _ (memL2N_toWf _)).1
    simpa only [wfToL2_toWf] using d.mixed i
  · simpa only [normL2SqN_toWf] using d.unit

end DFT.Continuum.Torus.TimeDependent.Density
