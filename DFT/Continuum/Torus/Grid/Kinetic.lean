/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Continuum.Torus.Grid.Symbol
import ForMathlib.Analysis.Fourier.TorusRellich
import DFT.Continuum.Torus.GroundState.EnergyCompactness

/-! # Lower and upper kinetic estimates for interacting ring meshes -/

open Filter Topology MeasureTheory ForMathlib UnitAddTorus Finset
open DFT.Continuum.Torus.GroundState QM.ManyBody.Torus.Ring
open scoped Real ComplexConjugate InnerProductSpace ENNReal

namespace DFT.Continuum.Torus.Grid
noncomputable section

variable {N n spin b : ℕ}

/-- Squared derivative norm of one continuum component. -/
def dirichlet (u : TorusL2 (Fin N)) (hu : MemWs 1 u) :=
  ∑ j : Fin N, ‖(hu (Pi.single j 1) (by simp)).choose‖ ^ 2

lemma dirichlet_sum (u : TorusL2 (Fin N)) (hu : MemWs 1 u) :
    HasSum (fun k ↦ kSq k * ‖mFourierCoeff u k‖ ^ 2) (dirichlet u hu) := by
  let f (k : Mom N) := (1 + kSq k) * ‖mFourierCoeff u k‖ ^ 2
  have hb : u ∈ torusH1Ball N (‖u‖ ^ 2 + dirichlet u hu) :=
    (mem_torusH1Ball_iff u hu _).mpr le_rfl
  have hs : Summable f := hb.1
  have he : ∑' k, f k = ‖u‖ ^ 2 + dirichlet u hu := by
    exact le_antisymm hb.2 ((mem_torusH1Ball_iff u hu _).mp ⟨hs, le_rfl⟩)
  have ht := hs.hasSum.sub (summable_sq_mFourierCoeff u).hasSum
  rw [he, ← norm_sq_eq_tsum_mFourierCoeff, add_sub_cancel_left] at ht
  simpa only [f, Pi.sub_apply, add_mul, one_mul, add_sub_cancel_left] using ht

lemma kinetic_nn (b : ℕ) (u : TorusL2 (Fin N)) : 0 ≤ kinetic b u :=
  sum_nonneg fun k _ ↦ mul_nonneg (symbol_pos b k) (sq_nonneg _)

lemma kinetic_upper (b : ℕ) (u : TorusL2 (Fin N)) (hu : MemWs 1 u) :
    kinetic b u ≤ dirichlet u hu := by
  have hs := dirichlet_sum u hu
  rw [← hs.tsum_eq]
  exact le_trans (sum_le_sum fun k _ ↦
    mul_le_mul_of_nonneg_right (symbol_upper b k) (sq_nonneg _))
    (hs.summable.sum_le_tsum _ (fun k _ ↦ mul_nonneg (kSq_nonneg _) (sq_nonneg _)))

/-- The box condition for a trigonometric interpolant. -/
def Band (b : ℕ) (u : TorusL2 (Fin N)) := boxWave u b = u

lemma projection_band (b : ℕ) (u : TorusL2 (Fin N)) : Band b (boxWave u b) := by
  apply torusBasis.repr.injective
  ext k
  rw [torusBasis_repr, torusBasis_repr, coeff_boxWave, coeff_boxWave]
  split <;> rfl

lemma kinetic_lower (u : TorusL2 (Fin N)) (hu : MemWs 1 u) (hb : Band b u) :
    dirichlet u hu ≤ 4 * kinetic b u := by
  rw [← (dirichlet_sum u hu).tsum_eq, tsum_eq_sum (s := modes N b), kinetic, mul_sum]
  · refine sum_le_sum fun k hk ↦ ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (coercive hk) (sq_nonneg _)
  intro k hk
  have he : mFourierCoeff u k = 0 := by
    conv_lhs => rw [← (show boxWave u b = u from hb)]
    rw [coeff_boxWave, ite_eq_right hk]
  simp [he]

lemma low_modes (s : Finset (Fin N → ℤ)) {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    {u : ℕ → TorusL2 (Fin N)} {v : TorusL2 (Fin N)} (hu : Tendsto u atTop (𝓝 v)) :
    Tendsto (fun i ↦ ∑ k ∈ s, kineticSymbol (m i) k * ‖mFourierCoeff (u i) k‖ ^ 2)
      atTop (𝓝 (∑ k ∈ s, kSq k * ‖mFourierCoeff v k‖ ^ 2)) := by
  refine tendsto_finsetSum s fun k _ ↦ ((symbol_limit k).comp hm).mul ?_
  simp only [← torusBasis_repr, HilbertBasis.repr_apply_apply]
  exact ((tendsto_const_nhds.inner hu).norm.pow 2)

lemma kinetic_limit (u : TorusL2 (Fin N)) (hu : MemWs 1 u) :
    Tendsto (fun b ↦ kinetic b u) atTop (𝓝 (dirichlet u hu)) := by
  apply tendsto_order.mpr
  refine ⟨fun a ha ↦ ?_, fun c hc ↦ Eventually.of_forall fun b ↦
    (kinetic_upper b u hu).trans_lt hc⟩
  obtain ⟨s, hs⟩ := ((dirichlet_sum u hu).eventually (lt_mem_nhds ha)).exists
  have ht := low_modes s tendsto_id (tendsto_const_nhds (x := u))
  filter_upwards [ht.eventually (lt_mem_nhds hs), (modes_tendsto N).eventually
    (eventually_ge_atTop s)] with b he hsub
  exact he.trans_le (sum_le_sum_of_subset_of_nonneg hsub
    fun k _ _ ↦ mul_nonneg (symbol_pos _ _) (sq_nonneg _))


/-- A normalized fermionic interpolant with frequencies in the mesh box. -/
def OnGrid (b : ℕ) (u : UnitFermion n spin) := ∀ s, Band b (u.val.val s)

/-- Spin-summed lattice kinetic energy in the same normalization as the continuum. -/
def gridK (b : ℕ) (u : UnitFermion n spin) := ∑ s, kinetic b (u.val.val s)

lemma gridK_nn (b : ℕ) (u : UnitFermion n spin) : 0 ≤ gridK b u :=
  sum_nonneg fun _ _ ↦ kinetic_nn _ _

lemma kinetic_eq (u : UnitFermion n spin) :
    stateKinetic u = ∑ s, dirichlet (u.val.val s) (u.val.prop.1 s) := by
  unfold stateKinetic spinorKinetic dirichlet
  rw [sum_comm]

lemma controlled (u : UnitFermion n spin) (hb : OnGrid b u) :
    stateKinetic u ≤ 4 * gridK b u := by
  rw [kinetic_eq, gridK, mul_sum]
  exact sum_le_sum fun s _ ↦ kinetic_lower _ _ (hb s)

/-- Strong L² convergence and a converging energy ceiling suffice for the lower bound. -/
lemma lower {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    {u : ℕ → UnitFermion n spin} {v : UnitFermion n spin}
    (hu : ∀ s, Tendsto (fun i ↦ (u i).val.val s) atTop (𝓝 (v.val.val s)))
    {g : ℕ → ℝ} {a : ℝ} (hg : Tendsto g atTop (𝓝 a))
    (he : ∀ i, gridK (m i) (u i) ≤ g i) : stateKinetic v ≤ a := by
  rw [kinetic_eq]
  have h := tendsto_finsetSum univ fun s _ ↦ (dirichlet_sum (v.val.val s) (v.val.prop.1 s))
  apply le_of_tendsto h
  filter_upwards with S
  refine le_of_tendsto_of_tendsto (tendsto_finsetSum univ fun s _ ↦ low_modes S hm (hu s)) hg ?_
  filter_upwards [((modes_tendsto _).comp hm).eventually (eventually_ge_atTop S)] with i hi
  refine le_trans ?_ (he i)
  exact sum_le_sum fun s _ ↦ sum_le_sum_of_subset_of_nonneg hi
    (fun k _ _ ↦ mul_nonneg (symbol_pos _ _) (sq_nonneg _))

end
end DFT.Continuum.Torus.Grid
