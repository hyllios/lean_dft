/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Spin.Uniqueness
import DFT.Continuum.Torus.TimeDependent.Density.Spin.Reproduction

/-!
# Lemma 3.11 for the spin-summed nonlinear equation

The H¹₂ state bounds need only hold almost everywhere. The single elliptic
equation gives reality and boundedness of each field. After the density
reproduction theorem, energy comparison identifies both spinor solutions.
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Set MeasureTheory

variable {N D : ℕ} [NeZero N] {σ : Type*} [Fintype σ]

/-- Spinful Lemma 3.11, including equal reconstructed fields, for arbitrary
initial spin-space entanglement and either simultaneous exchange symmetry. -/
theorem spin_nonlinear_uniqueness {v : Fn D} (hD : D ≤ 3) (hv : VeeAssumption v)
    {ρ ρ' ρ'' V W : ℝ → Fn D} {T c : ℝ} (hT : 0 < T) (hc : 0 < c)
    (hρ : InD ρ ρ' ρ'' T) (hr : ∀ t ∈ Icc 0 T, IsReal (ρ t))
    (hpos : ∀ t ∈ Icc 0 T, ∀ z, c ≤ (pointValue (ρ t) z).re)
    {mass : ℂ} (hM : ∀ t ∈ Icc 0 T, ρ t 0 = mass)
    {fermi : Bool} {f : (Fin N → σ) → Wf N D} (hs : SpinExchange fermi f)
    (h0 : spinSummedDensity f = ρ 0) (hj0 : (∑ i, -divCurrent (f i)) = ρ' 0)
    {x y : ℝ → (Fin N → σ) → Wf N D} (hx : SpinSolution v (spinNlsPot V ρ' x) f T x)
    (hy : SpinSolution v (spinNlsPot W ρ' y) f T y)
    (ha : ∀ i, ∃ B : ℝ, ∀ᵐ t ∂volume.restrict (Icc 0 T), MemH12 (x t i) ∧ normH12Sq (x t i) ≤ B)
    (hb : ∀ i, ∃ B : ℝ, ∀ᵐ t ∂volume.restrict (Icc 0 T), MemH12 (y t i) ∧ normH12Sq (y t i) ≤ B)
    (hxV : ∀ t ∈ Icc 0 T, IsSpinVPsi v (ρ t) (ρ'' t) (x t) (V t))
    (hyW : ∀ t ∈ Icc 0 T, IsSpinVPsi v (ρ t) (ρ'' t) (y t) (W t)) :
    EqOn x y (Icc 0 T) ∧ EqOn V W (Icc 0 T) := by
  classical
  have hA i := (ha i).imp fun B h => (boundedH12_iff_ae hT (hx i).1).2 h
  have hB i := (hb i).imp fun B h => (boundedH12_iff_ae hT (hy i).1).2 h
  have realField {z : ℝ → (Fin N → σ) → Wf N D} {U : ℝ → Fn D}
      (hz : ∀ i, ∃ B, ∀ t ∈ Icc 0 T, MemH12 (z t i) ∧ normH12Sq (z t i) ≤ B)
      (hu : ∀ t ∈ Icc 0 T, IsSpinVPsi v (ρ t) (ρ'' t) (z t) (U t)) :
      ∀ t ∈ Icc 0 T, IsReal (U t) := by
    intro t ht
    obtain ⟨P,hP,_,hun⟩ := spinVPsi_existsUnique hD hv hT hc hρ hr hpos hM (z t)
      (fun i => ((hz i).choose_spec t ht).1) ht
    exact hun _ (hu t ht) ▸ hP
  have vr := realField hA hxV
  have wr := realField hB hyW
  obtain ⟨Rx,_,sx⟩ := spin_density_reproduction hD hv hT hc hρ hr hpos x hs hA
    (fun t ht => ⟨vr t ht,hxV t ht⟩) hx h0 hj0
  obtain ⟨Ry,_,sy⟩ := spin_density_reproduction hD hv hT hc hρ hr hpos y hs hB
    (fun t ht => ⟨wr t ht,hyW t ht⟩) hy h0 hj0
  apply sx.unique_of_spinVPsi hD hv hc hρ hr hpos hs sy
    (spin_field_bounded hD hv hc hρ hpos x hA hxV) vr wr
    (common_spin_state_bound hA) (common_spin_state_bound hB) hxV hyW
  intro t ht m
  have h := congrFun ((Rx t ht).2.trans (Ry t ht).2.symm) m
  simpa only [Finset.sum_apply, Pi.neg_apply, Finset.sum_neg_distrib, neg_inj] using h

end DFT.Continuum.Torus.TimeDependent.Density
