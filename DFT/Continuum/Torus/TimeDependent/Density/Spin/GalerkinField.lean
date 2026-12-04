/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Spin.FieldContinuity
import DFT.Continuum.Torus.TimeDependent.Density.Spin.GalerkinODE
import DFT.Continuum.Torus.TimeDependent.Density.Momentum.Existence.Galerkin

/-!
# Common finite-spin elliptic and Galerkin fields

## Main results

* `spinEllipticField_spec` gives the unique shared field on the mixed domain.
* `spinCutoffField_time` supplies the time continuity used in Picard iteration.
  Statements pending approval.
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Set Filter Topology
open scoped ComplexConjugate

variable {N D : ℕ} [NeZero N] {σ : Type*} [Fintype σ]

/-- Density assumptions entering the elliptic equation, independently of the state. -/
structure SpinFieldData (ρ ρ' ρ'' : ℝ → Fn D) (T c : ℝ) : Prop where
  time_pos : 0 < T
  lower_pos : 0 < c
  trajectory : InD ρ ρ' ρ'' T
  real : ∀ t ∈ Icc 0 T, IsReal (ρ t)
  positive : ∀ t ∈ Icc 0 T, ∀ z, c ≤ (pointValue (ρ t) z).re
  mass : ∀ t ∈ Icc 0 T, ρ t 0 = ρ 0 0

/-- Select the real shared field wherever the elliptic equation admits one. -/
noncomputable def spinEllipticField (v r a : Fn D) (x : (Fin N → σ) → Wf N D) : Fn D := by
  classical
  exact if h : ∃ V, IsReal V ∧ IsSpinVPsi v r a x V then h.choose else 0

/-- The canonical field satisfies the real mean-zero elliptic problem on all mixed-norm states. -/
theorem spinEllipticField_spec {v : Fn D} (hD : D ≤ 3) (hv : VeeAssumption v)
    {ρ ρ' ρ'' : ℝ → Fn D} {T c : ℝ} (d : SpinFieldData ρ ρ' ρ'' T c)
    (x : (Fin N → σ) → Wf N D) (hx : ∀ ξ, MemH12 (x ξ)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    let V := spinEllipticField v (ρ t) (ρ'' t) x
    IsReal V ∧ IsSpinVPsi v (ρ t) (ρ'' t) x V := by
  classical
  obtain ⟨V,hr,hV,-⟩ := spinVPsi_existsUnique hD hv d.time_pos d.lower_pos d.trajectory
    d.real d.positive d.mass x hx ht
  have h : ∃ V, IsReal V ∧ IsSpinVPsi v (ρ t) (ρ'' t) x V := ⟨V,hr,hV⟩
  simpa only [spinEllipticField,dif_pos h] using h.choose_spec

/-- Embed every cutoff orbital in the ambient coefficient space. -/
noncomputable def spinCutoffExt (S : Finset (Fin N → Mom D))
    (x : SpinCutoffSpace (Fin N → σ) S) (ξ : Fin N → σ) := nxExt S (x ξ)

/-- The true nonlinear potential of the cutoff spinor with the time argument clamped. -/
noncomputable def spinCutoffField (v : Fn D) (ρ ρ' ρ'' : ℝ → Fn D) (T : ℝ)
    (S : Finset (Fin N → Mom D)) (t : ℝ) (x : SpinCutoffSpace (Fin N → σ) S) : Fn D :=
  spinEllipticField v (ρ (nxClamp T t)) (ρ'' (nxClamp T t)) (spinCutoffExt S x) -
    (∑ ξ, divCurrent (spinCutoffExt S x ξ)) - ρ' (nxClamp T t)

/-- The common field is real H² at every finite spin state. -/
theorem spinCutoffField_mem_real {v : Fn D} (hD : D ≤ 3) (hv : VeeAssumption v)
    {ρ ρ' ρ'' : ℝ → Fn D} {T c : ℝ} (d : SpinFieldData ρ ρ' ρ'' T c)
    (S : Finset (Fin N → Mom D)) (t : ℝ) (x : SpinCutoffSpace (Fin N → σ) S) :
    MemHs 2 (spinCutoffField v ρ ρ' ρ'' T S t x) ∧ IsReal (spinCutoffField v ρ ρ' ρ'' T S t x) := by
  classical
  have ht := nx_clamp_mem d.time_pos.le t
  obtain ⟨hr,hV⟩ := spinEllipticField_spec hD hv d (spinCutoffExt S x) (fun ξ => (nx_supp_ext (x ξ)).memH12) ht
  have hJ : MemHs 2 (∑ ξ, divCurrent (spinCutoffExt S x ξ)) := by
    apply Finset.sum_induction _ _ (fun a b ha hb => ha.add hb) (by simp [MemHs])
    exact fun ξ _ => nx_divCurrent_memHs (nx_supp_ext (x ξ)) 2
  have hj : IsReal (∑ ξ, divCurrent (spinCutoffExt S x ξ)) := by
    intro m
    simp only [Finset.sum_apply,map_sum,isReal_divCurrent _ m]
  exact ⟨(hV.1.sub hJ).sub (d.trajectory.2.2.1.1 _ ht),
    (hr.sub hj).sub ((d.trajectory.isReal_deriv d.time_pos d.real _ ht).1)⟩

/-- Clamp a data trajectory continuously while keeping the quantum state fixed. -/
theorem spinCutoffField_time {v : Fn D} (hD : D ≤ 3) (hv : VeeAssumption v)
    {ρ ρ' ρ'' : ℝ → Fn D} {T c : ℝ} (d : SpinFieldData ρ ρ' ρ'' T c)
    (S : Finset (Fin N → Mom D)) (x : SpinCutoffSpace (Fin N → σ) S) (u : ℝ) :
    Tendsto (fun t => normL2Sq (spinCutoffField v ρ ρ' ρ'' T S t x - spinCutoffField v ρ ρ' ρ'' T S u x))
      (𝓝 u) (𝓝 0) := by
  let X := spinCutoffExt S x
  let V t := spinEllipticField v (ρ t) (ρ'' t) X
  have hs t (ht : t ∈ Icc 0 T) := spinEllipticField_spec hD hv d X (fun ξ => (nx_supp_ext (x ξ)).memH12) ht
  have hc : ContHs 2 V T := spin_field_continuous hD hv d.lower_pos d.trajectory d.positive
    ⟨d.time_pos, le_rfl⟩ (fun _ => X) (fun ξ => ⟨fun _ _ => (nx_supp_ext (x ξ)).memH12,
      fun _ _ => by simpa [normH12Sq] using (tendsto_const_nhds (x := (0 : ℝ)))⟩) (fun t ht => (hs t ht).2)
  have hc' := d.trajectory.2.2.1
  have ht := nx_clamp_mem d.time_pos.le
  have htu : Tendsto (nxClamp T) (𝓝 u) (𝓝[Icc 0 T] (nxClamp T u)) :=
    tendsto_nhdsWithin_iff.2 ⟨(nx_continuous_clamp T).tendsto u,Eventually.of_forall ht⟩
  have hlim := (((hc.2 _ (ht u)).comp htu).const_mul 2).add (((hc'.2 _ (ht u)).comp htu).const_mul 2)
  refine squeeze_zero (fun _ => nx_normL2Sq_nonneg _) (fun t => ?_) (by simpa using hlim)
  have hm := (hc.1 _ (ht t)).sub (hc.1 _ (ht u))
  have hm' := (hc'.1 _ (ht t)).sub (hc'.1 _ (ht u))
  have he : spinCutoffField v ρ ρ' ρ'' T S t x - spinCutoffField v ρ ρ' ρ'' T S u x =
      (V (nxClamp T t) - V (nxClamp T u)) - (ρ' (nxClamp T t) - ρ' (nxClamp T u)) := by
    dsimp [spinCutoffField,V,X]; abel
  rw [he]
  exact (nx_normL2Sq_sub_le2 hm.memL2 hm'.memL2).trans
    (add_le_add (by gcongr; exact nx_normL2Sq_le_H2 hm) (by gcongr; exact nx_normL2Sq_le_H2 hm'))

end DFT.Continuum.Torus.TimeDependent.Density
