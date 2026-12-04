/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Spin.GalerkinField

/-!
# Local Lipschitz continuity for the common spin potential

## Main results

* `spinCutoffField_lipschitz` gives the
  finite-dimensional difference estimate used by Picard iteration. Statements pending approval.
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Set Filter Topology

variable {N D : ℕ} [NeZero N] {σ : Type*} [Fintype σ] {S : Finset (Fin N → Mom D)}

private theorem cutoff_weight_control (S : Finset (Fin N → Mom D)) :
    ∃ A ≥ 0, ∀ {ι : Type*} [Fintype ι] (x : SpinCutoffSpace ι S),
      (∑ i, normHsSqN 1 (nxExt S (x i))) ≤ A*‖x‖^2 ∧
      (∑ i, normH12Sq (nxExt S (x i))) ≤ A*‖x‖^2 ∧
      (∑ i, normH11Sq (nxExt S (x i))) ≤ A*‖x‖^2 := by
  classical
  let a := ∑ p ∈ S, (1 + kSqN p ^ 1)
  let b := ∑ p ∈ S, (1 + kSq (totalMom p) ^ 2) * (1 + kSqN p)
  let c := ∑ p ∈ S, (1 + kSq (totalMom p)) * (1 + kSqN p)
  let A := max (max a b) (max c 0)
  have hA : 0 ≤ A := (le_max_right c 0).trans (le_max_right _ _)
  refine ⟨A,hA,fun {ι} _ x => ?_⟩
  rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  have ha : a ≤ A := (le_max_left _ _).trans (le_max_left _ _)
  have hb : b ≤ A := (le_max_right _ _).trans (le_max_left _ _)
  have hc : c ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  refine ⟨Finset.sum_le_sum fun i _ => ?_,Finset.sum_le_sum fun i _ => ?_,
    Finset.sum_le_sum fun i _ => ?_⟩
  · rw [nx_norm_sq]
    exact (nx_normHsSqN_le_L2 (nx_supp_ext (x i)) 1).trans (mul_le_mul_of_nonneg_right ha (ne_normL2SqN_nonneg _))
  · rw [nx_norm_sq]
    exact (nx_normH12Sq_le_L2 (nx_supp_ext (x i))).trans (mul_le_mul_of_nonneg_right hb (ne_normL2SqN_nonneg _))
  · rw [nx_norm_sq]
    exact (nx_normH11Sq_le_L2 (nx_supp_ext (x i))).trans (mul_le_mul_of_nonneg_right hc (ne_normL2SqN_nonneg _))

/-- Local Lipschitz bound uniform in the clamped time for the genuine common field. -/
theorem spinCutoffField_lipschitz {v : Fn D} (hD : D ≤ 3) (hv : VeeAssumption v)
    {ρ ρ' ρ'' : ℝ → Fn D} {T c : ℝ} (d : SpinFieldData ρ ρ' ρ'' T c) (R : ℝ) :
    ∃ C ≥ 0, ∀ t (x y : SpinCutoffSpace (Fin N → σ) S), ‖x‖ ≤ R → ‖y‖ ≤ R →
      normL2Sq (spinCutoffField v ρ ρ' ρ'' T S t x - spinCutoffField v ρ ρ' ρ'' T S t y) ≤ C * ‖x-y‖^2 := by
  classical
  obtain ⟨A,hA,H⟩ := cutoff_weight_control S
  obtain ⟨C,hC,hV⟩ := spinVPsi_difference (N := N) hD hv d.lower_pos d.trajectory d.real d.positive
  obtain ⟨J,hJ,hj⟩ := spin_current_difference (N := N) hD
  let r := max R 0
  refine ⟨2*C*A*(A*(2*r)^2) + 2*J*A*(2*A*r^2), by positivity, fun t x y hx hy => ?_⟩
  let X := spinCutoffExt S x
  let Y := spinCutoffExt S y
  let u := nxClamp T t
  let E := fun (z : SpinCutoffSpace (Fin N → σ) S) => spinEllipticField v (ρ u) (ρ'' u) (spinCutoffExt S z)
  have hu : u ∈ Icc 0 T := nx_clamp_mem d.time_pos.le t
  have hs (z : SpinCutoffSpace (Fin N → σ) S) := (spinEllipticField_spec hD hv d (spinCutoffExt S z)
    (fun ξ => (nx_supp_ext (z ξ)).memH12) hu).2
  have he := (hV u hu σ X Y (fun i => (nx_supp_ext (x i)).memH12) (fun i => (nx_supp_ext (y i)).memH12)
    (E x) (E y) (hs x) (hs y)).1
  have hd := hj (Fin N → σ) X Y (fun i => (nx_supp_ext (x i)).memHsN 2)
    (fun i => (nx_supp_ext (y i)).memHsN 2) (fun i => (nx_supp_ext (x i)).summable _)
    (fun i => (nx_supp_ext (y i)).summable _)
  have diff := H (x-y)
  have plus := (H (x+y)).2.1
  simp only [PiLp.sub_apply,nxExt_sub] at diff
  simp only [PiLp.add_apply,nxExt_add] at plus
  have hX : ‖x‖ ≤ r := hx.trans (le_max_left _ _)
  have hY : ‖y‖ ≤ r := hy.trans (le_max_left _ _)
  have hp : ‖x+y‖ ≤ 2*r := (norm_add_le _ _).trans (by linarith)
  have hplus := plus.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hp 2) hA)
  have hsum : (∑ i, (normH11Sq (X i) + normH11Sq (Y i))) ≤ 2*A*r^2 := by
    rw [Finset.sum_add_distrib]
    have a := (H x).2.2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hX 2) hA)
    have b := (H y).2.2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hY 2) hA)
    dsimp [X,Y,spinCutoffExt]; linarith
  have hvb : normL2Sq (E x-E y) ≤ C * (A * ‖x-y‖^2) * (A*(2*r)^2) := he.trans (by
    gcongr; exacts [Finset.sum_nonneg fun i _ => normH12Sq_nonneg' (paper_aux_memH12_add
      (nx_supp_ext (x i)).memH12 (nx_supp_ext (y i)).memH12), diff.1,hplus])
  let j (z : SpinCutoffSpace (Fin N → σ) S) := ∑ i, divCurrent (spinCutoffExt S z i)
  have hjb : normL2Sq (j x-j y) ≤ J * (A * ‖x-y‖^2) * (2*A*r^2) := hd.2.trans (by
    gcongr
    · exact Finset.sum_nonneg fun i _ => add_nonneg (normH11Sq_nonneg' _) (normH11Sq_nonneg' _)
    · exact diff.2.2)
  have eqn : spinCutoffField v ρ ρ' ρ'' T S t x - spinCutoffField v ρ ρ' ρ'' T S t y = (E x-E y) - (j x-j y) := by
    dsimp [spinCutoffField,E,j,u]; abel
  rw [eqn]
  exact (nx_normL2Sq_sub_le2 ((hs x).1.sub (hs y).1).memL2 hd.1).trans (by linarith [hvb,hjb])

end DFT.Continuum.Torus.TimeDependent.Density
