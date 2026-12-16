/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Staggered.Four
import DFT.Lattice.Bridge.Staggered.Tilt

/-!
# Selection by cooling at fixed onsite density

The odds of the soft modes remain finite. Cooling gives two
independent Bernoulli factors in the four-dimensional ground space.

## Main results

* `selection` proves convergence of the density matrix.
* `uniform` identifies the equal-weight exception.
-/

namespace DFT.Lattice.Bridge.Staggered

noncomputable section
open Matrix QM.ManyBody PairedSites Onsite
open scoped ComplexOrder
open QM.Finite Real Filter Topology
open scoped Matrix.Norms.L2Operator

def selected (p : ℝ) : Op :=
  (p^2 : ℝ) • fockDensity (state 1) + ((1-p)^2 : ℝ) • fockDensity bond +
    (p*(1-p)) • (fockDensity oddVector + fockDensity otherOdd)

lemma selected_trace (p : ℝ) : (selected p).trace = 1 := by
  simp only [selected,trace_add,trace_smul,trace_fockDensity (unit _),trace_fockDensity bond_unit,
    trace_fockDensity odd_unit,trace_fockDensity other_unit,Complex.real_smul]
  push_cast
  ring

private lemma mode_weight {Ψ : Fock 4} {e : ℝ} (he : drive *ᵥ Ψ.ofLp = (e : ℂ) • Ψ.ofLp)
    (c : ℝ) : boltzmann drive (-c) * fockDensity Ψ =
      (exp (c*e) : ℂ) • fockDensity Ψ := by
  rw [boltzmann,fockDensity,mul_vecMulVec,drive_herm.cfc_mulVec_of_mulVec_eq he,
    neg_neg,smul_vecMulVec]
  rfl

variable {r : ℝ} (hr : 0 < r) (hs : r < 1 / 2)

include hr hs in
lemma weighted_four :
    boltzmann drive (-bias r) * four =
      (((1-2*r : ℝ)^2 : ℂ))⁻¹ • selected (2*r) := by
  obtain ⟨ha,hb,hc,hd⟩ := drive_modes
  have ht : 0 < 1-2*r := by linarith
  have he : exp (bias r) = 2*r/(1-2*r) := exp_log (by positivity)
  rw [four,Matrix.mul_add,Matrix.mul_add,Matrix.mul_add,
    mode_weight (Ψ := state 1) (e := 2) (by simpa using ha),
    mode_weight (Ψ := bond) (e := 0) (by simpa using hb),
    mode_weight (Ψ := oddVector) (e := 1) (by simpa using hc),
    mode_weight (Ψ := otherOdd) (e := 1) (by simpa using hd),
    mul_zero,exp_zero,mul_one,mul_two,exp_add,he]
  simp only [selected,← Complex.coe_smul,Complex.ofReal_pow,Complex.ofReal_mul,
    Complex.ofReal_div,Complex.ofReal_one,smul_add,smul_smul]
  have hn : ((1-2*r : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  rw [← add_assoc]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_
  all_goals
    congr 1
    field_simp

include hr hs in
theorem selection :
    Tendsto (fun β => gibbs (line (strength r β)) β) atTop (𝓝 (selected (2*r))) := by
  have ht : 0 < 1-2*r := by linarith
  let c : ℂ := (((1-2*r : ℝ)^2 : ℂ))⁻¹
  have hc : c ≠ 0 := by
    unfold c
    exact inv_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr ht.ne'))
  have h : Tendsto (fun β => factor (strength r β) β) atTop (𝓝 (c • selected (2*r))) := by
    have hh := (source_factor hr hs).mul four_limit
    rw [weighted_four hr hs] at hh
    exact hh
  have hu : Continuous (fun X : Op => X.trace) := continuous_id.matrix_trace
  have hh : Tendsto (fun β => (factor (strength r β) β).trace) atTop (𝓝 c) := by
    simpa only [Function.comp_def,trace_smul,selected_trace,smul_eq_mul,mul_one] using
      (hu.tendsto _).comp h
  have hf := (hh.inv₀ hc).smul h
  rw [inv_smul_smul₀ hc] at hf
  apply hf.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hb
  exact (reweight _ hb).symm

theorem uniform : selected (2*(1/4)) = (1/4 : ℂ) • four := by
  simp only [selected, four,← Complex.coe_smul]
  push_cast
  module

include hr hs in
theorem different : selected (2*r) ≠ mix r := by
  intro he
  have ha := congrFun (congrFun he {0}) {0}
  have hh : 0 < 1-2*r := by linarith
  have hn : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hm : 1-2*(r : ℂ) ≠ 0 := by
    simpa using Complex.ofReal_ne_zero.mpr hh.ne'
  norm_num [selected,mix,fockDensity,vecMulVec_apply,state,bond,raw,oddVector,otherOdd,
    Pi.single_apply,
    Finset.ext_iff,Fin.forall_fin_succ,Complex.real_smul,map_ofNat,hn,hm] at ha

end

end DFT.Lattice.Bridge.Staggered
