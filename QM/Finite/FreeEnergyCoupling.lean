/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.Finite.MatsubaraCoupling

/-!
# Perturbation coefficients of the finite Gibbs free energy

## Main results

* `freeEnergy_coupling_derivatives` differentiates the real logarithm of the partition
  trace twice in the interaction strength.
* `tendsto_freeEnergy_atTop` gives the zero-temperature limit of the constant coefficient.
-/

namespace QM.Finite

open Matrix Filter Topology
open scoped Matrix.Norms.L2Operator

variable {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]

/-- At fixed temperature the quadratic coefficient is the connected ordered insertion. -/
theorem freeEnergy_coupling_derivatives {H V : Matrix d d ℂ} (hH : H.IsHermitian)
    (hV : V.IsHermitian) (β : ℝ) :
    let G := fun g : ℝ => freeEnergy (H + (g : ℂ) • V) β
    let Z := partitionFn H β
    let I := fun j => (trace (matsubaraInsertion H V j β)).re
    deriv G 0 = β⁻¹ * I 1 / Z ∧
      deriv (deriv G) 0 / 2 = -β⁻¹ * (I 2 / Z - (I 1 / Z)^2 / 2) := by
  intro G Z I
  let P := fun g : ℝ => partitionFn (H + (g : ℂ) • V) β
  obtain ⟨hp, hpp⟩ := partitionFn_coupling_derivatives hH hV β
  have hp0 : P 0 = Z := by simp [P, Z]
  have hz : Z ≠ 0 := (partitionFn_pos hH β).ne'
  have hd (g : ℝ) : DifferentiableAt ℝ P g := by
    have hg := hH.add (hV.smul (by simp [IsSelfAdjoint]) : ((g : ℂ) • V).IsHermitian)
    have hshift := (partitionFn_coupling_derivatives hg hV β).1
    rw [← sub_self g] at hshift
    have h := hshift.comp (h := fun x : ℝ => x - g) g ((hasDerivAt_id g).sub_const g)
    apply h.differentiableAt.congr_of_eventuallyEq
    filter_upwards with x
    simp [P, add_assoc, ← add_smul]
  have hdG (g : ℝ) : deriv G g = -β⁻¹ * (deriv P g / P g) := by
    have hn : P g ≠ 0 := (partitionFn_pos (hH.add (hV.smul (by simp [IsSelfAdjoint]))) β).ne'
    exact (((hd g).hasDerivAt.log hn).const_mul _).deriv
  have hdP : deriv P 0 = -I 1 := hp.deriv
  constructor
  · rw [hdG, hdP, hp0]; ring
  · rw [show deriv G = _ from funext hdG]
    change HasDerivAt P (-I 1) 0 at hp
    change HasDerivAt (deriv P) (I 2 + I 2) 0 at hpp
    have h := ((hpp.fun_div hp (hp0 ▸ hz)).const_mul (-β⁻¹)).deriv
    change deriv (fun g => -β⁻¹ * (deriv P g / P g)) 0 / 2 = _
    rw [h]
    change -β⁻¹ * (((I 2 + I 2) * P 0 - deriv P 0 * -I 1) / P 0 ^ 2) / 2 = _
    rw [hdP, hp0]
    field_simp
    ring

/-- The free energy converges to the ground energy, including for a degenerate minimum. -/
theorem tendsto_freeEnergy_atTop {H : Matrix d d ℂ} (hH : H.IsHermitian) :
    Tendsto (freeEnergy H) atTop (𝓝 (groundEnergy H)) := by
  classical
  let E := hH.eigenvalues
  let m := groundEnergy H
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty E
  have hm : E i = m := hi.symm.trans (groundEnergy_eq hH).symm
  have hlim := Real.tendsto_exp_div_sum_exp_atTop E i
  rw [← groundEnergy_eq hH, ite_eq_left hm] at hlim
  have hc : 0 < (Finset.univ.filter fun k => E k = m).card :=
    Finset.card_pos.mpr ⟨i, by simp [hm]⟩
  have hlog := hlim.log (inv_ne_zero (by exact_mod_cast hc.ne'))
  have hzero := tendsto_inv_atTop_zero.mul hlog
  have ht := (tendsto_const_nhds (x := m)).add hzero
  simp only [zero_mul, add_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
  change m + β⁻¹ * Real.log (Real.exp (-β * E i) / ∑ k, Real.exp (-β * E k)) = _
  rw [← partitionFn_eq_sum_eigenvalues hH, Real.log_div (Real.exp_pos _).ne'
    (partitionFn_pos hH β).ne', Real.log_exp, hm, freeEnergy]
  field_simp
  ring

/-- The linear perturbation coefficient is the Gibbs expectation of the perturbation. -/
theorem freeEnergy_coupling_one {H V : Matrix d d ℂ} (hH : H.IsHermitian)
    (hV : V.IsHermitian) {β : ℝ} (hβ : 0 < β) :
    deriv (fun g : ℝ => freeEnergy (H + (g : ℂ) • V) β) 0 = (trace (gibbs H β * V)).re := by
  rw [(freeEnergy_coupling_derivatives hH hV β).1]
  dsimp only
  rw [trace_matsubaraInsertion_one]
  rw [gibbs, Matrix.smul_mul, trace_smul, smul_eq_mul, boltzmann_eq_exp hH]
  simp [matsubaraInsertion, ← Complex.ofReal_inv, Complex.mul_re, div_eq_mul_inv, hβ.ne', mul_comm]

/-- At zero temperature the linear coefficient is the ground-space average of the perturbation.
For a one-dimensional ground space this is its ground-state diagonal matrix element. -/
theorem tendsto_freeEnergy_coupling_one {H V : Matrix d d ℂ} (hH : H.IsHermitian)
    (hV : V.IsHermitian) :
    Tendsto (fun β => deriv (fun g : ℝ => freeEnergy (H + (g : ℂ) • V) β) 0) atTop
      (𝓝 (trace (((trace (groundProj H))⁻¹ • groundProj H) * V)).re) := by
  have hc : Continuous (fun X : Matrix d d ℂ => (trace (X * V)).re) := by
    exact Complex.continuous_re.comp
      ((Matrix.traceLinearMap d ℂ ℂ).toContinuousLinearMap.continuous.comp
        (continuous_id.mul continuous_const))
  exact ((hc.tendsto _).comp (tendsto_gibbs_atTop hH)).congr'
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ hβ => (freeEnergy_coupling_one hH hV hβ).symm)

/-- Differentiating the thermal expectation along the same coupling expresses the
curvature using a single imaginary-time integral. -/
theorem freeEnergy_coupling_two {H V : Matrix d d ℂ} (hH : H.IsHermitian) (hV : V.IsHermitian)
    {β : ℝ} (hβ : 0 < β) :
    let G := fun t : ℝ => freeEnergy (H + (t : ℂ) • V) β
    let Z := partitionFn H β
    let B := (trace (boltzmann H β * V)).re
    deriv (deriv G) 0 =
      -(trace (matsubaraInsertion H V 1 β * V)).re / Z + β * (B / Z)^2 := by
  intro G Z B
  let P := fun t : ℝ => partitionFn (H + (t : ℂ) • V) β
  let N := fun t : ℝ => (trace (boltzmann (H + (t : ℂ) • V) β * V)).re
  have eqd (t : ℝ) : deriv G t = N t / P t := by
    have hh := hH.add (hV.smul (by simp [IsSelfAdjoint]) : ((t : ℂ) • V).IsHermitian)
    let g := fun s : ℝ => freeEnergy (H + (t : ℂ) • V + (s : ℂ) • V) β
    have hg : DifferentiableAt ℝ g 0 := by
      exact (((partitionFn_coupling_derivatives hh hV β).1.log
        (by simpa using (partitionFn_pos hh β).ne')).const_mul (-β⁻¹)).differentiableAt
    have h := hg.hasDerivAt
    rw [← sub_self t] at h
    have dh := h.comp (h := fun s : ℝ => s-t) t ((hasDerivAt_id t).sub_const t)
    have hfun : G = g ∘ (fun s : ℝ => s-t) := by
      funext s; simp [G, g, Function.comp_def, add_assoc, ← add_smul]
    rw [hfun, dh.deriv, mul_one, sub_self]
    change deriv (fun s : ℝ => freeEnergy (H + (t : ℂ) • V + (s : ℂ) • V) β) 0 = _
    rw [freeEnergy_coupling_one hh hV hβ]
    simp [N, P, gibbs, Matrix.smul_mul, trace_smul, ← Complex.ofReal_inv, div_eq_mul_inv,
      Complex.mul_re, mul_comm]
  have dp : HasDerivAt P (- (β * B)) 0 := by
    have h := (partitionFn_coupling_derivatives hH hV β).1
    dsimp only at h
    rw [trace_matsubaraInsertion_one] at h
    simpa [P, B, boltzmann_eq_exp hH, matsubaraInsertion, Complex.mul_re] using h
  have dn := boltzmann_trace_deriv hH hV β
  have p0 : P 0 = Z := by simp [P,Z]
  have n0 : N 0 = B := by simp [N,B]
  change HasDerivAt N _ 0 at dn
  rw [funext eqd, (dn.fun_div dp (p0 ▸ (partitionFn_pos hH β).ne')).deriv, p0, n0]
  have hz : Z ≠ 0 := (partitionFn_pos hH β).ne'
  field_simp
  ring

end QM.Finite
