/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.GroundState.EnergyForms

/-!
# Bounds for the nonnegative excess energy of ring fermions

## Main results

* `excess_nonneg` extends the variational lower bound to unnormalized states.
* `formSize_le_excess` and `excess_le_formSize` compare the shifted energy with H¹.
-/

noncomputable section

namespace DFT.Continuum.Torus.GroundState

variable {n spin : ℕ}

def spinMass (x : FormDomain n spin) := ∑ s, ‖x.val s‖ ^ 2

def formSize (x : FormDomain n spin) := spinMass x + spinorKinetic x.val x.prop.1

lemma spinMass_nonneg (x : FormDomain n spin) : 0 ≤ spinMass x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma spinMass_smul (c : ℝ) (x : FormDomain n spin) : spinMass (c • x) = c ^ 2 * spinMass x := by
  simp [spinMass, norm_smul, mul_pow, Finset.mul_sum]

lemma excess_nonneg (W : RingInteraction n spin) (v : RingDual) (x : FormDomain n spin) :
    0 ≤ excessForm W v x x := by
  rcases (spinMass_nonneg x).eq_or_lt with hz | hp
  · have hx : x = 0 := by
      apply Subtype.ext
      funext s
      have hh := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => sq_nonneg ‖x.val a‖)).mp hz.symm s
        (Finset.mem_univ _)
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg (x.val s)])
    simp [hx]
  let c := (Real.sqrt (spinMass x))⁻¹
  have hc : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr hp)
  have hn : spinMass (c • x) = 1 := by
    rw [spinMass_smul, inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']
  let u : UnitFermion n spin := ⟨c • x, hn⟩
  have hu := ringGroundEnergy_le W v u
  have h : 0 ≤ excessForm W v (c • x) (c • x) := by
    rw [excessForm_apply, show ∑ s, ‖(c • x).val s‖ ^ 2 = 1 from hn, mul_one]
    exact sub_nonneg.mpr hu
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h
  exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right h hc) hc

lemma excess_add_sub (W : RingInteraction n spin) (v : RingDual) (x y : FormDomain n spin) :
    excessForm W v (x + y) (x + y) + excessForm W v (x - y) (x - y) =
      2 * (excessForm W v x x + excessForm W v y y) := by
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
  ring

lemma formSize_le_excess (W : RingInteraction n spin) (v : RingDual) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : FormDomain n spin,
      formSize x ≤ 2 * excessForm W v x x + C * spinMass x := by
  obtain ⟨c, hc, hb⟩ := many_particle_form_bound v (ε := 1/2) (by norm_num)
  let N := ((n + 1 : ℕ) : ℝ)
  let E := ringGroundEnergy W v
  refine ⟨1 + 2 * (c * N + |E|), by dsimp [N]; positivity, fun x => ?_⟩
  have hh := (abs_le.mp (hb n _ x.val x.prop.1)).1
  change _ ≤ v (totalDensityRep x.val x.prop.1) at hh
  rw [excessForm_apply]
  change spinMass x + _ ≤ 2 * (_ + _ + _ - E * spinMass x) + _
  change -(1 / 2 * _ + c * (N * spinMass x)) ≤ _ at hh
  nlinarith [W.nonnegative x, mul_le_mul_of_nonneg_right (le_abs_self E) (spinMass_nonneg x)]

lemma excess_le_formSize (W : RingInteraction n spin) (v : RingDual) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : FormDomain n spin, excessForm W v x x ≤ C * formSize x := by
  obtain ⟨c, hc, hb⟩ := many_particle_form_bound v (ε := 1) one_pos
  obtain ⟨a, b, _, ha, hb₀, hW⟩ := W.bound
  let N := ((n + 1 : ℕ) : ℝ)
  let E := ringGroundEnergy W v
  have hN : 0 ≤ N := by dsimp [N]; positivity
  refine ⟨3 + (b + c * N + |E|), by positivity, fun x => ?_⟩
  let T := spinorKinetic x.val x.prop.1
  have hT : 0 ≤ T := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hm := spinMass_nonneg x
  have h := (abs_le.mp (hb n _ x.val x.prop.1)).2
  change _ ≤ 1 * T + c * (N * spinMass x) at h
  have hw : (W.form x x).re ≤ a * T + b * spinMass x := hW x
  rw [excessForm_apply]
  change T + _ + _ - E * spinMass x ≤ _ * (spinMass x + T)
  nlinarith [mul_le_mul_of_nonneg_right ha.le hT,
    mul_le_mul_of_nonneg_right (neg_le_abs E) hm,
    mul_nonneg (show 0 ≤ b + c * N + |E| by positivity) hT]

end DFT.Continuum.Torus.GroundState
