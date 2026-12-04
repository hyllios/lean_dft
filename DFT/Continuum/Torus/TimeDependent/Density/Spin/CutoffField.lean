/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Spin.Potential
import DFT.Continuum.Torus.TimeDependent.Density.Literal.RealExponents

/-!
# Fixed-time bounds for the spin-summed field on bounded sets

## Main results

* `spin_cutoff_field_bounds` bounds the elliptic component and the total
  current uniformly on an H¹₂ ball of finite spinors.
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Complex Set

variable {N D : ℕ} [NeZero N] {σ : Type*} [Fintype σ]

private theorem sum_bound {ι : Type*} [Fintype ι] {B : ℝ} (hB : 0 ≤ B) :
    ∃ C ≥ 0, ∀ f : ι → Fn D, (∀ i, MemL2 (f i) ∧ normL2Sq (f i) ≤ B) →
      MemL2 (∑ i, f i) ∧ normL2Sq (∑ i, f i) ≤ C := by
  classical
  suffices ∀ s : Finset ι, ∃ C ≥ (0 : ℝ), ∀ f : ι → Fn D,
    (∀ i, MemL2 (f i) ∧ normL2Sq (f i) ≤ B) →
    MemL2 (∑ i ∈ s, f i) ∧ normL2Sq (∑ i ∈ s, f i) ≤ C from this _
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨0,le_rfl, fun f _ => by simp [MemL2,normL2Sq]⟩
  | insert i s hi ih =>
    obtain ⟨C,hC,h⟩ := ih
    refine ⟨2*(B+C), by positivity, fun f hf => ?_⟩
    rw [Finset.sum_insert hi]
    have h' := h f hf
    exact ⟨paper_aux_memL2_add (hf i).1 h'.1, (paper_aux_normL2Sq_add_le (hf i).1 h'.1).trans
      (by linarith [(hf i).2,h'.2])⟩

/-- Uniform control before dissipation, with no bound on the H² norm of the
current divergence. The last bound uses its L² norm only. -/
theorem spin_cutoff_field_bounds (hD : D ≤ 3) {v : Fn D} (hv : VeeAssumption v)
    {ρ ρ' ρ'' : ℝ → Fn D} {T c B : ℝ} (hc : 0 < c) (hd : InD ρ ρ' ρ'' T)
    (hp : ∀ t ∈ Icc 0 T, ∀ z, c ≤ (pointValue (ρ t) z).re) (_hB : 0 ≤ B) :
    ∃ C ≥ (0 : ℝ), ∀ t ∈ Icc 0 T, ∀ (x : (Fin N → σ) → Wf N D) V,
      (∀ i, MemH12 (x i) ∧ normH12Sq (x i) ≤ B) → IsSpinVPsi v (ρ t) (ρ'' t) x V →
      let j := ∑ i, divCurrent (x i)
      normHsSq 2 (V - ρ' t) ≤ C ∧ normL2Sq (V - ρ' t - j) ≤ C := by
  classical
  obtain ⟨Q,hQ,hq⟩ := nx_qPsi_bound (N := N) hD hv
  obtain ⟨J,hJ,hj⟩ := du_divCurrent_bound (N := N) hD
  obtain ⟨A,hA,ha⟩ := sum_bound (D := D) (ι := Fin N → σ) (mul_nonneg hQ (sq_nonneg B))
  obtain ⟨B',hB',hb⟩ := sum_bound (D := D) (ι := Fin N → σ) (mul_nonneg hJ (sq_nonneg B))
  obtain ⟨R,hr⟩ := paper_aux_uniform_l1 hD hd
  obtain ⟨K,hK,hk⟩ := kAct_H2_estimate (D := D) hc R
  obtain ⟨M₀,hm₀⟩ := hd.1.bdd
  obtain ⟨M₁,hm₁⟩ := hd.2.2.1.bdd
  obtain ⟨M₂,hm₂⟩ := hd.2.2.2.2.bdd
  let L := 3*K*(A+|M₀|+|M₂|)
  let C := 2*(L+|M₁|) + 3*(L+|M₁|+B')
  refine ⟨C,by dsimp only [C,L]; positivity, ?_⟩
  intro t ht x V hx hV
  have hsq i := pow_le_pow_left₀ (normH12Sq_nonneg' (hx i).1) (hx i).2 2
  have hQf := ha (fun i => qPsi v (x i)) (fun i => ⟨(hq _ (hx i).1).1,
    (hq _ (hx i).1).2.trans (mul_le_mul_of_nonneg_left (hsq i) hQ)⟩)
  have hJf := hb (fun i => divCurrent (x i)) (fun i => ⟨(hj _ (hx i).1).1.memL2,
    (nx_normL2Sq_le_H1 (hj _ (hx i).1).1).trans ((hj _ (hx i).1).2.trans
      (mul_le_mul_of_nonneg_left (hsq i) hJ))⟩)
  have h4 := vc_bilap_bound (hm₀ t ht).1
  have hsum := nx_normL2Sq_three hQf.1 (hm₂ t ht).1.memL2 h4.1
  have hkv := hk _ (hr t ht).1 (hr t ht).2 (hp t ht) V hV.1 hV.2.1
  have hcomp : normL2Sq (kAct (ρ t) V) ≤ normL2Sq (spinSummedQ v x - ρ'' t - bilap (ρ t)) := by
    apply hkv.1.tsum_le_tsum _ hsum.1
    intro m
    have hval : kAct (ρ t) V m = (spinSummedQ v x m - ρ'' t m - bilap (ρ t) m)/2 := by
      linear_combination (hV.2.2 m)/2
    rw [hval, norm_div]; simp only [Pi.sub_apply, norm_ofNat]
    change (‖spinSummedQ v x m - ρ'' t m - bilap (ρ t) m‖ / 2)^2 ≤
      ‖spinSummedQ v x m - ρ'' t m - bilap (ρ t) m‖^2
    nlinarith [sq_nonneg ‖spinSummedQ v x m - ρ'' t m - bilap (ρ t) m‖]
  have hr2 := (du_tsum_sq_le_normHsSq (hm₂ t ht).1).trans (hm₂ t ht).2
  change normL2Sq (ρ'' t) ≤ M₂ at hr2
  have hb0 := h4.2.trans (hm₀ t ht).2
  have hf : normHsSq 2 V ≤ L := by
    refine hkv.2.trans ((mul_le_mul_of_nonneg_left (hcomp.trans hsum.2) hK).trans ?_)
    dsimp only [L]
    rw [mul_assoc, mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 3)
    apply mul_le_mul_of_nonneg_left _ hK
    nlinarith [hQf.2, hr2.trans (le_abs_self M₂), hb0.trans (le_abs_self M₀)]
  have hsub := du_normHsSq_sub_le hV.1 (hm₁ t ht).1
  have hL := (nx_normL2Sq_three hV.1.memL2 (hm₁ t ht).1.memL2 hJf.1).2
  have hV0 := (nx_normL2Sq_le_H2 hV.1).trans hf
  have hr0 := (nx_normL2Sq_le_H2 (hm₁ t ht).1).trans ((hm₁ t ht).2.trans (le_abs_self M₁))
  have hL0 : 0 ≤ L := by dsimp only [L]; positivity
  dsimp only [C]
  constructor <;> linarith [hJf.2,(hm₁ t ht).2.trans (le_abs_self M₁),abs_nonneg M₁]

end DFT.Continuum.Torus.TimeDependent.Density
