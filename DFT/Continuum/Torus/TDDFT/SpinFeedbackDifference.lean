/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TDDFT.SpinGalerkinField

/-!
# Mixed-norm stability of the spin-summed nonlinear feedback

One constant works on a bounded mixed Sobolev ball for every time in the
data interval. The same current and elliptic fields enter the cutoff and
the limiting orbital equations.
-/

namespace DFT.Continuum.Torus.TDDFT

open Set Filter Topology
variable {N D : ℕ} [NeZero N] {σ : Type*} [Fintype σ]

omit [NeZero N] in
private theorem normH12_add_le {a b : Wf N D} (ha : MemH12 a) (hb : MemH12 b) :
    normH12Sq (a + b) ≤ 2 * normH12Sq a + 2 * normH12Sq b := by
  have he : a + b - a = b := by abel
  simpa only [he, normH12Sq] using
    (tsum_weighted_le (a := a+b) (b := a) (fun p => by positivity [kSqN_nonneg p])
      (paper_aux_memH12_add ha hb) ha ((paper_aux_memH12_add ha hb).sub ha))

/-- The squared L² difference of the feedback is controlled by the spatial
mixed H¹₁ distance on bounded H¹₂ sets, uniformly in the time variable. -/
theorem spin_feedback_difference {v : Fn D} (hD : D ≤ 3) (hv : VeeAssumption v)
    {ρ ρ' ρ'' : ℝ → Fn D} {T c B : ℝ} (d : SpinFieldData ρ ρ' ρ'' T c) (hB : 0 ≤ B) :
    ∃ K ≥ (0 : ℝ), ∀ t ∈ Icc 0 T, ∀ (x y : (Fin N → σ) → Wf N D) (V Z : Fn D),
      (∀ i, MemH12 (x i) ∧ normH12Sq (x i) ≤ B ∧ MemHsN 2 (x i)) →
      (∀ i, MemH12 (y i) ∧ normH12Sq (y i) ≤ B ∧ MemHsN 2 (y i)) →
      IsSpinVPsi v (ρ t) (ρ'' t) x V → IsSpinVPsi v (ρ t) (ρ'' t) y Z →
      let A := V - ∑ i, divCurrent (x i) - ρ' t
      let W := Z - ∑ i, divCurrent (y i) - ρ' t
      MemL2 (A - W) ∧ normL2Sq (A - W) ≤ K * ∑ i, normH11Sq (x i - y i) := by
  classical
  obtain ⟨C,hC,hv'⟩ := spinVPsi_difference (N := N) hD hv d.lower_pos d.trajectory d.real d.positive
  obtain ⟨J,hJ,hj⟩ := spin_current_difference (N := N) hD
  let m : ℝ := Fintype.card (Fin N → σ)
  let M := m*(4*B)
  have hM : 0 ≤ M := by dsimp [m,M]; positivity
  refine ⟨2*C*M+2*J*M, by positivity, fun t ht x y V Z hx hy hV hZ => ?_⟩
  let S := ∑ i, normH11Sq (x i-y i)
  have hs : 0 ≤ S := Finset.sum_nonneg fun _ _ => normH11Sq_nonneg' _
  have hx' i := nx_H11_le_H12 (hx i).1
  have hy' i := nx_H11_le_H12 (hy i).1
  have hdiff : ∑ i, normHsSqN 1 (x i-y i) ≤ S :=
    Finset.sum_le_sum fun i _ => nx_H1_le_H11 ((hx' i).1.sub (hy' i).1)
  have hmix : ∑ i, normH12Sq (x i+y i) ≤ M := by
    have hh i := normH12_add_le (hx i).1 (hy i).1
    simpa [M,m] using Finset.sum_le_sum (s := Finset.univ) (f := fun i => normH12Sq (x i+y i))
      (g := fun _ => 4*B) (fun i _ => by linarith [hh i,(hx i).2.1,(hy i).2.1])
  have hcur : ∑ i, (normH11Sq (x i)+normH11Sq (y i)) ≤ M := by
    simpa [M,m] using Finset.sum_le_sum (s := Finset.univ)
      (f := fun i => normH11Sq (x i)+normH11Sq (y i)) (g := fun _ => 4*B)
      (fun i _ => by linarith [(hx' i).2,(hy' i).2,(hx i).2.1,(hy i).2.1])
  have hh := (hv' t ht σ x y (fun i => (hx i).1) (fun i => (hy i).1) V Z hV hZ).1
  have hh' := hh.trans (mul_le_mul (mul_le_mul_of_nonneg_left hdiff hC) hmix
    (Finset.sum_nonneg fun _ _ => du_normH12Sq_nonneg _) (mul_nonneg hC hs))
  obtain ⟨hjm,hjb⟩ := hj (Fin N → σ) x y (fun i => (hx i).2.2) (fun i => (hy i).2.2)
    (fun i => (hx' i).1) (fun i => (hy' i).1)
  have hj' := hjb.trans (mul_le_mul_of_nonneg_left hcur (mul_nonneg hJ hs))
  have he : V - ∑ i, divCurrent (x i) - ρ' t - (Z - ∑ i, divCurrent (y i) - ρ' t) =
      (V-Z) - ((∑ i, divCurrent (x i)) - ∑ i, divCurrent (y i)) := by abel
  dsimp only
  rw [he]
  have hm := (hV.1.sub hZ.1).memL2
  exact ⟨qb_memL2_sub hm hjm,(nx_normL2Sq_sub_le2 hm hjm).trans (by
    change _ ≤ _ * S
    linarith only [hh',hj'])⟩

end DFT.Continuum.Torus.TDDFT
