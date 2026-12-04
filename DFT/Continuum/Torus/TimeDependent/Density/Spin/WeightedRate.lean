/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Literal.Differences
import DFT.Continuum.Torus.TimeDependent.Density.Spin.WeightedTrace

/-!
# The spin-summed weighted rate in Lemma 3.8

## Main results

* `spin_rgD_split` isolates the pairing with the divergence of the total
  current, before any norm estimate.
* `spin_rgD_bound` controls the rate using just the H² norm of that divergence.
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Complex
open scoped ComplexConjugate

variable {D N : ℕ} [NeZero N] {σ : Type*} [Fintype σ]

/-- The cutoff-independent remainder bound for a jointly exchange-symmetric
spinor. The common field is real and the tagged orbital currents are summed
before evaluating the principal term. -/
theorem spin_rgD_split (hD : D ≤ 3) {Vee : Fn D} (hv : VeeAssumption Vee)
    {K : ℝ} (hK : 0 ≤ K) :
    ∃ C ≥ (0 : ℝ), ∀ M W (x : (Fin N → σ) → Wf N D) (fermi : Bool),
      0 ≤ M → IsReal W → MemHs 2 W → (∀ i, MemHsN 2 (x i)) → SpinExchange fermi x →
      |(∑ i, rgD Vee K M W (x i)) -
        N * (nxA11 N M W (fun q => ∑ i, divCurrent (x i) q)).im| ≤
          C * √(normHsSq 2 W) *
            (∑ i, (√(∑' p, totWeight 2 p * ‖x i p‖ ^ 2) * √(rgEbar M (x i)) + rgEbar M (x i))) := by
  classical
  obtain ⟨C,hC,h⟩ := paper_aux_tagged_rgD_split (N := N) hD hv hK
  refine ⟨C,hC,fun M W x fermi hM hr hw h2 hx => ?_⟩
  have ht i := h M W (x i) hM hr hw (h2 i)
  let j := fun q => ∑ i, divCurrent (x i) q
  have hA : nxA11 N M W j = ∑ i, nxA11 N M W (divCurrent (x i)) := by
    unfold nxA11
    rw [← Summable.tsum_finsetSum (fun i _ => (ht i).1)]
    apply tsum_congr
    intro q
    simp only [j, Finset.mul_sum, Finset.sum_div]
  change |(∑ i, rgD Vee K M W (x i)) - N * (nxA11 N M W j).im| ≤ _
  rw [spin_rgD_tagged hD hv K M hw h2 hx, hA, Complex.im_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => (ht i).2

/-- When the total current divergence belongs to H², its leading pairing is
bounded by Cauchy–Schwarz even if the individual divergences lack that regularity. -/
theorem spin_rgD_bound (hD : D ≤ 3) {Vee : Fn D} (hv : VeeAssumption Vee)
    {K : ℝ} (hK : 0 ≤ K) :
    ∃ C ≥ (0 : ℝ), ∀ M W (x : (Fin N → σ) → Wf N D) (fermi : Bool),
      0 ≤ M → IsReal W → MemHs 2 W → (∀ i, MemHsN 2 (x i)) → SpinExchange fermi x →
      MemHs 2 (fun q => ∑ i, divCurrent (x i) q) →
      |∑ i, rgD Vee K M W (x i)| ≤ C * √(normHsSq 2 W) *
        (√(normHsSq 2 (fun q => ∑ i, divCurrent (x i) q)) +
          ∑ i, (normHsSqN 2 (x i) + rgEbar M (x i))) := by
  classical
  obtain ⟨C,hC,hs⟩ := spin_rgD_split (σ := σ) (N := N) hD hv hK
  let A := 2 + 2 * (N : ℝ) ^ 2
  have hA : 1 ≤ A := by dsimp [A]; nlinarith [sq_nonneg (N : ℝ)]
  refine ⟨1+C*A, by positivity, fun M W x fermi hM hr hw h2 hx hj => ?_⟩
  let j := fun q => ∑ i, divCurrent (x i) q
  let nW := √(normHsSq 2 W)
  let E := fun i => rgEbar M (x i)
  let X := fun i => ∑' p, totWeight 2 p * ‖x i p‖ ^ 2
  let B := ∑ i, (normHsSqN 2 (x i) + E i)
  let R := ∑ i, (√(X i) * √(E i) + E i)
  have hc := (rg_current_bound (N := N) M hw hj).2
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hcur : |(N : ℝ) * (nxA11 N M W j).im| ≤ nW * √(normHsSq 2 j) := by
    rw [abs_mul, abs_of_nonneg hN.le]
    have h := mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm _).trans hc) hN.le
    exact h.trans_eq (by field_simp [hN.ne']; ring)
  have hs' := hs M W x fermi hM hr hw h2 hx
  change |(∑ i, rgD Vee K M W (x i)) - N * (nxA11 N M W j).im| ≤ C*nW*R at hs'
  have he i := rg_rgEbar_nonneg M (x i)
  have hn i := ne_normHsSqN_nonneg 2 (x i)
  have hm : R ≤ A * B := by
    dsimp only [R,B]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hz : 0 ≤ X i := tsum_nonneg fun p => mul_nonneg (ne_totWeight_nonneg 2 p) (sq_nonneg _)
    have h1 := (ne_totWeight_two_summable (h2 i)).2
    change X i ≤ _ at h1
    have h2' : 0 ≤ E i := he i
    have hcross := sq_nonneg (√(X i) - √(E i))
    rw [sub_sq, Real.sq_sqrt hz, Real.sq_sqrt h2'] at hcross
    have hAh : 0 ≤ (N : ℝ)^2 * (normHsSqN 2 (x i) + 2*E i) :=
      mul_nonneg (sq_nonneg _) (by linarith [hn i])
    dsimp only [A]
    nlinarith [hn i]
  have hr0 : 0 ≤ nW := Real.sqrt_nonneg _
  have hb0 : 0 ≤ B := Finset.sum_nonneg fun i _ => add_nonneg (hn i) (he i)
  change |∑ i, rgD Vee K M W (x i)| ≤ (1+C*A)*nW*(√(normHsSq 2 j)+B)
  calc
    _ ≤ C*nW*R + nW*√(normHsSq 2 j) := by
      simpa only [sub_add_cancel] using (abs_add_le ((∑ i, rgD Vee K M W (x i)) -
        N * (nxA11 N M W j).im) (N * (nxA11 N M W j).im)).trans (add_le_add hs' hcur)
    _ ≤ C*nW*(A*B) + nW*√(normHsSq 2 j) :=
      add_le_add (mul_le_mul_of_nonneg_left hm (mul_nonneg hC hr0)) (le_refl _)
    _ ≤ _ := by
      have h0 := mul_nonneg (mul_nonneg (mul_nonneg hC (by linarith : 0 ≤ A)) hr0)
        (Real.sqrt_nonneg (normHsSq 2 j))
      nlinarith [mul_nonneg hr0 hb0]

end DFT.Continuum.Torus.TimeDependent.Density
