/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Spectral.GraphEnergy
import DFT.Continuum.Torus.TimeDependent.Density.Spectral.Multiplication

/-!
# Unshifted graph propagation in Lemma 3.7

## Main results

* `spectral_graph_commutator_rate` gives the displayed graph derivative of the cutoff equation.
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Complex Set
open scoped lp InnerProductSpace

variable {N D : ℕ} [NeZero N] {fermionic : Bool} {Vee : Fn D}
variable {ι : Type} (b : HilbertBasis ι ℂ (exchangeSector N D fermionic)) (E : ι → ℝ)
variable (hf : ∀ L : ℝ, {i | E i ≤ L}.Finite) (L : ℝ)
variable (he : ∀ i, MemHsN 2 (b i).val ∧ hamAct Vee 0 (b i).val = (E i : ℂ) • (b i).val)
variable (hv : VeeAssumption Vee)
local notation3 "X" => ↥(b.energyProjection E hf L).range

include he hv in
private theorem range_h2 (x : X) : MemHsN 2 x.val.val := by
  obtain ⟨z, hz⟩ := x.property
  rw [← hz]
  exact (spectralCutoff_graph b E hf he hv L).1 z

omit [NeZero N] in
private theorem graph_norm_sq (a : ℓ²(Fin N → Mom D, ℂ)) : ‖a‖ ^ 2 = normL2SqN a := by
  simpa [normL2SqN] using lp.norm_rpow_eq_tsum (p := 2) (by norm_num) a

include he hv in
private theorem apply_unshifted (x : X) :
    ⇑((spectralGraphOperator b E hf L he hv 0 x).val.val) = hamAct Vee 0 x.val.val := by
  simpa only [hamK, Complex.ofReal_zero, zero_smul, add_zero] using
    spectralGraphOperator_apply b E hf L he hv 0 x

include hv in
/-- The unit lower form bound controls L² by the unshifted operator. -/
theorem spectral_graph_floor {x : Wf N D} (hx : MemHsN 2 x)
    (hlower : ∀ u : Wf N D, MemHsN 1 u → normL2SqN u ≤ rgQf Vee 0 u) :
    normL2SqN x ≤ normL2SqN (hamAct Vee 0 x) := by
  have h := hlower x (ne_memHsN_one hx).1
  rw [← rg_Q_eq hv 0 hx, hamK, Complex.ofReal_zero, zero_smul, add_zero] at h
  have hr := ne_norm_inner_le hx.memL2N ((ne_ham0_bound (N := N) hv).choose_spec.2 _ hx).1
  have hle := h.trans ((Complex.re_le_norm _).trans hr)
  nlinarith [Real.sq_sqrt (ne_normL2SqN_nonneg x),
    Real.sq_sqrt (ne_normL2SqN_nonneg (hamAct Vee 0 x)),
    sq_nonneg (√(normL2SqN x) - √(normL2SqN (hamAct Vee 0 x)))]

include he hv in
private theorem potential_pair_real (hD : D ≤ 3) (x : X) {W : Fn D} (hW : MemHs 2 W)
    (hr : IsReal W) : (innerN x.val.val (potAct W x.val.val)).im = 0 := by
  have hx := range_h2 b E hf L he hv x
  have h0 := (ne_ham0_bound (N := N) hv).choose_spec.2 _ hx
  have hp := rg_potAct_memL2N hD hW hx
  have hs : hamAct Vee W x.val.val = hamAct Vee 0 x.val.val + potAct W x.val.val := by
    rw [ne_ham0_eq]; unfold hamAct; abel
  have h := spectralLin_skew b E hf L he hv hD hW hr x
  rw [spectralLin, inner_smul_right, spectralProject_inner b E hf L x (hs ▸ h0.1.add hp)] at h
  rw [hs, ne_inner_add_right (ne_summable_inner hx.memL2N h0.1)
    (ne_summable_inner hx.memL2N hp)] at h
  have hz := rg_im_inner_hamK hv 0 hx
  simp only [hamK, Complex.ofReal_zero, zero_smul, add_zero] at hz
  simpa [Complex.mul_re, hz] using h

set_option maxHeartbeats 1200000 in -- Compose two spectral subtype coercions.
include he hv in
/-- TeX 918–922. The physical cutoff drops out of the graph derivative by symmetry
and commutation. The estimate is linear in the H² norm of the potential and
uniform in the cutoff. The spectral floor is Assumption 2.1's energy convention. -/
theorem spectral_graph_commutator_rate (hD : D ≤ 3)
    (hlower : ∀ u : Wf N D, MemHsN 1 u → normL2SqN u ≤ rgQf Vee 0 u) :
    ∃ C ≥ (0 : ℝ), ∀ L (ψ : ℝ → (b.energyProjection E hf L).range) (s : Set ℝ)
      (t : ℝ) (W : Fn D), MemHs 2 W → IsReal W →
      HasDerivWithinAt ψ (spectralLin b E hf L Vee W (ψ t)) s t →
      let x := (ψ t).val.val
      let H := hamAct (N := N) Vee 0
      let d := 2 * (innerN (H x) (H (potAct W x) - potAct W (H x))).im
      HasDerivWithinAt (fun u => normL2SqN (H (ψ u).val.val)) d s t ∧
        |d| ≤ C * √(normHsSq 2 W) * normL2SqN (H x) := by
  obtain ⟨B,hB,hb⟩ := ne_ham0_bound (N := N) hv
  obtain ⟨M,hM,hm⟩ := spectral_potAct_h2 (N := N) hD
  obtain ⟨C,hC,hc⟩ := spectralGraph_h2_le (N := N) hv 0
  refine ⟨2 * √(2 * B * M * C), by positivity, ?_⟩
  intro L ψ s t W hW hr hψ
  let Rng := (b.energyProjection E hf L).range
  let A := spectralGraphOperator b E hf L he hv 0
  let x := ψ t
  let v := spectralLin b E hf L Vee W x
  let H := hamAct (N := N) Vee 0
  let a : Wf N D := x.val.val
  let Y : Wf N D := (A x).val.val
  let P := potAct W a
  have hA (u : Rng) : ⇑(A u).val.val = H u.val.val := apply_unshifted b E hf L he hv u
  have ha := range_h2 b E hf L he hv x
  have hY := range_h2 b E hf L he hv (A x)
  have hZ := range_h2 b E hf L he hv (A (A x))
  have hp := hm W a hW ha
  have hH0 := hb a ha
  have hHP := hb P hp.1
  have hPY := rg_potAct_memL2N hD hW hY
  have hpReal : (innerN Y (potAct W Y)).im = 0 := potential_pair_real b E hf L he hv hD (A x) hW hr
  have hs : hamAct Vee W a = Y + P := by
    change hamAct Vee W a = (⇑(A x).val.val : Wf N D) + P
    rw [hA, show H a = _ from ne_ham0_eq Vee a]
    unfold hamAct P; abel
  have hsym := spectralGraphOperator_symmetric b E hf L he hv 0
  have hf0 : (innerN (A (A x)).val.val Y).im = 0 := by
    have hz := rg_im_inner_hamK hv 0 hY
    simp only [hamK, Complex.ofReal_zero, zero_smul, add_zero] at hz
    rw [hA, ne_inner_conj, Complex.conj_im, show (innerN Y (H (A x).val.val)).im = 0 from hz,
      neg_zero]
  have hmove : (inner ℂ (A x) (A v)).re = (innerN Y (H P)).im := by
    have e : inner ℂ (A x) (A v) = inner ℂ (A (A x)) v := (hsym _ _).symm
    rw [e]
    change (inner ℂ (A (A x)) ((-I) • _)).re = _
    rw [inner_smul_right, spectralProject_inner b E hf L _ (hs ▸ hY.memL2N.add hp.1.memL2N),
      hs, ne_inner_add_right (ne_summable_inner hZ.memL2N hY.memL2N)
        (ne_summable_inner hZ.memL2N hp.1.memL2N)]
    have hsplit : innerN (A (A x)).val.val P = innerN Y (H P) := by
      rw [hA]
      exact (ne_ham0_sym hv hY hp.1).symm
    simp only [neg_mul, neg_re, mul_re, I_re, add_re, zero_mul, I_im, add_im, one_mul, zero_sub,
      neg_add_rev, neg_neg]
    change (innerN (A (A x)).val.val Y).im + (innerN (A (A x)).val.val P).im = _
    rw [hf0, zero_add, hsplit]
  have hcomm : (innerN Y (H P - potAct W Y)).im = (innerN Y (H P)).im := by
    rw [ne_inner_sub_right (ne_summable_inner hY.memL2N hHP.1) (ne_summable_inner hY.memL2N hPY),
      Complex.sub_im, hpReal, sub_zero]
  have heq (u : Rng) : ‖A u‖ ^ 2 = normL2SqN (H u.val.val) := by
    change ‖(A u).val.val‖ ^ 2 = _
    rw [graph_norm_sq, hA]
  let : InnerProductSpace ℝ Rng := InnerProductSpace.rclikeToReal ℂ Rng
  have hd := ((A.restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt t hψ).norm_sq
  rw [real_inner_eq_re_inner ℂ, RCLike.re_to_complex] at hd
  change HasDerivWithinAt (fun u => ‖A (ψ u)‖ ^ 2) (2 * (inner ℂ (A x) (A v)).re) s t at hd
  simp only [heq, hmove] at hd
  have hYa : Y = H a := hA x
  change HasDerivWithinAt _ (2 * (innerN (H a) (H P - potAct W (H a))).im) s t ∧
    |2 * (innerN (H a) (H P - potAct W (H a))).im| ≤ _ * _ * normL2SqN (H a)
  rw [← hYa, hcomm]
  refine ⟨hd, ?_⟩
  have hfloor := spectral_graph_floor hv ha hlower
  have hgraph := hc a ha
  simp only [hamK, Complex.ofReal_zero, zero_smul, add_zero] at hgraph
  have h1 : normHsSqN 2 a ≤ (2*C) * normL2SqN Y := by
    rw [hYa]; nlinarith [mul_le_mul_of_nonneg_left hfloor hC]
  have hw := nx_normHsSq_nonneg 2 W
  have h2 : normL2SqN (H P) ≤ 2*B*M*C * normHsSq 2 W * normL2SqN Y := calc
    _ ≤ B * normHsSqN 2 P := hHP.2
    _ ≤ B * (M * normHsSq 2 W * ((2*C) * normL2SqN Y)) := by
      exact mul_le_mul_of_nonneg_left
        (hp.2.trans (mul_le_mul_of_nonneg_left h1 (mul_nonneg hM hw))) hB
    _ = _ := by ring
  have hbnd := (Complex.abs_im_le_norm _).trans (ne_norm_inner_le hY.memL2N hHP.1)
  change |2 * (innerN Y (H P)).im| ≤ 2 * √(2*B*M*C) * √(normHsSq 2 W) * normL2SqN Y
  rw [abs_mul, abs_of_pos (by norm_num : 0 < (2 : ℝ))]
  calc
    _ ≤ 2 * (√(normL2SqN Y) * √(2*B*M*C * normHsSq 2 W * normL2SqN Y)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact hbnd.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h2) (Real.sqrt_nonneg _))
    _ = _ := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
      nlinarith only [Real.sq_sqrt (ne_normL2SqN_nonneg Y),
        congrArg (fun r => 2 * √(2*B*M*C) * √(normHsSq 2 W) * r)
          (Real.sq_sqrt (ne_normL2SqN_nonneg Y))]

end DFT.Continuum.Torus.TimeDependent.Density
