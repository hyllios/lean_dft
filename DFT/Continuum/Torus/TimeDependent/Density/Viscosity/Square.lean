/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import ForMathlib.Analysis.Fourier.TorusTruncatedSymbol
import ForMathlib.Analysis.SpecialFunctions.Inequalities

/-!
# Completing the square for positive viscosity

## Main results

* `viscosity_negative_square` quantifies the negative feedback term in the
  clipped order-two energy, including its explicit dependence on viscosity.
-/

namespace DFT.Continuum.Torus.TimeDependent.Density

open DFT.Continuum.Torus.TDDFT

open scoped ComplexConjugate
variable {D : ℕ}

private theorem mode_square {ν : ℝ} (hν : 0 < ν) {u v r d : ℂ}
    (he : u = v + (ν : ℂ) * (-d - r)) :
    (conj u * d).re ≤ -(1 / (2*ν)) * ‖u‖^2 + 1/ν * ‖v‖^2 + ν * ‖r‖^2 := by
  have hi : (ν : ℂ) * (conj u * d) = conj u * v - conj u * u - (ν : ℂ) * (conj u * r) := by
    linear_combination (conj u)*he
  have hh := congrArg Complex.re hi
  rw [show conj u * u = (‖u‖^2 : ℝ) by rw [mul_comm, Complex.mul_conj, Complex.sq_norm]]
    at hh
  simp only [Complex.re_ofReal_mul, Complex.sub_re, Complex.ofReal_re] at hh
  have hV := (abs_le.mp (du_abs_re_conj_mul_le u v)).2
  have hR := (abs_le.mp (du_abs_re_conj_mul_le u r)).1
  apply (mul_le_mul_iff_right₀ hν).mp
  field_simp
  nlinarith only [hh, hV, mul_le_mul_of_nonneg_left hR hν.le,
    sq_nonneg (‖u‖ - 2 * ‖v‖), sq_nonneg (‖u‖ - 2 * ν * ‖r‖)]

/-- The dissipative term after the feedback constitutive relation is inserted.
All series converge absolutely at the stipulated spatial regularity. -/
theorem viscosity_negative_square {M ν : ℝ} (hM : 0 ≤ M) (hν : 0 < ν)
    {U V r d : Fn D} (hU : MemHs 2 U) (hV : MemHs 2 V) (hr : MemHs 2 r)
    (he : U = V + ν • (-d - r)) :
    (∑' q, conj (U q) * ((1 + rgB M q ^ 2 : ℝ) : ℂ) * d q).re ≤
      -(1 / (2 * ν)) * (∑' q, (1 + rgB M q ^ 2) * ‖U q‖ ^ 2) +
        (1 / ν) * normHsSq 2 V + ν * normHsSq 2 r := by
  have hν' : (ν : ℂ) ≠ 0 := by exact_mod_cast hν.ne'
  have hde : d = ν⁻¹ • (V - U) - r := by
    funext q
    have h := congrFun he q
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, Complex.real_smul,
      Complex.ofReal_inv] at h ⊢
    field_simp
    linear_combination h
  have hd : MemHs 2 d := hde ▸ ((hV.sub hU).smul ν⁻¹).sub hr
  let w (q : Mom D) := 1 + rgB M q ^ 2
  let e (f : Fn D) q := w q * ‖f q‖^2
  let P q := conj (U q) * ((w q : ℝ) : ℂ) * d q
  have hw q : 0 ≤ w q := by dsimp only [w]; positivity
  have hclip (q : Mom D) : 0 ≤ rgB M q := le_min (kSq_nonneg q)
    (by simpa only [sq] using mul_nonneg hM hM)
  have hle q : w q ≤ 1 + kSq q^2 := by
    exact add_le_add le_rfl (pow_le_pow_left₀ (hclip q) (rgB_le _ _) 2)
  have hs {f : Fn D} (hf : MemHs 2 f) : Summable (e f) :=
    hf.of_nonneg_of_le (fun q => mul_nonneg (hw q) (sq_nonneg _))
      (fun q => mul_le_mul_of_nonneg_right (hle q) (sq_nonneg _))
  have hb {f : Fn D} (hf : MemHs 2 f) : ∑' q, e f q ≤ normHsSq 2 f :=
    (hs hf).tsum_le_tsum (fun q => mul_le_mul_of_nonneg_right (hle q) (sq_nonneg _)) hf
  have hP : Summable P := Summable.of_norm_bounded ((hs hU).add (hs hd)) fun q => by
    dsimp only [P, e]
    rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (hw q)]
    rw [mul_right_comm ‖U q‖]
    calc _ = w q * (‖U q‖ * ‖d q‖) := by ring
      _ ≤ w q * (‖U q‖ ^ 2 + ‖d q‖ ^ 2) := mul_le_mul_of_nonneg_left
        (by nlinarith [sq_nonneg (‖U q‖ - ‖d q‖), sq_nonneg ‖U q‖, sq_nonneg ‖d q‖]) (hw q)
      _ = _ := by ring
  have hp q : (P q).re ≤ -(1/(2*ν)) * e U q + 1/ν * e V q + ν * e r q := by
    have h := mode_square hν (u := U q) (v := V q) (r := r q) (d := d q) (congrFun he q)
    have hh := mul_le_mul_of_nonneg_left h (hw q)
    dsimp only [P, e]
    rw [mul_comm (conj (U q)), mul_assoc, Complex.re_ofReal_mul]
    linarith
  change (∑' q, P q).re ≤ _
  rw [Complex.re_tsum hP]
  have hi := (hP.mapL Complex.reCLM).tsum_le_tsum hp
    ((((hs hU).mul_left _).add ((hs hV).mul_left _)).add ((hs hr).mul_left _))
  simp only [(((hs hU).mul_left _).add ((hs hV).mul_left _)).tsum_add ((hs hr).mul_left _),
    ((hs hU).mul_left _).tsum_add ((hs hV).mul_left _), tsum_mul_left] at hi
  exact hi.trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hb hV) (by positivity)))
    (mul_le_mul_of_nonneg_left (hb hr) hν.le))

end DFT.Continuum.Torus.TimeDependent.Density
