/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis, Codex
-/
import DFT.Continuum.Torus.TimeDependent.Current.Ring.Flow.Feedback

/-!
# The kinetic commutator for equal physical currents

Two representing states in uniform gauges have a paramagnetic current
difference proportional to the prescribed density. Consequently their
kinetic commutator difference is controlled by the scalar potential
itself in L² and the circulation difference.
-/

open QM.ManyBody.Torus QM.ManyBody.Torus.Ring

namespace DFT.Continuum.Torus.TimeDependent.Current.Ring

open DFT.Continuum.Torus.TDDFT QM.ManyBody.Torus
open DFT.Continuum.Torus.TDDFT.RingCurrent QM.ManyBody.Torus.Ring
open DFT.Continuum.Torus.TimeDependent.Density

open Complex ForMathlib
open scoped ComplexConjugate

variable {N : ℕ} [NeZero N]

private noncomputable def testField (v g : Fn 1) : ℂ := ∑' k, v k * g (-k)

private theorem testField_bound {v g : Fn 1} (hv : MemL2 v) (hg : MemL2 g) :
    Summable (fun k => v k * g (-k)) ∧ ‖testField v g‖^2 ≤ normL2Sq v * normL2Sq g := by
  have hn : Summable (fun k => ‖g (-k)‖^2) := (Equiv.neg (Mom 1)).summable_iff.mpr hg
  have ⟨s,b⟩ := ForMathlib.summable_mul_and_tsum_mul_sq_le
    (fun k => norm_nonneg (v k)) (fun k => norm_nonneg (g (-k))) hv hn
  have h : Summable (fun k => ‖v k*g (-k)‖) := by simpa only [norm_mul] using s
  refine ⟨h.of_norm,(pow_le_pow_left₀ (norm_nonneg _) (norm_tsum_le_tsum_norm h) 2).trans ?_⟩
  have negsum : (∑' k : Mom 1, ‖g (-k)‖^2) = normL2Sq g :=
    (Equiv.neg (Mom 1)).tsum_eq (fun k => ‖g k‖^2)
  rw [negsum] at b
  simpa only [norm_mul,normL2Sq] using b

private theorem kinetic_pair_test {fermionic : Bool} {v : Fn 1} (rv : IsReal v) (hv : MemL2 v)
    {ψ : Wf N 1} (sym : IsSymm fermionic ψ) (hψ : MemHsN 2 ψ) :
    let z := innerN (potAct v ψ) (kinAct ψ)
    I*(z-conj z) = testField v (divCurrent ψ) := by
  intro z
  have hz := ne_im_potAct_kin (by decide : 1 ≤ 3) rv hv sym hψ
  rw [show z - conj z = _ from hz,← mul_assoc,← tsum_mul_left]
  apply tsum_congr
  intro k
  have hn : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  field_simp [hn,I_ne_zero]

/-- Exact H¹ energy control of the kinetic commutator defect caused by the
difference of uniform gauge fields a and b. -/
theorem kinetic_current_defect {fermionic : Bool} {v n : Fn 1} (rv : IsReal v) (hv : MemL2 v)
    (hn : MemL2 (dx n)) {ψ φ : Wf N 1} (sψ : IsSymm fermionic ψ) (sφ : IsSymm fermionic φ)
    (hψ : MemHsN 2 ψ) (hφ : MemHsN 2 φ) (mψ : MemH12 ψ) (mφ : MemH12 φ) {a b : ℝ}
    (cur : paramagnetic ψ - paramagnetic φ = (2*(a-b)) • n) :
    (2*((innerN (potAct v ψ) (kinAct ψ)).im - (innerN (potAct v φ) (kinAct φ)).im))^2 ≤
      (2*(a-b))^2 * (normL2Sq v * normL2Sq (dx n)) := by
  let X := innerN (potAct v ψ) (kinAct ψ)
  let Y := innerN (potAct v φ) (kinAct φ)
  let d : ℝ := 2*(a-b)
  have grad k : divCurrent ψ k - divCurrent φ k = (d : ℂ)*dx n k := by
    rw [← derivative_paramagnetic hψ,← derivative_paramagnetic hφ,← mul_sub]
    have he := congrFun cur k
    change paramagnetic ψ k-paramagnetic φ k = (d : ℂ)*n k at he
    rw [he]
    unfold dx
    ring
  have jψ := (divCurrent_memHs_zero (by decide) mψ).memL2
  have jφ := (divCurrent_memHs_zero (by decide) mφ).memL2
  have sub : testField v (divCurrent ψ)-testField v (divCurrent φ) =
      (d : ℂ)*testField v (dx n) := by
    unfold testField
    rw [← (testField_bound hv jψ).1.tsum_sub (testField_bound hv jφ).1,← tsum_mul_left]
    apply tsum_congr
    intro k
    rw [← mul_sub,grad]
    ring
  have e : I * (X-conj X) - I * (Y-conj Y) = (d : ℂ)*testField v (dx n) := by
    rw [show I * (X-conj X) = _ from kinetic_pair_test rv hv sψ hψ,
      show I * (Y-conj Y) = _ from kinetic_pair_test rv hv sφ hφ,sub]
  have re := congrArg Complex.re e
  simp only [Complex.sub_re,Complex.mul_re,Complex.I_re,Complex.I_im,zero_mul,one_mul,
    Complex.conj_im,Complex.sub_im,Complex.ofReal_im,Complex.ofReal_re,zero_sub,sub_zero] at re
  have signed : 2*(X.im-Y.im) = -(d*(testField v (dx n)).re) := by linarith
  change (2*(X.im-Y.im))^2 ≤ d^2 * _
  rw [signed,neg_sq,mul_pow]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg d)
  exact (sq_le_sq.mpr (by simpa using abs_re_le_norm (testField v (dx n)))).trans
    (testField_bound hv hn).2

end DFT.Continuum.Torus.TimeDependent.Current.Ring
