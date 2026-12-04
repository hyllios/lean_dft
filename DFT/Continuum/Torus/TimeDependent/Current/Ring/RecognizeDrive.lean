/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis, Codex
-/
import DFT.Continuum.Torus.TimeDependent.Current.Ring.Laboratory

/-!
# Recovering both drives from current balance

Spatial momentum balance determines the entire field formed from the scalar
gradient and the rate of the circulating vector potential. Its periodic primitive
and its zero mode recover the two potentials used in the uniform-gauge comparison.
-/

open QM.ManyBody.Torus QM.ManyBody.Torus.Ring

namespace DFT.Continuum.Torus.TimeDependent.Current.Ring

open DFT.Continuum.Torus.TDDFT QM.ManyBody.Torus
open DFT.Continuum.Torus.TDDFT.RingCurrent QM.ManyBody.Torus.Ring
open DFT.Continuum.Torus.TimeDependent.Density

open Complex Set ForMathlib

variable {N : ℕ} [NeZero N]

/-- All Fourier modes of the current balance determine the mean-zero scalar
potential and the circulation derivative uniquely at each time. -/
theorem Inputs.Regular.recognize_drive {U : Inputs} {c B : ℝ} (reg : U.Regular c B)
    (hc : 0 < c) (hB : 0 ≤ B) {w : Fn 1} (hw : VeeAssumption w)
    {ψ : Wf N 1} (hm : MemH12 ψ) {a α : ℝ} {V : Fn 1} (hV : MemHs 2 V) (v0 : V 0 = 0)
    (bal : ∀ k, U.movingCurrentRate a α k = derivativeSymbol k^3 * U.n k -
      internalForce w ψ k - 2*appliedForce U.n V k) :
    V = scalarDrive U.n U.J U.Jt w a ψ ∧ α = U.rate w a ψ := by
  let g := α • uniformMode + dx V
  let F := numerator U.n U.J U.Jt w a ψ
  have hg : MemHs 1 g := ((uniformMode_mem 1).smul α).add (dx_bound 1 hV).1
  have gz : g 0 = (α : ℂ) := by simp [g,uniformMode,dx,derivativeSymbol,Complex.real_smul]
  have prim : primitive g = V := by
    funext k
    by_cases hk : k = 0
    · simpa only [hk,primitive_zero_mode] using v0.symm
    · have nz : derivativeSymbol k ≠ 0 := by
        intro h
        have e := symbol_norm_sq k
        rw [h,norm_zero,zero_pow (by decide : 2 ≠ 0)] at e
        exact (kSq_pos_of_ne_zero hk).ne' e.symm
      exact (mul_left_cancel₀ nz) (by simpa [g,uniformMode,hk,dx] using derivative_primitive g k)
  have hs := summable_of_memHs_two (by decide : 1 ≤ 3) (memHs_two_of_memHs_four reg.n_hs)
  have prod : product U.n g = F := by
    funext k
    have eqn := appliedForce_primitive hs hg.memL2 k
    rw [prim,gz] at eqn
    have force := bal k
    simp only [Inputs.movingCurrentRate,F,numerator,Pi.smul_apply,Pi.sub_apply,Pi.add_apply,
      Complex.real_smul,dx] at *
    push_cast at *
    linear_combination (norm := ring) -eqn + force / 2
  obtain ⟨_,_,bound⟩ := numerator_bound (N := N) hw hB
  have mf := (bound _ _ _ reg.n_hs reg.n_bound reg.j_hs reg.j_bound reg.jt_hs reg.jt_bound a ψ hm).1
  obtain ⟨mg,force,_,_⟩ := divideForce_spec hs mf hc reg.floor
  have unique : g = feedback U.n U.J U.Jt w a ψ := product_injective hs hc reg.floor
    hg.memL2 mg (prod.trans force.symm)
  refine ⟨prim.symm.trans (congrArg primitive unique),?_⟩
  have mean := congrArg Complex.re (congrFun unique 0)
  rwa [gz,Complex.ofReal_re] at mean

end DFT.Continuum.Torus.TimeDependent.Current.Ring
