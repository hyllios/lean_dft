/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Schrodinger.Dirac.Cutoff
import QM.Schrodinger.Dirac.Pauli
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # Electrostatic multiplication and momentum on Schwartz space -/

noncomputable section

open MeasureTheory Filter Set Topology SchwartzMap LineDeriv
open scoped SchwartzMap InnerProductSpace ContDiff LineDeriv Real ComplexConjugate

namespace QM.Schrodinger.Dirac

namespace Electrostatic

/-- Orbital test space. The two Pauli components are handled by block matrices. -/
abbrev Orb := 𝓢(X, ℂ)
abbrev Op := Module.End ℂ Orb

/-- Scalar imaginary unit on the test space. -/
def unit : Foldy.Imag Op where
  i := algebraMap ℂ Op Complex.I
  central A := (Algebra.commutes _ A).symm
  sq := by rw [← map_mul, Complex.I_mul_I, map_neg, map_one]

/-- Partial derivative in a coordinate direction. -/
def diff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : Fin 3) (f : X → E) (x : X) := fderiv ℝ f x (e j)

lemma tempered {V : X → ℝ} (hV : Function.HasTemperateGrowth V) (j : Fin 3) :
    Function.HasTemperateGrowth (diff j V) := by
  have hd : Function.HasTemperateGrowth (fderiv ℝ V) := by
    refine ⟨hV.1.fderiv_right (by simp), fun n ↦ ?_⟩
    simp_rw [norm_iteratedFDeriv_fderiv]
    exact hV.2 (n + 1)
  exact (ContinuousLinearMap.apply ℝ ℝ (e j)).hasTemperateGrowth.comp hd

lemma mixed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X → E} (hf : ContDiff ℝ ∞ f) (j k : Fin 3) :
    diff j (diff k f) = diff k (diff j f) := by
  funext x
  have hd := (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  have hs := hf.contDiffAt (x := x) |>.isSymmSndFDerivAt (by simp)
  unfold diff
  rw [fderiv_clm_apply hd (differentiableAt_const _),
    fderiv_clm_apply hd (differentiableAt_const _)]
  simpa using hs (e j) (e k)

/-- Orbital momentum at ℏ = 1. -/
def momentum (j : Fin 3) : Op :=
  (-Complex.I) • (lineDerivOpCLM ℂ Orb (e j)).toLinearMap

lemma momentum_apply (j : Fin 3) (f : Orb) (x : X) :
    momentum j f x = -Complex.I * diff j (⇑f) x := by
  change -Complex.I * (∂_{e j} f) x = _
  rw [lineDerivOp_apply, f.differentiableAt.lineDeriv_eq_fderiv]
  rfl

/-- Real electrostatic field acting complex linearly. -/
def mult (V : X → ℝ) : Op := (smulLeftCLM ℂ (fun x ↦ (V x : ℂ))).toLinearMap

lemma mult_apply {V : X → ℝ} (hV : Function.HasTemperateGrowth V) (f : Orb) (x : X) :
    mult V f x = V x • f x := by
  change smulLeftCLM ℂ (fun y ↦ (V y : ℂ)) f x = _
  have hc : Function.HasTemperateGrowth (fun y ↦ (V y : ℂ)) :=
    Complex.ofRealCLM.hasTemperateGrowth.comp hV
  rw [smulLeftCLM_apply_apply hc, Complex.coe_smul]

lemma commute (j k : Fin 3) : momentum j * momentum k = momentum k * momentum j := by
  have eq (a : Fin 3) (f : Orb) : ⇑(∂_{e a} f : Orb) = diff a (⇑f) := by
    funext x
    rw [lineDerivOp_apply, f.differentiableAt.lineDeriv_eq_fderiv]
    rfl
  ext f x
  change (-Complex.I) • (∂_{e j} ((-Complex.I) • (∂_{e k} f))) x =
    (-Complex.I) • (∂_{e k} ((-Complex.I) • (∂_{e j} f))) x
  rw [lineDerivOp_smul, lineDerivOp_smul, smul_apply, smul_apply,
    eq, eq, eq, eq, mixed (f.smooth _) j k]

lemma gradient {V : X → ℝ} (hV : Function.HasTemperateGrowth V) (j : Fin 3) :
    momentum j * mult V - mult V * momentum j = -(unit.i * mult (diff j V)) := by
  ext f x
  change momentum j (mult V f) x - mult V (momentum j f) x =
    -(Complex.I * mult (diff j V) f x)
  rw [momentum_apply, mult_apply hV, mult_apply (tempered hV j), momentum_apply]
  have he : ⇑(mult V f) = fun y ↦ V y • f y := funext (mult_apply hV f)
  rw [he]
  unfold diff
  rw [fderiv_fun_smul (hV.1.differentiable (by simp) x) f.differentiableAt]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, Complex.real_smul]
  ring

end Electrostatic

end QM.Schrodinger.Dirac
end
