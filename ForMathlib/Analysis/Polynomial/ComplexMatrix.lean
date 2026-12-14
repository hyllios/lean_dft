/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import ForMathlib.Analysis.Polynomial.Projection
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Basic.Complex.BigOperators

/-!
# Real polynomial descriptions of complex matrix equations

## Main results

* `Semialgebraic.MatrixFn.eq` reduces matrix equality to real polynomial inequalities.
* Products, adjoints, traces and real diagonal matrices preserve polynomial dependence.
-/

@[expose] public section

namespace Semialgebraic

open Matrix

variable {E : Type} [AddCommGroup E] [Module ℝ E]

/-- Both components are real polynomials. -/
def ComplexFn (f : E → ℂ) : Prop :=
  PolynomialFn E (fun x => (f x).re) ∧ PolynomialFn E (fun x => (f x).im)

namespace ComplexFn

variable {f g : E → ℂ}

theorem const (a : ℂ) : ComplexFn (fun _ : E => a) := ⟨.const _, .const _⟩

theorem linear (l : E →ₗ[ℝ] ℂ) : ComplexFn l :=
  ⟨.linear (Complex.reLm.comp l), .linear (Complex.imLm.comp l)⟩

theorem add (hf : ComplexFn f) (hg : ComplexFn g) : ComplexFn (fun x => f x + g x) :=
  ⟨hf.1.add hg.1, hf.2.add hg.2⟩

theorem mul (hf : ComplexFn f) (hg : ComplexFn g) : ComplexFn (fun x => f x * g x) := by
  simp only [ComplexFn, Complex.mul_re, Complex.mul_im]
  exact ⟨(hf.1.mul hg.1).sub (hf.2.mul hg.2), (hf.1.mul hg.2).add (hf.2.mul hg.1)⟩

theorem conj (hf : ComplexFn f) : ComplexFn (fun x => star (f x)) := by
  change ComplexFn (fun x => starRingEnd ℂ (f x))
  simp only [ComplexFn, Complex.conj_re, Complex.conj_im]
  exact ⟨hf.1, hf.2.neg⟩

theorem sum {ι : Type} [Fintype ι] {p : E → ι → ℂ}
    (hp : ∀ i, ComplexFn (fun x => p x i)) : ComplexFn (fun x => ∑ i, p x i) := by
  simp only [ComplexFn, Complex.re_sum, Complex.im_sum]
  exact ⟨PolynomialFn.sum _ (p := fun i x => (p x i).re) (fun i => (hp i).1),
    PolynomialFn.sum _ (p := fun i x => (p x i).im) (fun i => (hp i).2)⟩

theorem eq (hf : ComplexFn f) (hg : ComplexFn g) : Formula E (fun x => f x = g x) :=
  ((Formula.eq hf.1 hg.1).and (Formula.eq hf.2 hg.2)).congr fun _ => Complex.ext_iff.symm

end ComplexFn

variable {ι : Type}

/-- A complex matrix whose entries are polynomial in real coordinates. -/
def MatrixFn (A : E → Matrix ι ι ℂ) : Prop :=
  ∀ i j, ComplexFn (fun x => A x i j)

namespace MatrixFn

variable {A B : E → Matrix ι ι ℂ}

theorem const (a : Matrix ι ι ℂ) : MatrixFn (fun _ : E => a) := fun _ _ => .const _

theorem linear (l : E →ₗ[ℝ] Matrix ι ι ℂ) : MatrixFn l :=
  fun i j => .linear ((entryLinearMap ℝ ℂ i j).comp l)

theorem mul [Fintype ι] (ha : MatrixFn A) (hb : MatrixFn B) : MatrixFn (fun x => A x * B x) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact ComplexFn.sum (p := fun x k => A x i k * B x k j) fun k => (ha i k).mul (hb k j)

theorem adjoint (ha : MatrixFn A) : MatrixFn (fun x => (A x)ᴴ) :=
  fun i j => (ha j i).conj

theorem transpose (ha : MatrixFn A) : MatrixFn (fun x => (A x)ᵀ) := fun i j => ha j i

theorem trace [Fintype ι] (ha : MatrixFn A) : ComplexFn (fun x => (A x).trace) :=
  ComplexFn.sum (p := fun x i => A x i i) fun i => ha i i

theorem diagonal [DecidableEq ι] (d : E →ₗ[ℝ] (ι → ℝ)) :
    MatrixFn (fun x => Matrix.diagonal fun i => (d x i : ℂ)) := by
  intro i j
  by_cases hij : i = j
  · subst j
    simp only [diagonal_apply_eq, ComplexFn, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨.linear ((LinearMap.proj i).comp d), .const _⟩
  · simp only [diagonal_apply_ne _ hij]
    exact .const _

theorem eq [Finite ι] (ha : MatrixFn A) (hb : MatrixFn B) : Formula E (fun x => A x = B x) := by
  apply (Formula.all (R := fun x i => ∀ j, A x i j = B x i j) _).congr
  · exact fun _ => Matrix.ext_iff
  · intro i
    exact Formula.all (R := fun x j => A x i j = B x i j) fun j => (ha i j).eq (hb i j)

end MatrixFn

end Semialgebraic
