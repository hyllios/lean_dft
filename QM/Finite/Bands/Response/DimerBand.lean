/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Finite.Bands.Response.Trace

/-!
# Static response of a flat-band dimer insulator

In each cell take the symmetric and antisymmetric orbitals.
The cell phase has unit modulus. Only the relative phase
between the two sites distinguishes intra- and interband terms.

## Main results

* `local_form` computes the form factors in the energy basis.
* `static` evaluates the full trace response per site.
-/

namespace QM.Finite.Bands.Response

noncomputable section
open Matrix Real QM.Finite
open scoped Matrix.Norms.L2Operator

variable {β x y : ℝ}

namespace Insulator

def siteWave (q : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  diagonal ![Complex.exp ((↑(-(q/2 : ℝ)) : ℂ)*Complex.I),Complex.exp ((q/2 : ℝ)*Complex.I)]

def form (q : ℝ) (s t : Fin 2) : ℂ :=
  if s = t then (cos (q/2) : ℂ) else -(sin (q/2) : ℂ)*Complex.I

def hadamard : Matrix (Fin 2) (Fin 2) ℂ := !![1,1;1,-1]

theorem local_form (q : ℝ) :
    (1/2 : ℂ) • (hadamard * siteWave q * hadamard) = Matrix.of (form q) := by
  have he (t : ℝ) : Complex.exp ((t : ℂ)*Complex.I) =
      (cos t : ℂ) + (sin t : ℂ)*Complex.I := by rw [Complex.exp_mul_I]; simp
  ext i j
  simp only [siteWave,he,cos_neg,sin_neg,Matrix.smul_apply,Matrix.mul_apply,Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    norm_num [hadamard,form,Matrix.diagonal_apply] <;> ring

def levels : Fin 2 → ℝ := ![-1,1]

def response (β q : ℝ) :=
  slope β 1 * cos (q/2)^2 + (1-2*fermi β 1)/2 * sin (q/2)^2

lemma cell (β q : ℝ) :
    (∑ i, ∑ j, weight β (levels i) (levels j)*‖form q i j‖^2) = 2*response β q := by
  have hs (i j : Fin 2) : ‖form q i j‖^2 =
      if i = j then cos (q/2)^2 else sin (q/2)^2 := by
    unfold form
    split <;> simp only [norm_neg,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      Complex.norm_I,mul_one,sq_abs]
  norm_num [levels,hs,response,Fin.sum_univ_two,weight,even_slope,complement]
  ring

variable {L : ℕ}

def wave (L : ℕ) (q : ℝ) : Matrix (Fin L × Fin 2) (Fin L × Fin 2) ℂ :=
  fun i j => if i.1 = j.1 then Complex.exp ((2*i.1.val*q : ℝ)*Complex.I) * form q i.2 j.2
    else 0

theorem static (hL : 0 < L) (β q : ℝ) :
    intensity β (fun k => levels k.2) (wave L q) / (2*L) = response β q := by
  have he (i : Fin L) (s : Fin 2) :
      (∑ j : Fin L × Fin 2, weight β (levels s) (levels j.2)*‖wave L q (i,s) j‖^2) =
      ∑ t, weight β (levels s) (levels t)*‖form q s t‖^2 := by
    rw [Fintype.sum_prod_type,Finset.sum_eq_single i]
    · have hq (t : ℝ) : ‖Complex.exp ((t : ℂ)*Complex.I)‖ = 1 := by
        rw [Complex.norm_exp]; simp
      simp only [wave,↓reduceIte,norm_mul,hq,one_mul]
    · intro k _ hk
      simp [wave,Ne.symm hk]
    · simp
  rw [intensity,Fintype.sum_prod_type]
  simp_rw [he,cell]
  simp
  field_simp

end Insulator

end

end QM.Finite.Bands.Response
