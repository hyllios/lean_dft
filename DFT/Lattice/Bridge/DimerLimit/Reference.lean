/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.DimerLimit.Support

/-!
# Comparing with a doubly occupied reference orbital

At zero interaction the ratio is exactly the density coordinate.
In the ordered up/down configuration basis the coefficient matrix
is the outer product of a single normalized real spatial orbital.

## Main results

* `orbital` identifies the doubly occupied orbital.
* `reference` gives the free inverse and both operator expectations.
-/

namespace DFT.Lattice.Bridge.DimerLimit

noncomputable section
open Matrix Real Filter Topology HubbardDimer
open DFT.Lattice.HK DFT.Lattice.KohnSham DFT.Lattice.Spin DFT.Lattice.TDDFT QM.Finite

variable {t U x r s z : ℝ}

lemma free_root (ht : 0 < t) (hx : |x| < 1) :
    root t 0 x = 1 ∧ charge t 0 x = x := by
  have hh := strict ht 0 hx
  simp [charge,root,den,hh.ne']

lemma free_field (ht : 0 < t) (hx : |x| < 1) :
    potential t 0 x = -2 * t * x / √(1 - x ^ 2) := by
  have hh := bias_eq ht le_rfl hx
  rw [(free_root ht hx).1,(free_root ht hx).2,dimerS] at hh
  norm_num at hh
  rw [← hh]
  ring

theorem orbital (ht : 0 < t) (hx : |x| < 1) :
    ∃ a b : ℝ, a ^ 2 + b ^ 2 = 1 ∧ state t 0 x = ![a^2,a*b,a*b,b^2] := by
  have hl : 0 < (1+x)/2 := by linarith [(abs_lt.mp hx).1]
  have hr : 0 < (1-x)/2 := by linarith [(abs_lt.mp hx).2]
  let a := √((1+x)/2)
  let b := √((1-x)/2)
  have ha : a ^ 2 = (1+x)/2 := Real.sq_sqrt hl.le
  have hb : b ^ 2 = (1-x)/2 := Real.sq_sqrt hr.le
  have he : dimerS x 1 = 2 * a * b := by
    have hp : 0 < a := Real.sqrt_pos.mpr hl
    have hq : 0 < b := Real.sqrt_pos.mpr hr
    rw [dimerS,Real.sqrt_eq_iff_eq_sq (dimerS_pos ⟨hx,le_rfl⟩).le (by positivity),
      mul_pow,mul_pow,ha,hb]
    ring
  refine ⟨a,b,by rw [ha,hb]; ring,?_⟩
  rw [state,(free_root ht hx).1,(free_root ht hx).2,dimerTrial,he,ha,hb]
  funext i
  fin_cases i <;> norm_num <;> ring

theorem reference (ht : 0 < t) (hx : |x| < 1) :
    fit t 0 x = -2 * t * x / √(1 - x ^ 2) ∧
    qf (hubD t 0) (state t 0 x) = -2 * t * √(1 - x ^ 2) ∧
    qf (hubD 0 1) (state t 0 x) = (1 + x ^ 2) / 2 := by
  have hh := (support_iff ht le_rfl hx _).mpr rfl
  rw [(free_root ht hx).2,(inverse ht le_rfl hx _)] at hh
  refine ⟨hh.symm.trans (free_field ht hx),?_,?_⟩
  · have he := (dimerTrial_spec t 0 (physical ht le_rfl hx)).2.2
    rw [state,he,(free_root ht hx).1,(free_root ht hx).2,dimerS]
    norm_num

  rw [(components ht le_rfl hx).2,double,(free_root ht hx).1,one_mul]

end

end DFT.Lattice.Bridge.DimerLimit
