/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Coupling.Strong

/-!
# A hopping-sensitive correction to the atomic functional

Calibrate one bond term at equal charges. Choose its charge
dependence from the leading strong-coupling correction. This is
an approximation on two-electron dimers, extended additively to
independent copies with two electrons apiece.

## Main results

* `local_obstruction` rules out any charge-only rule across hoppings.
* `balanced` and `noninteracting` establish two exact constraints.
* `additive` treats the disjoint sum.
-/

namespace DFT.Lattice.Bridge.Coupling

noncomputable section
open Matrix Real Filter Topology HubbardDimer DimerLimit
open DFT.Lattice.HK DFT.Lattice.KohnSham DFT.Lattice.Spin DFT.Lattice.TDDFT QM.Finite

variable {t U x r s z v : ℝ}

def delta (t U : ℝ) := 2*t + E0 t U

def shape (x : ℝ) := √(1 - x ^ 2) - √(2 * |x| * (1 - |x|))

def atomic (U x : ℝ) := U * (max ((1+x)-1) 0 + max ((1-x)-1) 0)

def model (t U x : ℝ) := -2 * t * √(1 - x ^ 2) + atomic U x + delta t U * shape x

lemma local_eq (U x : ℝ) : atomic U x = U * |x| := by
  rcases le_total 0 x with h|h
  · rw [atomic,abs_of_nonneg h,max_eq_left (by linarith : 0 ≤ 1+x-1),
      max_eq_right (by linarith : 1-x-1 ≤ 0)]
    ring
  rw [atomic,abs_of_nonpos h,max_eq_right (by linarith : 1+x-1 ≤ 0),
    max_eq_left (by linarith : 0 ≤ 1-x-1)]
  ring

lemma repulsive (ht : 0 ≤ t) (hu : 0 < U) :
    4 * t < cH t U ∧ U ≤ cH t U := by
  have hh := cH_sq (t := t) (U := U)
  have hc := cH_nonneg (t := t) (U := U)
  constructor <;> nlinarith [sq_pos_of_pos hu,sq_nonneg t]

lemma delta_pos (ht : 0 < t) (hu : 0 < U) : 0 < delta t U := by
  unfold delta E0
  nlinarith [cH_sq (t := t) (U := U),cH_nonneg (t := t) (U := U)]

theorem delta_increasing (hu : 0 < U) (ht : 0 ≤ t) (hs : t < s) :
    delta t U < delta s U := by
  have hh := mul_pos (sub_pos.mpr hs) (sub_pos.mpr (repulsive ht hu).1)
  have he : cH s U ^ 2 < (cH t U + 4*(s-t)) ^ 2 := by
    nlinarith [cH_sq (t := t) (U := U),cH_sq (t := s) (U := U)]
  unfold delta E0
  nlinarith [cH_nonneg (t := t) (U := U)]

lemma at_balance (ht : 0 < t) (U : ℝ) : search t U 0 = E0 t U := by
  have hh : charges 0 = fun _ => 1 := by funext i; fin_cases i <;> simp [charges]
  rw [search,hh]
  exact lieb_hubD_symmetric ht.ne'

lemma free (ht : 0 < t) (hx : |x| < 1) :
    search t 0 x = -2 * t * √(1 - x ^ 2) := (lieb_hubD_asymmetric_KS ht hx).1

lemma local_error (ht : 0 < t) (U : ℝ) :
    search t U 0 - search t 0 0 - atomic U 0 = delta t U := by
  rw [at_balance ht,free ht (by norm_num),local_eq,delta]
  norm_num
  ring

theorem local_obstruction (hu : 0 < U) (ht : 0 < t) (hs : t < s) :
    search t U 0 - search t 0 0 < search s U 0 - search s 0 0 := by
  have hh := delta_increasing hu ht.le hs
  rw [← local_error ht,← local_error (ht.trans hs)] at hh
  linarith

theorem balanced (ht : 0 < t) (U : ℝ) : model t U 0 = search t U 0 := by
  rw [model,local_eq,at_balance ht,delta,shape]
  norm_num

theorem noninteracting (ht : 0 < t) (hx : |x| < 1) :
    model t 0 x = search t 0 x := by
  have he : cH t 0 = 4 * t := by
    nlinarith [cH_sq (t := t) (U := 0),cH_nonneg (t := t) (U := 0)]
  rw [model,free ht hx,local_eq,delta,E0,he]
  ring

def collection {I : Type*} [Fintype I] (p : I → ℝ × ℝ × ℝ) :=
  ∑ i, model (p i).1 (p i).2.1 (p i).2.2

theorem additive {I J : Type*} [Fintype I] [Fintype J] (p : I → ℝ × ℝ × ℝ)
    (q : J → ℝ × ℝ × ℝ) :
    collection (Sum.elim p q) = collection p + collection q := by
  simp [collection,Fintype.sum_sum_type]

end

end DFT.Lattice.Bridge.Coupling
