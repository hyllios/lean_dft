/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Coupling.Decrease
import DFT.Lattice.Bridge.DimerLimit.Edge

/-!
# Energy bounds at the smallest possible pair number

Keep the prescribed density and move the trial coordinate
down to the absolute imbalance. This gives a finite hopping
contribution even at the edge for asymmetric densities.

## Main results

* `edge_trial` bounds the energy without singular trial states.
* `estimate` controls the pair excess and scalar root.
-/

namespace DFT.Lattice.Bridge.Coupling

noncomputable section
open Matrix Real Filter Topology HubbardDimer DimerLimit
open DFT.Lattice.HK DFT.Lattice.KohnSham DFT.Lattice.Spin DFT.Lattice.TDDFT QM.Finite

variable {t U x r s z v : ℝ}

lemma search_value (ht : 0 < t) (hu : 0 ≤ U) (hx : |x| < 1) :
    search t U x = U * pair t U x - 2 * t * dimerS x (zFit t U x) := by
  obtain ⟨hr,he⟩ := spec ht hu hx
  have hh := (ground ht hu hr).2.2.2
  rw [he] at hh
  have hk := kinetic ht hu hr
  rw [he] at hk
  rw [hh,zFit,hk,pair]
  ring

lemma trial_bound (t : ℝ) (hu : 0 ≤ U) (hz : z ∈ Set.Ioc |x| 1) :
    search t U x ≤ U / 2 * (z + |x|) - 2 * t * dimerS x z := by
  obtain ⟨hn,hp,hq⟩ := dimerTrial_spec t U hz
  have hh := lieb_le_qf (hubD_isSymm t U) occD hn
  rw [hp,hq] at hh
  have he : x ^ 2 / z ≤ |x| := by
    rw [div_le_iff₀ ((abs_nonneg x).trans_lt hz.1)]
    nlinarith [sq_abs x,mul_le_mul_of_nonneg_left hz.1.le (abs_nonneg x)]
  exact hh.trans (sub_le_sub (mul_le_mul_of_nonneg_left (add_le_add le_rfl he)
    (by positivity)) le_rfl)

theorem edge_trial (t : ℝ) (hu : 0 ≤ U) (hx : |x| < 1) :
    search t U x ≤ U * |x| - 2 * t * dimerS x |x| := by
  have hc : Continuous (fun z => U / 2 * (z + |x|) - 2 * t * dimerS x z) := by
    unfold dimerS
    fun_prop
  rw [show U * |x| = U / 2 * (|x| + |x|) by ring]
  apply ge_of_tendsto (hc.continuousWithinAt (x := |x|) (s := Set.Ioi |x|))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hx)]
    with z hl hr
  exact trial_bound t hu ⟨hl,le_of_lt hr⟩

lemma root_physical (ht : 0 < t) (hu : 0 ≤ U) (hx : |x| < 1) :
    zFit t U x ∈ Set.Ioc |x| 1 := by
  obtain ⟨hr,he⟩ := spec ht hu hx
  have hh := physical ht hu hr
  rwa [he] at hh

lemma distance (ht : 0 < t) (hu : 0 ≤ U) (hx : |x| < 1) :
    (zFit t U x - |x|) ^ 2 = 2 * zFit t U x * (pair t U x - |x|) := by
  have hz : 0 < zFit t U x := (abs_nonneg x).trans_lt (root_physical ht hu hx).1
  have hh : pair t U x = (zFit t U x + x ^ 2 / zFit t U x) / 2 :=
    (pair_coordinates ht hu hx).2.2
  rw [hh]
  field_simp
  nlinarith [sq_abs x]

theorem estimate (ht : 0 < t) (hu : 0 < U) (hx : |x| < 1) :
    0 ≤ pair t U x - |x| ∧ pair t U x - |x| ≤ 2 * t / U ∧
    (zFit t U x - |x|) ^ 2 ≤ 4 * t / U := by
  have hd := distance ht hu.le hx
  have hz := root_physical ht hu.le hx
  have hp := (abs_nonneg x).trans_lt hz.1
  have hh : 0 ≤ pair t U x - |x| := nonneg_of_mul_nonneg_right
    (hd ▸ sq_nonneg (zFit t U x - |x|) : 0 ≤ 2 * zFit t U x * (pair t U x - |x|))
    (by positivity)
  have he := edge_trial t hu.le hx
  rw [search_value ht hu.le hx] at he
  have hs : dimerS x (zFit t U x) ≤ 1 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨zero_le_one,by nlinarith [sq_nonneg (1 - zFit t U x),sq_nonneg x]⟩
  have ha : pair t U x - |x| ≤ 2 * t / U := by
    rw [le_div_iff₀ hu]
    nlinarith [show 0 ≤ dimerS x |x| from Real.sqrt_nonneg _]
  refine ⟨hh,ha,?_⟩
  rw [hd,show 4 * t / U = 2 * (2 * t / U) by ring]
  nlinarith [mul_le_mul_of_nonneg_right hz.2 hh]

end

end DFT.Lattice.Bridge.Coupling
