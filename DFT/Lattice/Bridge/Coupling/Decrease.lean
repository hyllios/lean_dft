/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Coupling.Integral

/-!
# Strict suppression of double occupation at fixed density

The variational inequalities give weak monotonicity. At a fixed
imbalance the double occupation fixes the scalar root uniquely.
The stationary equation then recovers the interaction itself.

## Main results

* `strict_pair` shows strict decrease on the whole repulsive half-line.
-/

namespace DFT.Lattice.Bridge.Coupling

noncomputable section
open Matrix Real Filter Topology HubbardDimer DimerLimit
open DFT.Lattice.HK DFT.Lattice.KohnSham DFT.Lattice.Spin DFT.Lattice.TDDFT QM.Finite

variable {t U x r s z v : ℝ}

variable {V : ℝ}

lemma trial (ht : 0 < t) (hu : 0 ≤ U) (hx : |x| < 1) (V : ℝ) :
    search t V x ≤ search t U x + (V - U) * pair t U x := by
  obtain ⟨_,hn,hp,_⟩ := fixed ht hu hx
  have hh := lieb_le_qf (hubD_isSymm t V) occD hn
  rw [hp] at hh
  refine hh.trans (le_of_eq ?_)
  rw [← (expectation ht hu hx).1,wave,evaluate ht hu (spec ht hu hx).1,
    evaluate ht hu (spec ht hu hx).1,pair]
  ring

lemma pair_mono (ht : 0 < t) (hx : |x| < 1) :
    AntitoneOn (fun U => pair t U x) (Set.Ici 0) := by
  intro U hu V hv h
  rcases h.eq_or_lt with rfl|he
  · exact le_rfl
  change pair t V x ≤ pair t U x
  apply le_of_mul_le_mul_left _ (sub_pos.mpr he)
  linarith [trial ht hu hx V,trial ht hv hx U]

lemma pair_coordinates (ht : 0 < t) (hu : 0 ≤ U) (hx : |x| < 1) :
    let z := root t U (ratio t U x)
    |x| < z ∧ dimerSlope U x z = 2 * t * (1-z) ∧
      pair t U x = (z + x ^ 2 / z) / 2 := by
  obtain ⟨hr,he⟩ := spec ht hu hx
  have hz := (physical ht hu hr).1
  have hs := stationary ht hu hr
  rw [he] at hz hs
  refine ⟨hz,hs,?_⟩
  have hp := (range_root ht hu hr).1
  rw [charge] at he
  rw [pair,double]
  field_simp
  nlinarith [congrArg (fun y : ℝ => y ^ 2) he]

lemma pair_injective (ht : 0 < t) (hu : 0 ≤ U) (hv : 0 ≤ V) (hx : |x| < 1)
    (he : pair t U x = pair t V x) : U = V := by
  let a := root t U (ratio t U x)
  let b := root t V (ratio t V x)
  obtain ⟨ha,hs,hp⟩ := pair_coordinates ht hu hx
  obtain ⟨hb,hr,hq⟩ := pair_coordinates ht hv hx
  have ha0 : 0 < a := (abs_nonneg x).trans_lt ha
  have hb0 : 0 < b := (abs_nonneg x).trans_lt hb
  have hh : (a + x ^ 2 / a) / 2 = (b + x ^ 2 / b) / 2 := hp.symm.trans (he.trans hq)
  field_simp at hh
  have hz : a = b := by
    have hc : x ^ 2 < a * b := by
      rw [← sq_abs x,sq]
      exact (mul_le_mul_of_nonneg_right ha.le (abs_nonneg x)).trans_lt
        (mul_lt_mul_of_pos_left hb ha0)
    apply mul_right_cancel₀ (sub_ne_zero.mpr hc.ne')
    linarith
  change dimerSlope U x a = 2 * t * (1-a) at hs
  change dimerSlope V x b = 2 * t * (1-b) at hr
  rw [← hz] at hr
  have ha' : |x| < a := ha
  have hm : 0 < 1 - x ^ 2 / a ^ 2 := by
    rw [sub_pos,div_lt_one (sq_pos_of_pos ha0)]
    nlinarith [sq_abs x,abs_nonneg x]
  have hw : 0 < dimerS x a := Real.sqrt_pos.mpr (dimerS_pos
    ⟨ha',(range_root ht hu (spec ht hu hx).1).2⟩)
  have heq := hs.trans hr.symm
  unfold dimerSlope at heq
  have hi := mul_right_cancel₀ hm.ne' (mul_right_cancel₀ hw.ne' heq)
  linarith

theorem strict_pair (ht : 0 < t) (hx : |x| < 1) :
    StrictAntiOn (fun U => pair t U x) (Set.Ici 0) := by
  intro U hu V hv h
  exact lt_of_le_of_ne (pair_mono ht hx hu hv h.le)
    (fun he => h.ne (pair_injective ht hu hv hx he.symm))

end

end DFT.Lattice.Bridge.Coupling
