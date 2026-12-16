/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Fractional.Transfer

/-!
# The competing costs of transfer and double occupation

Starting at the largest allowed charge H of the lower site,
one unit of excess above the threshold can be relieved either
by forming a pair or by transferring charge to the upper site.

## Main results

* `surface_le` proves the sharp lower bound for all distributions.
* `pay_pairs` and `pay_bias` determine the two competing minima.
-/

namespace DFT.Lattice.Bridge.Fractional

noncomputable section
open Real

variable {t U θ ν : ℝ}

variable {x y z a b Δ : ℝ}

def baseline (n : ℝ) := max (n - 2) 0
def threshold (n : ℝ) := max 1 (n - 1)
def excess (n z : ℝ) := least z + least (n-z) - baseline n
def surface (U Δ n H : ℝ) :=
  Δ * (n - 2 * H) + U * baseline n + min U (2 * Δ) * max (H - threshold n) 0

lemma threshold_eq (n : ℝ) : threshold n = 1 + baseline n := by
  rcases le_total n 2 with h|h
  · rw [threshold,baseline,max_eq_left (by linarith : n-1 ≤ 1),
      max_eq_right (by linarith : n-2 ≤ 0),add_zero]
  rw [threshold,baseline,max_eq_right (by linarith : 1 ≤ n-1),
    max_eq_left (by linarith : 0 ≤ n-2)]
  ring

lemma extra (ν z : ℝ) : 0 ≤ excess ν z ∧ z - threshold ν ≤ excess ν z := by
  rw [threshold_eq,excess]
  have hl : z - 1 ≤ least z := le_max_left _ _
  have hr : ν-z-1 ≤ least (ν-z) := le_max_left _ _
  have ha : 0 ≤ least z := le_max_right _ _
  have hb : 0 ≤ least (ν-z) := le_max_right _ _
  exact ⟨sub_nonneg.mpr (max_le (by linarith) (by linarith)),by linarith⟩

lemma high_charge (hz : ν / 2 ≤ z) :
    excess ν z = max (z - threshold ν) 0 := by
  rw [excess,threshold_eq]
  rcases le_total ν 2 with h|h
  · rw [baseline,max_eq_right (by linarith : ν-2 ≤ 0),least,least,
      max_eq_right (by linarith : ν-z-1 ≤ 0)]
    simp
  rw [baseline,max_eq_left (by linarith : 0 ≤ ν-2),least,least,
    max_eq_left (by linarith : 0 ≤ z-1)]
  rcases le_total z (ν-1) with he|he
  · rw [max_eq_left (by linarith : 0 ≤ ν-z-1),
      max_eq_right (by linarith : z-(1+(ν-2)) ≤ 0)]
    ring
  rw [max_eq_right (by linarith : ν-z-1 ≤ 0),
    max_eq_left (by linarith : 0 ≤ z-(1+(ν-2)))]
  ring

variable {H : ℝ}

lemma expand (U Δ ν z H : ℝ) :
    curve U Δ ν z = Δ * (ν - 2 * H) + U * baseline ν +
      (2 * Δ * (H-z) + U * excess ν z) := by
  unfold curve excess
  ring

theorem surface_le (hu : 0 ≤ U) (hd : 0 ≤ Δ) (ν : ℝ) (hz : z ≤ H) :
    surface U Δ ν H ≤ curve U Δ ν z := by
  rw [surface,expand U Δ ν z H]
  obtain ⟨hl,hr⟩ := extra ν z
  have he : max (H - threshold ν) 0 ≤ H-z + excess ν z :=
    max_le (by linarith) (by linarith)
  apply add_le_add le_rfl
  refine (mul_le_mul_of_nonneg_left he (le_min hu (by positivity))).trans ?_
  rw [mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (min_le_right _ _) (sub_nonneg.mpr hz))
    (mul_le_mul_of_nonneg_right (min_le_left _ _) hl)

theorem pay_pairs (hc : U ≤ 2 * Δ) (hh : ν / 2 ≤ H) :
    curve U Δ ν H = surface U Δ ν H := by
  rw [expand U Δ ν H H,surface,min_eq_left hc,high_charge hh]
  ring

lemma threshold_ge (ν : ℝ) : ν / 2 ≤ threshold ν := by
  unfold threshold
  linarith [le_max_left (1 : ℝ) (ν-1),le_max_right (1 : ℝ) (ν-1)]

theorem pay_bias (hc : 2 * Δ ≤ U) (hh : ν / 2 ≤ H) :
    curve U Δ ν (min H (threshold ν)) = surface U Δ ν H := by
  rw [expand U Δ ν _ H,surface,min_eq_right hc,high_charge (le_min hh (threshold_ge ν)),
    max_eq_right (sub_nonpos.mpr (min_le_right _ _))]
  rcases le_total H (threshold ν) with h|h
  · rw [min_eq_left h,max_eq_right (sub_nonpos.mpr h)]
    ring
  rw [min_eq_right h,max_eq_left (sub_nonneg.mpr h)]
  ring

end

end DFT.Lattice.Bridge.Fractional
