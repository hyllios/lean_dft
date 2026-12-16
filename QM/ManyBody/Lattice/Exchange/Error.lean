/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Lattice.Exchange.Energy

/-!
# Fourth-order error of the antiferromagnetic spin approximation

A single operator norm controls both sides of the error estimate.
The constant depends on cluster size through the hopping norm.

## Main results

* `error_bound` gives a two-sided estimate with explicit constant.
-/

namespace QM.ManyBody.Exchange

noncomputable section
open Matrix Finset
open scoped InnerProductSpace

variable {M : ℕ}

lemma scalar_error {K U B E : ℝ} (hp : 0 < U) (hu : 2 * K ≤ U)
    (hb : 0 ≤ B) (hm : B ≤ K ^ 2)
    (hl : -B / U - K ^ 2 * B / (U ^ 2 * (U - K)) ≤ E) (hh : E ≤ -(B / U) / (1 + B / U ^ 2)) :
    |E+B/U| ≤ 2*K^4/U^3 := by
  have hd : 0 < U-K := by linarith
  rw [abs_le]
  constructor
  · have he : K^2*B/(U^2*(U-K)) ≤ 2*K^4/U^3 := by
      calc
        _ ≤ K^2*K^2/(U^2*(U/2)) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hm (sq_nonneg K))
            (by positivity) (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg U))
        _ = _ := by ring
    rw [neg_div] at hl
    linarith
  · have hq : B^2 ≤ K^4 := by
      rw [show K^4 = (K^2)^2 by ring]
      exact pow_le_pow_left₀ hb hm 2
    have hr : -(B/U)/(1+B/U^2)+B/U = B^2/(U*(U^2+B)) := by
      have hn : 0 < U^2+B := by positivity
      have ha : 1+B/U^2 = (U^2+B)/U^2 := by field_simp
      rw [ha]
      field_simp
      ring
    calc
      _ ≤ -(B/U)/(1+B/U^2)+B/U := by linarith
      _ = _ := hr
      _ ≤ 2*K^4/U^3 := by
        apply div_le_div₀ (by positivity) (by linarith [show 0 ≤ K^4 by positivity])
          (by positivity)
        nlinarith [mul_nonneg hp.le hb]

theorem error_bound {t : Bonds M} {A : Finset (Fin M)} {U B E : ℝ}
    (ht : t.IsSymm) (ha : Crosses t A) (hp : 0 < U) (hu : 2 * scale t ≤ U)
    (hb : Maximum t B) (hg : IsGroundEnergyOn (hubbardHam t (fun _ => U)) (Half M) E) :
    |E+B/U| ≤ 2*(scale t)^4/U^3 := by
  have hh := energy_bounds ht ha (by linarith : scale t < U) hb hg
  exact scalar_error hp hu hb.bounds.1 hb.bounds.2 hh.1 hh.2

end

end QM.ManyBody.Exchange
