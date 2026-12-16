/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Lattice.Exchange.Form
import QM.ManyBody.Lattice.Exchange.Projection

/-!
# Variational lower bound on a finite bipartite cluster

The cost of a charge excitation dominates the residual kinetic form
for U above the norm of hopping. Minimize the resulting scalar
quadratic polynomial in the norm of the shifted charge vector.

## Main results

* `shifted_lower` estimates the energy at fixed spin component.
* `lower` applies to every vector at half filling.
-/

namespace QM.ManyBody.Exchange

noncomputable section
open Matrix Finset
open scoped InnerProductSpace

variable {M : ℕ}

def scale (t : Bonds M) := ‖hop t‖
def factor (U K : ℝ) := 1/U + K^2/(U^2*(U-K))

lemma quadratic {K U : ℝ} (hk : 0 ≤ K) (hu : K < U) (x y : ℝ) :
    -(factor U K * y^2) ≤ -K*x^2 + U*x^2 - 2/U*(x*(K*y)) - y^2/U := by
  have hp := hk.trans_lt hu
  have hd := sub_pos.mpr hu
  have he : 0 ≤ ((U-K)*U*x-K*y)^2/(U^2*(U-K)) := by positivity
  unfold factor
  linear_combination (norm := field_simp) he
  linarith

lemma hop_bound (t : Bonds M) (x y : State M) :
    |⟪x,hop t y⟫_ℝ| ≤ ‖x‖ * (scale t * ‖y‖) :=
  (abs_real_inner_le_norm x _).trans
    (mul_le_mul_of_nonneg_left ((hop t).le_opNorm y) (norm_nonneg x))

variable {t : Bonds M} {A : Finset (Fin M)} {U B : ℝ} {p q : State M}

theorem shifted_lower (ht : t.IsSymm) (ha : Crosses t A) (hu : scale t < U)
    (hp : Single p) (hq : Charged q) :
    -(factor U (scale t) * ‖hop t p‖^2) ≤ energy t U (p+(q-U⁻¹ • hop t p)) := by
  have hk : 0 ≤ scale t := norm_nonneg _
  have hU := hk.trans_lt hu
  have hd := hq.gap
  rw [← real_part] at hd
  rw [centered hp ht ha hU]
  refine (quadratic hk hu ‖q‖ ‖hop t p‖).trans ?_
  have h1 := (abs_le.mp (hop_bound t q q)).1
  have h2 := (abs_le.mp (hop_bound t q (hop t p))).2
  change ‖q‖ ^ 2 ≤ ⟪q,cost M q⟫_ℝ at hd
  linarith only [h1,mul_le_mul_of_nonneg_left hd hU.le,
    mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2/U by positivity)]

theorem lower (ht : t.IsSymm) (ha : Crosses t A) (hu : scale t < U) (hb : 0 ≤ B)
    (hmax : ∀ a : State M, Single a → ‖hop t a‖^2 ≤ B*‖a‖^2)
    (x : State M) (hx : x ∈ Half M) :
    -(factor U (scale t)*B)*‖x‖^2 ≤ energy t U x := by
  obtain ⟨a,b,hp,hq,ho,rfl⟩ := decompose hx
  have hs := shifted_lower ht ha hu hp (hq.add ((charged_hop hp ha.loopless).smul U⁻¹))
  rw [add_sub_cancel_right] at hs
  have he : ‖a+b‖^2 = ‖a‖^2+‖b‖^2 := by
    rw [norm_add_sq_real,real_part,ho,Complex.zero_re]
    ring
  have hk : 0 ≤ scale t := norm_nonneg _
  have hf : 0 ≤ factor U (scale t) := by
    have := hk.trans_lt hu
    have := sub_pos.mpr hu
    unfold factor
    positivity
  rw [he]
  refine le_trans ?_ hs
  linarith only [mul_le_mul_of_nonneg_left (hmax a hp) hf,mul_nonneg (mul_nonneg hf hb)
    (sq_nonneg ‖b‖)]

end

end QM.ManyBody.Exchange
