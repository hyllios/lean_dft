/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Lattice.Exchange.Elimination
import QM.ManyBody.Lattice.Exchange.Cost

/-!
# Completing the square around the virtual hopping state

Separate out the energy of the singly occupied component after the
first virtual hop. The cubic term cancels, leaving only a quadratic
form and a residual linear term on the charge component.

## Main results

* `cross_term` expands the form around a singly occupied state.
* `centered` gives the exact shifted identity for the error analysis.
-/

namespace QM.ManyBody.Exchange

noncomputable section
open Matrix Finset
open scoped InnerProductSpace

variable {M : ℕ}

abbrev hop (t : Bonds M) := toFockCLM (kinetic t)
abbrev cost (M : ℕ) := toFockCLM (doublons : Op M)

def energy (t : Bonds M) (U : ℝ) (x : State M) :=
  (⟪x,toFockCLM (hubbardHam t (fun _ => U)) x⟫_ℂ).re

variable {p : State M} {t : Bonds M} {A : Finset (Fin M)} {U : ℝ}

lemma real_part (x y : State M) : ⟪x,y⟫_ℝ = (⟪x,y⟫_ℂ).re := by
  simp [PiLp.inner_apply,Complex.re_sum,real_inner_eq_re_inner ℂ]

lemma symmetric {T : Op M} (h : T.IsHermitian) (x y : State M) :
    ⟪x,toFockCLM T y⟫_ℝ = ⟪y,toFockCLM T x⟫_ℝ := by
  rw [real_part,inner_toFockCLM_conjTranspose,h.eq,
    ← real_part,real_inner_comm]

lemma expand (t : Bonds M) (U : ℝ) (x : State M) :
    energy t U x = ⟪x,hop t x⟫_ℝ + U*⟪x,cost M x⟫_ℝ := by
  rw [energy,split,map_add,map_smul,_root_.add_apply,_root_.smul_apply,inner_add_right,
    inner_smul_right,Complex.add_re,Complex.re_ofReal_mul,real_part,
    real_part]

theorem cross_term (hp : Single p) (ht : t.IsSymm) (h0 : ∀ i, t i i = 0)
    (U : ℝ) (b : State M) :
    energy t U (p+b) = 2*⟪b,hop t p⟫_ℝ + ⟪b,hop t b⟫_ℝ + U*⟪b,cost M b⟫_ℝ := by
  have he : ⟪p,hop t p⟫_ℝ = 0 := by
    rw [real_part,first_order hp hp h0,Complex.zero_re]
  rw [expand,map_add,map_add,cost_zero hp,zero_add,inner_add_left,inner_add_left,
    inner_add_right,inner_add_right,he,symmetric (kinetic_hermitian ht) p b,
    symmetric doublons_hermitian p b,cost_zero hp,inner_zero_right]
  ring

lemma shifted_form {T : Op M} (h : T.IsHermitian) (b w : State M) (u : ℝ) :
    ⟪b-u • w,toFockCLM T (b-u • w)⟫_ℝ =
      ⟪b,toFockCLM T b⟫_ℝ - 2*u*⟪b,toFockCLM T w⟫_ℝ + u^2*⟪w,toFockCLM T w⟫_ℝ := by
  have hm : toFockCLM T (u • w) = u • toFockCLM T w :=
    (toFockCLM T).restrictScalars ℝ |>.map_smul u w
  rw [map_sub,hm,inner_sub_left,inner_sub_right,inner_sub_right,
    real_inner_smul_left,real_inner_smul_right,real_inner_smul_left,real_inner_smul_right,
    symmetric h w b]
  ring

theorem centered (hp : Single p) (ht : t.IsSymm) (ha : Crosses t A)
    (hu : 0 < U) (b : State M) :
    energy t U (p+(b-U⁻¹ • hop t p)) =
      ⟪b,hop t b⟫_ℝ + U*⟪b,cost M b⟫_ℝ - 2/U*⟪b,hop t (hop t p)⟫_ℝ - ‖hop t p‖^2/U := by
  have h3 : ⟪hop t p,hop t (hop t p)⟫_ℝ = 0 := by
    rw [real_part,third_order hp hp ht ha,Complex.zero_re]
  rw [cross_term hp ht ha.loopless,shifted_form (kinetic_hermitian ht),
    shifted_form doublons_hermitian,h3,cost_one hp ha.loopless,inner_sub_left,
    real_inner_smul_left,real_inner_self_eq_norm_sq]
  field_simp
  ring

end

end QM.ManyBody.Exchange
