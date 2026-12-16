/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Lattice.Exchange.Maximum

/-!
# Hubbard ground energy and the exchange approximation

For U above the norm of hopping, bracket the half-filled ground
energy around the antiferromagnetic energy. No connectivity or
spin nondegeneracy is required.

## Main results

* `trial` computes the energy and norm of the spin state with its virtual hop.
* `energy_bounds` bounds the energy on both sides for an arbitrary finite cluster.
-/

namespace QM.ManyBody.Exchange

noncomputable section
open Matrix Finset
open scoped InnerProductSpace

variable {M : ℕ}

variable {t : Bonds M} {A : Finset (Fin M)} {U B E : ℝ}

theorem trial (ht : t.IsSymm) (ha : Crosses t A) (hu : 0 < U) (hb : Maximum t B) :
    ∃ x ∈ Half M, energy t U x = -(B/U) ∧ ‖x‖^2 = 1+B/U^2 := by
  obtain ⟨p,hp,hn,hv⟩ := hb.1
  refine ⟨p-U⁻¹ • hop t p,(Half M).sub_mem hp.half
    ((Half M).smul_of_tower_mem U⁻¹ (preserves t hp.half)),?_,?_⟩
  · have hh := centered hp ht ha hu 0
    simpa [hv,sub_eq_add_neg] using hh
  · rw [norm_sub_sq_real,hn,real_inner_smul_right,real_part,first_order hp hp ha.loopless,
      Complex.zero_re,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hu),mul_pow,hv]
    ring

theorem energy_bounds (ht : t.IsSymm) (ha : Crosses t A) (hu : scale t < U)
    (hb : Maximum t B) (hg : IsGroundEnergyOn (hubbardHam t (fun _ => U)) (Half M) E) :
    -B/U-(scale t)^2*B/(U^2*(U-scale t)) ≤ E ∧
    E ≤ -(B/U)/(1+B/U^2) := by
  have hp : 0 < U := (show 0 ≤ scale t from norm_nonneg _).trans_lt hu
  have hB := hb.bounds.1
  constructor
  · obtain ⟨x,hx,hn,he⟩ := hg.2
    have hh := lower ht ha hu hB hb.homogeneous x hx
    have hv : energy t U x = E*‖x‖^2 := by
      rw [energy,he,inner_smul_right,Complex.re_ofReal_mul,inner_self_re_eq_norm_sq]
    rw [hv] at hh
    have hd := le_of_mul_le_mul_right hh (sq_pos_of_pos (norm_pos_iff.mpr hn))
    unfold factor at hd
    exact le_trans (by apply le_of_eq; ring) hd
  · obtain ⟨x,hx,he,hn⟩ := trial ht ha hp hb
    have hh : E*‖x‖^2 ≤ energy t U x := hg.1 x hx
    rwa [hn,he,← le_div_iff₀ (by positivity)] at hh

end

end QM.ManyBody.Exchange
