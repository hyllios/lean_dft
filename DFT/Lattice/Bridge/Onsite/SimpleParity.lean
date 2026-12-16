/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Onsite.Parity
import DFT.Lattice.Bridge.PairingStability

/-!
# Simple ground states of parity-preserving Hamiltonians

The one-dimensional ground space carries a sign under parity.
No assumption on the interaction is needed.

## Main results

* `simple_vacuum` matches the local charges and onsite pair data.
-/

namespace DFT.Lattice.Bridge.Onsite

noncomputable section
open Matrix QM.ManyBody PairedSites

lemma parity_squared : parity * parity = 1 := by
  rw [parity,diagonal_mul_diagonal]
  have he (s : Config) : (-1 : ℂ)^s.card * (-1)^s.card = 1 := by
    rw [← mul_pow,neg_mul_neg,one_mul,one_pow]
  simp [he]

theorem simple_vacuum {H : FockOp 4} {e : ℝ} {Ψ : Fock 4}
    (hc : H * parity = parity * H) (h : SimpleBottom H e Ψ) :
    ∃ (Φ : Fock 4) (U : Doubled), IsBogoliubovVacuum Φ U ∧ Matches Φ Ψ := by
  obtain ⟨hu,hx,_,hs⟩ := h
  obtain ⟨z,hz⟩ := hs (parity *ᵥ Ψ.ofLp) (by
    rw [mulVec_mulVec,hc,← mulVec_mulVec,hx,mulVec_smul])
  have hn : Ψ.ofLp ≠ 0 := by
    intro he
    have hu' : Ψ = 0 := (WithLp.ofLp_injective 2) he
    simp [hu'] at hu
  have he : z * z = 1 := by
    apply smul_left_injective ℂ hn
    change (z*z) • Ψ.ofLp = (1 : ℂ) • Ψ.ofLp
    rw [mul_smul,← hz,← mulVec_smul,← hz,mulVec_mulVec,parity_squared,one_mulVec,one_smul]
  apply parity_vacuum hu
  rcases mul_eq_zero.mp (show (z-1)*(z+1) = 0 by linear_combination he) with h | h
  · left
    rw [hz,sub_eq_zero.mp h,one_smul]
  right
  rw [hz,eq_neg_of_add_eq_zero_left h,neg_one_smul]

end

end DFT.Lattice.Bridge.Onsite
