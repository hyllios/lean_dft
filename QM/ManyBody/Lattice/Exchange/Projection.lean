/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Lattice.Exchange.Sector

/-!
# Orthogonal decomposition by the presence of doublons

Project in the configuration basis. In the complementary space
each basis state has a positive integer interaction cost.

## Main results

* `decompose` splits a half-filled vector into spin and charge parts.
* `Charged.gap` bounds the interaction form on the charge part.
-/

namespace QM.ManyBody.Exchange

noncomputable section
open Matrix Finset
open scoped InnerProductSpace

variable {M : ℕ}

def Charged (q : State M) : Prop := ∀ s, pairs s = 0 → q s = 0

variable {q p : State M} {t : Bonds M}

theorem decompose (h : p ∈ Half M) :
    ∃ a b : State M, Single a ∧ Charged b ∧ ⟪a,b⟫_ℂ = 0 ∧ p = a+b := by
  let a : State M := WithLp.toLp 2 fun s => if pairs s = 0 then p s else 0
  have ha : a ∈ Half M := by
    apply mem_numSector_iff.mpr
    intro s hs
    exact mem_numSector_iff.mp h s fun hz => hs (by simp [a,hz])
  refine ⟨a,p-a,single_of_support ha ?_,?_,?_,by abel⟩
  · intro s hs
    by_contra hn
    exact hs (by simp [a,hn])
  · intro s hs
    simp [a,hs]
  · rw [PiLp.inner_apply]
    refine sum_eq_zero fun s _ => ?_
    by_cases hz : pairs s = 0 <;> simp [a,hz]

lemma charged_hop (hp : Single p) (h0 : ∀ i, t i i = 0) :
    Charged (toFockCLM (kinetic t) p) := by
  intro s hs
  have he := pairs_apply (toFockCLM (kinetic t) p) s
  rw [cost_one hp h0,hs,Nat.cast_zero,zero_mul] at he
  exact he

lemma Charged.add {b : State M} (hq : Charged q) (hb : Charged b) :
    Charged (q+b) := by
  intro s hs
  simp [hq s hs,hb s hs]

lemma Charged.smul (hq : Charged q) (c : ℝ) : Charged (c • q) := by
  intro s hs
  simp [hq s hs]

theorem Charged.gap (hq : Charged q) : ‖q‖^2 ≤ (⟪q,toFockCLM doublons q⟫_ℂ).re := by
  rw [← inner_self_re_eq_norm_sq,PiLp.inner_apply,PiLp.inner_apply,
    Complex.re_sum,Complex.re_sum]
  refine sum_le_sum fun s _ => ?_
  rw [pairs_apply]
  by_cases hn : pairs s = 0
  · simp [hq s hn]
  have hp : (1 : ℝ) ≤ pairs s := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  rw [← smul_eq_mul,inner_smul_right,inner_self_eq_norm_sq_to_K]
  simpa [sq] using le_mul_of_one_le_left (sq_nonneg ‖q s‖) hp

end

end QM.ManyBody.Exchange
