/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Staggered.Mixture

/-!
# The four amplitudes of an endpoint ground vector

The even-even and odd-odd tables depend on the vacuum and
opposite-spin amplitudes. Both mixed tables depend on just
two single-particle amplitudes.

## Main results

* `tables` gives all four local parity blocks in the kernel.
-/

namespace DFT.Lattice.Bridge.Staggered

noncomputable section
open Matrix QM.ManyBody PairedSites Onsite
open scoped ComplexOrder

variable {Ψ : Fock 4}

theorem tables (h : shifted 1 *ᵥ Ψ.ofLp = 0) :
    let e := Ψ.ofLp ∅
    let k := Ψ.ofLp {0,3}
    let u := Ψ.ofLp {0}
    let v := Ψ.ofLp {1}
    evenEven Ψ = ⟨e,k-e,k+e,-e⟩ ∧ oddOdd Ψ = ⟨0,k,-k,0⟩ ∧
      evenOdd Ψ = ⟨u,v,u,v⟩ ∧ oddEven Ψ = ⟨u,v,-u,-v⟩ := by
  have he : energy 1 Ψ.ofLp = 0 := by
    apply Complex.ofReal_injective
    rw [← form,h,dotProduct_zero,Complex.ofReal_zero]
  unfold energy at he
  rw [add_eq_zero_iff_of_nonneg (add_nonneg (even_nonneg le_rfl _) (odd_nonneg le_rfl _ _ _ _))
    (odd_nonneg le_rfl _ _ _ _), add_eq_zero_iff_of_nonneg (even_nonneg le_rfl _)
    (odd_nonneg le_rfl _ _ _ _)] at he
  obtain ⟨⟨ha,hb⟩,hc⟩ := he
  norm_num [evenForm] at ha
  norm_num [oddForm] at hb hc
  simp (disch := positivity) only [add_eq_zero_iff_of_nonneg,mul_eq_zero,
    sq_eq_zero_iff,norm_eq_zero,sub_eq_zero,(show (2 : ℝ) ≠ 0 by norm_num),false_or] at ha hb hc
  obtain ⟨⟨⟨⟨hf,hd⟩,hs⟩,hm⟩,hl,hr⟩ := ha
  obtain ⟨⟨hu,hu'⟩,hu'',_⟩ := hb
  obtain ⟨⟨hv,hv'⟩,hv'',_⟩ := hc
  dsimp only [evenEven,oddOdd,evenOdd,oddEven]
  refine ⟨?_,?_,?_,?_⟩ <;> congr 1
  all_goals first
    | linear_combination (hs+hd+hf-hm)/2
    | linear_combination (hs-hd-hf-hm)/2
    | linear_combination hf
    | linear_combination hm
    | linear_combination hu-hu''
    | linear_combination hv-hv''
    | linear_combination hu'+hu''-hu
    | linear_combination hv'+hv''-hv

end

end DFT.Lattice.Bridge.Staggered
