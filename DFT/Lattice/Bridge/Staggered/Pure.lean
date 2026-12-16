/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Staggered.Coherence
import DFT.Lattice.Bridge.Staggered.Pinning

/-!
# The exceptional pure amplitude at fixed hopping

In the open interval only a state in the odd sector can work,
and then the pair amplitude is exactly one quarter.

## Main results

* `odd_only` rules out an even ground vector throughout the interval.
* `pure_iff` characterizes all local fits by a pure state of definite parity.
-/

namespace DFT.Lattice.Bridge.Staggered

noncomputable section
open Matrix QM.ManyBody PairedSites Onsite
open scoped ComplexOrder

variable {v w e r : ℝ} {a b : ℂ} {Ψ : Fock 4}

theorem residual_endpoint : residual 0 0 (-1) 1 (-2) = shifted 1 := by
  rw [endpoint, residual,reference,drive]
  norm_num
  abel

theorem odd_only (hr : 0 < r) (hs : r < 1 / 2) (hu : ‖Ψ‖ = 1) (hd : Data Ψ r)
    (hp : (residual v w a b e).PosSemidef) (hz : residual v w a b e *ᵥ Ψ.ofLp = 0)
    (hc : parity *ᵥ Ψ.ofLp = Ψ.ofLp ∨ parity *ᵥ Ψ.ofLp = -Ψ.ofLp) :
    parity *ᵥ Ψ.ofLp = -Ψ.ofLp ∧ r = 1 / 4 := by
  have ht := pinned hr hs (pure_fit hu hd) hp
    (by rw [trace_mul_comm,pure_zero hz,trace_zero])
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := ht
  rw [residual_endpoint] at hz
  obtain ⟨he,hp',hm⟩ := constraints hu hz hd
  rcases hc with h | h
  · have hs' (s : Config) (hn : (-1 : ℂ)^s.card = -1) : Ψ.ofLp s = 0 := by
      have hh := congrFun h s
      rw [parity,mulVec_diagonal,hn] at hh
      linear_combination -hh/2
    have hu' := hs' {0} (by simp)
    have hv' := hs' {1} (by simp)
    rcases he with he | he <;> norm_num [he,hu',hv'] at hp' hm <;> linarith
  have hs' (s : Config) (hn : (-1 : ℂ)^s.card = 1) : Ψ.ofLp s = 0 := by
    have hh := congrFun h s
    rw [parity,mulVec_diagonal,hn,Pi.neg_apply] at hh
    linear_combination hh/2
  have hu' := hs' ∅ (by simp)
  have hv' := hs' {0,3} (by norm_num)
  norm_num [hu',hv'] at hp' hm
  exact ⟨h,by linarith⟩

def oddVector : Fock 4 := WithLp.toLp 2
  (Pi.single {0} (1/2) + Pi.single {2} (1/2) +
    Pi.single {0,1,2} (1/2) - Pi.single {0,2,3} (1/2))

lemma odd_unit : ‖oddVector‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [EuclideanSpace.norm_sq_eq, all_configs]
  norm_num [oddVector,Pi.single_apply,Finset.ext_iff,Fin.forall_fin_succ,norm_div]

lemma odd_parity : parity *ᵥ oddVector.ofLp = -oddVector.ofLp := by
  funext s
  rw [parity,mulVec_diagonal]
  rcases configs s with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num [oddVector,Pi.single_apply,Finset.ext_iff,Fin.forall_fin_succ]

lemma odd_zero : shifted 1 *ᵥ oddVector.ofLp = 0 := by
  apply (positive le_rfl).dotProduct_mulVec_zero_iff.mp
  rw [form]
  norm_num [oddVector,Pi.single_apply,Finset.ext_iff,Fin.forall_fin_succ,energy,evenForm,oddForm]

lemma odd_data : Data oddVector (1/4) := by
  unfold Data
  rw [charge_A _ odd_unit,charge_B _ odd_unit,pair_A,pair_B]
  norm_num [oddVector,Pi.single_apply,Finset.ext_iff,Fin.forall_fin_succ,evenEven,evenOdd,
    oddEven,Table.delta,Table.pair,Table.flip,norm_div]

theorem pure_iff (hr : 0 < r) (hs : r < 1 / 2) :
    (∃ (v w : ℝ) (a b : ℂ) (e : ℝ) (Φ : Fock 4),
      ‖Φ‖ = 1 ∧ Data Φ r ∧ (residual v w a b e).PosSemidef ∧
      residual v w a b e *ᵥ Φ.ofLp = 0 ∧
      (parity *ᵥ Φ.ofLp = Φ.ofLp ∨ parity *ᵥ Φ.ofLp = -Φ.ofLp)) ↔ r = 1 / 4 := by
  constructor
  · rintro ⟨v,w,a,b,e,Φ,hu,hd,hp,hz,hc⟩
    exact (odd_only hr hs hu hd hp hz hc).2
  rintro rfl
  refine ⟨0,0,-1,1,-2,oddVector,odd_unit,odd_data,?_,?_,.inr odd_parity⟩
  · rw [residual_endpoint]
    exact positive le_rfl
  rw [residual_endpoint]
  exact odd_zero

end

end DFT.Lattice.Bridge.Staggered
