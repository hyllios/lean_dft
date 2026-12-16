/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Staggered.Support

/-!
# Uniqueness of the representing local quadratic fields

The two shared ground vectors fix the coefficients even for
complex onsite pair sources and an arbitrary minimizing ensemble.

## Main results

* `pinned` identifies the potentials, pair sources and ground energy.
-/

namespace DFT.Lattice.Bridge.Staggered

noncomputable section
open Matrix QM.ManyBody PairedSites Onsite
open scoped ComplexOrder

variable {v w e r : ℝ} {a b : ℂ} {ρ : Op}

private lemma adj_ann (i : Fin 4) : (ann i)ᴴ = cre i := conjTranspose_conjTranspose _

local macro "evaluate" : tactic => `(tactic|
  (simp only [residual,reference,hop,countA,countB,pairA,pairB,add_mulVec,sub_mulVec,
     neg_mulVec,smul_mulVec,one_mulVec,← mulVec_mulVec,num_mulVec,conjTranspose_add,
     conjTranspose_mul,adj_ann,← show ∀ k : Fin 4, ann k = (cre k)ᴴ from fun _ => rfl,
     Pi.add_apply,Pi.sub_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul,ann_mulVec,cre_mulVec,
     Pi.zero_apply] at *
   norm_num [jwSign,below,Finset.filter_insert,Finset.filter_singleton,Finset.erase_insert,
     Finset.erase_insert_of_ne,bond,raw,Pi.single_apply,Finset.ext_iff,Fin.forall_fin_succ] at *))

private lemma bond_eq (h : residual v w a b e *ᵥ bond.ofLp = 0) :
    a + b = 0 ∧ 2*(v : ℂ)-2 = e ∧ 2*(w : ℂ)-2 = e := by
  have he := congrFun h ∅
  have ha := congrFun h {0,1}
  have hb := congrFun h {2,3}
  clear h
  evaluate
  refine ⟨?_,?_,?_⟩
  · linear_combination 2*he
  · linear_combination 2*ha
  · linear_combination 2*hb

private lemma product_eq (h : residual v w a b e *ᵥ (state 1).ofLp = 0) :
    a - b = e ∧ star b - star a - 2*v - 2*w + e = 0 := by
  rw [state, WithLp.ofLp_toLp,mulVec_smul] at h
  have hn : (scale 1 : ℂ) ≠ 0 := by exact_mod_cast (scale_pos 1).ne'
  have hz := (smul_eq_zero.mp h).resolve_left hn
  have he := congrFun hz ∅
  have hf := congrFun hz {0,1,2,3}
  clear h hn hz
  evaluate
  constructor
  · linear_combination he
  · linear_combination hf

theorem pinned (hr : 0 < r) (hs : r < 1 / 2) (h : Fit ρ r)
    (hp : (residual v w a b e).PosSemidef)
    (hz : (ρ * residual v w a b e).trace = 0) :
    v = 0 ∧ w = 0 ∧ a = -1 ∧ b = 1 ∧ e = -2 := by
  obtain ⟨hx,hy⟩ := shared hr hs h hp hz
  obtain ⟨hsum,hv,hw⟩ := bond_eq hy
  obtain ⟨hd,hf⟩ := product_eq hx
  have hc := congrArg star hd
  simp only [star_sub,Complex.star_def,Complex.conj_ofReal] at hc
  rw [← Complex.star_def] at hc
  have he : (e : ℂ) = -2 := by linear_combination -(hc+hf+hv+hw)/2
  refine ⟨?_,?_,?_,?_,by exact_mod_cast he⟩
  · apply Complex.ofReal_injective
    rw [Complex.ofReal_zero]
    linear_combination (hv+he)/2
  · apply Complex.ofReal_injective
    rw [Complex.ofReal_zero]
    linear_combination (hw+he)/2
  · linear_combination (hsum+hd+he)/2
  · linear_combination (hsum-hd-he)/2

end

end DFT.Lattice.Bridge.Staggered
