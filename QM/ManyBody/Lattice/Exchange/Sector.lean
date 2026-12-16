/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Lattice.Exchange.Cost

/-!
# Single occupation and the half-filled sector

Single occupation fixes the total particle count. Conversely a
half-filled configuration with no doublon has no vacant site.
We express this directly in the occupation-number basis.

## Main results

* `Single.half` embeds the spin states at half filling.
* `preserves` keeps hopping in that sector.
* `single_of_support` recognizes the spin sector in coordinates.
-/

namespace QM.ManyBody.Exchange

noncomputable section
open Matrix Finset
open scoped InnerProductSpace

variable {M : ℕ}

abbrev Half (M : ℕ) := numSector (M+M) M
abbrev Config (M : ℕ) := Finset (Fin (M+M))
def pairs (s : Config M) := (upPart s ∩ dnPart s).card

lemma total : (numTot : Op M) = ∑ i : Fin M, charge i := by
  rw [numTot_eq_numUp_add_numDn,numUp,numDn,← Finset.sum_add_distrib]
  rfl

theorem Single.half {p : State M} (hp : Single p) : p ∈ Half M := by
  apply Module.End.mem_eigenspace_iff.mpr
  change act p numTot = (M : ℂ) • p
  unfold Single at hp
  rw [total,map_sum]
  simp only [act_eq,hp,Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.cast_smul_eq_nsmul]

theorem preserves (t : Bonds M) {p : State M} (hp : p ∈ Half M) :
    toFockCLM (kinetic t) p ∈ Half M := by
  have hc : Commute (kinetic t) numTot := by
    have hh := (hubbardHam_commute_numUp t (fun _ => 0)).add_right
      (hubbardHam_commute_numDn t (fun _ => 0))
    rw [numTot_eq_numUp_add_numDn]
    simpa only [split, Complex.ofReal_zero,zero_smul,add_zero] using hh
  have he : toFockCLM numTot p = (M : ℂ) • p := Module.End.mem_eigenspace_iff.mp hp
  apply Module.End.mem_eigenspace_iff.mpr
  change toFockCLM numTot _ = (M : ℂ) • _
  rw [← apply_prod,← hc.eq,apply_prod,he,map_smul]

lemma pairs_apply (p : State M) (s : Config M) :
    toFockCLM doublons p s = (pairs s : ℂ) * p s := by
  change (doublons *ᵥ p.ofLp) s = _
  rw [doublons,Matrix.sum_mulVec,Finset.sum_apply]
  have he : ∀ i : Fin M, ((num (upM i)*num (dnM i)) *ᵥ p.ofLp) s =
      (if i ∈ upPart s ∩ dnPart s then (1 : ℂ) else 0)*p s := by
    intro i
    rw [← Matrix.mulVec_mulVec,num_mulVec,num_mulVec]
    by_cases hu : upM i ∈ s <;> by_cases hd : dnM i ∈ s <;> simp [upPart,dnPart,hu,hd]
  simp_rw [he,← Finset.sum_mul]
  rw [Finset.sum_boole,Finset.filter_mem_eq_inter,Finset.univ_inter,pairs]

lemma complementary {s : Config M} (hc : s.card = M) (hz : pairs s = 0) (i : Fin M) :
    upM i ∈ s ↔ dnM i ∉ s := by
  have he := card_spinConf (upPart s) (dnPart s)
  rw [spinConf_parts,hc] at he
  have hu : upPart s ∪ dnPart s = univ := by
    apply eq_univ_of_card
    rw [Fintype.card_fin]
    have h := Finset.card_union_add_card_inter (upPart s) (dnPart s)
    unfold pairs at hz
    omega
  have h1 : i ∈ upPart s ∪ dnPart s := by rw [hu]; simp
  have h2 : i ∉ upPart s ∩ dnPart s := by rw [card_eq_zero.mp hz]; simp
  simp only [mem_union,mem_inter,upPart,dnPart,mem_filter,mem_univ,true_and] at h1 h2
  tauto

theorem single_of_support {p : State M} (hp : p ∈ Half M)
    (hs : ∀ s, p s ≠ 0 → pairs s = 0) : Single p := by
  intro i
  apply PiLp.ext
  intro s
  change (charge i *ᵥ p.ofLp) s = p s
  rw [charge,Matrix.add_mulVec,Pi.add_apply,num_mulVec,num_mulVec]
  by_cases hn : p s = 0
  · simp [hn]
  have hh := complementary (mem_numSector_iff.mp hp s hn) (hs s hn) i
  by_cases hd : dnM i ∈ s <;> simp [hh,hd]

end

end QM.ManyBody.Exchange
