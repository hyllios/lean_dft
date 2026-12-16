/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Lattice.Exchange.Filling

/-!
# Localized trials in three adjacent number sectors

A configuration has zero diagonal hopping energy when the hopping
matrix has no diagonal terms. Fill the spin-up band, leave one
hole in it, or add one down spin.

## Main results

* `configuration_bound` tests the variational principle on a configuration.
* `adjacent_trials` supplies the three upper bounds.
-/

namespace QM.ManyBody.Exchange

noncomputable section
open Matrix Finset
open scoped InnerProductSpace

variable {M : ℕ}

private lemma no_diagonal {K : ℕ} {i j : Fin K} (h : i ≠ j) (s : Finset (Fin K)) :
    ((cre i * ann j) *ᵥ Pi.single s (1 : ℂ)) s = 0 := by
  rw [← Matrix.mulVec_mulVec,cre_mulVec,ann_mulVec]
  by_cases hi : i ∈ s
  · have hn : insert j (s.erase i) ≠ s := by
      intro he
      have hh : i ∈ insert j (s.erase i) := he.symm ▸ hi
      simp [h] at hh
    simp [hi,Pi.single_eq_of_ne hn]
  · simp [hi]

variable {N : ℕ} {t : Bonds M} {U E : ℝ}

lemma diagonal_hop (h0 : ∀ i, t i i = 0) (s : Config M) :
    (kinetic t *ᵥ Pi.single s (1 : ℂ)) s = 0 := by
  simp only [kinetic,Matrix.sum_mulVec,Finset.sum_apply,Matrix.smul_mulVec,Pi.smul_apply]
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
  by_cases hij : i = j
  · subst j
    simp [h0]
  · rw [transfer,Matrix.add_mulVec,Pi.add_apply,no_diagonal (upM_injective.ne hij),
      no_diagonal (dnM_injective.ne hij),add_zero,smul_zero]

theorem configuration_bound (h0 : ∀ i, t i i = 0) (he : Ground t U N E)
    (s : Config M) (hc : s.card = N) : E ≤ U*pairs s := by
  let p : State M := EuclideanSpace.single s 1
  have hp : p ∈ Sector M N := by
    refine mem_numSector_iff.mpr fun w hw => ?_
    by_cases hn : w = s
    · exact hn ▸ hc
    · exact (hw (by simp [p,hn])).elim
  have hn : ‖p‖ = 1 := by simp [p]
  have hv : hop t p s = 0 := diagonal_hop h0 s
  have hh : E*‖p‖^2 ≤ energy t U p := he.1 p hp
  rw [expand,hn,real_part,real_part] at hh
  change E*1^2 ≤ (⟪EuclideanSpace.single s (1 : ℂ),hop t p⟫_ℂ).re +
    U*(⟪EuclideanSpace.single s (1 : ℂ),cost M p⟫_ℂ).re at hh
  rw [EuclideanSpace.inner_single_left,EuclideanSpace.inner_single_left,hv,pairs_apply] at hh
  simpa [p] using hh

theorem neutral_trial (h0 : ∀ i, t i i = 0) (he : Ground t U M E) : E ≤ 0 := by
  simpa [pairs] using configuration_bound h0 he (spinConf univ ∅) (by simp [card_spinConf])

theorem adjacent_trials (hm : 0 < M) (h0 : ∀ i, t i i = 0) {L R : ℝ}
    (hl : Ground t U (M - 1) L) (hr : Ground t U (M + 1) R) : L ≤ 0 ∧ R ≤ U := by
  let i : Fin M := ⟨0,hm⟩
  constructor
  · simpa [pairs] using configuration_bound h0 hl (spinConf (univ.erase i) ∅)
      (by simp [card_spinConf,card_erase_of_mem])
  · simpa [pairs] using configuration_bound h0 hr (spinConf univ {i})
      (by simp [card_spinConf])

end

end QM.ManyBody.Exchange
