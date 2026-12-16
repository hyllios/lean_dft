/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Lattice.Exchange.Lower

/-!
# Optimizing the spin energy

The spin sphere is compact and contains the fully polarized
configuration even when the hopping vanishes. The maximum is
taken over all spin projections.

## Main results

* `exists_maximum` supplies an optimizing spin state.
* `Maximum.homogeneous` removes normalization.
* `Maximum.bounds` compares the maximum with the norm of hopping.
-/

namespace QM.ManyBody.Exchange

noncomputable section
open Matrix Finset
open scoped InnerProductSpace

variable {M : ℕ}

def Maximum (t : Bonds M) (B : ℝ) : Prop :=
  (∃ p : State M, Single p ∧ ‖p‖ = 1 ∧ ‖hop t p‖^2 = B) ∧
  ∀ p : State M, Single p → ‖p‖ = 1 → ‖hop t p‖^2 ≤ B

lemma spin_sphere (M : ℕ) :
    IsCompact {p : State M | Single p ∧ ‖p‖ = 1} := by
  have hc : IsClosed {p : State M | Single p} := by
    unfold Single
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_eq (toFockCLM (charge i)).continuous continuous_id
  have he : {p : State M | Single p ∧ ‖p‖ = 1} =
      Metric.sphere 0 1 ∩ {p : State M | Single p} := by
    ext x
    simp [and_comm]
  rw [he]
  exact (isCompact_sphere _ _).inter_right hc

lemma spin_nonempty (M : ℕ) : {p : State M | Single p ∧ ‖p‖ = 1}.Nonempty := by
  let s := spinConf (univ : Finset (Fin M)) ∅
  let p : State M := PiLp.single 2 s (1 : ℂ)
  have he : ∀ w, p w ≠ 0 → w = s := by
    intro w hw
    by_contra hn
    exact hw (by simp [p,hn])
  refine ⟨p,single_of_support ?_ ?_,by simp [p,PiLp.norm_single]⟩
  · exact mem_numSector_iff.mpr fun w hw => by simp [he w hw,s,card_spinConf]
  · intro w hw
    simp [he w hw,pairs,s]

theorem exists_maximum (t : Bonds M) : ∃ B, Maximum t B := by
  have hc : Continuous (fun p => ‖hop t p‖^2) := (hop t).continuous.norm.pow 2
  obtain ⟨p,⟨hs,hn⟩,hmax⟩ := (spin_sphere M).exists_isMaxOn (spin_nonempty M) hc.continuousOn
  exact ⟨_,⟨p,hs,hn,rfl⟩,fun _ ha hb => hmax ⟨ha,hb⟩⟩

variable {t : Bonds M} {B : ℝ}

theorem Maximum.homogeneous (hb : Maximum t B) (p : State M) (hp : Single p) :
    ‖hop t p‖^2 ≤ B*‖p‖^2 := by
  by_cases hn : p = 0
  · simp [hn]
  have hpos := norm_pos_iff.mpr hn
  let c : ℂ := ↑(‖p‖⁻¹)
  have hc : ‖c‖ = ‖p‖⁻¹ := by simp [c]
  have hs : Single (c • p) := fun x => by rw [map_smul,hp x]
  have hu : ‖c • p‖ = 1 := by rw [norm_smul,hc,inv_mul_cancel₀ hpos.ne']
  have hh := hb.2 _ hs hu
  rw [map_smul,norm_smul,hc,inv_mul_eq_div] at hh
  rwa [div_pow,div_le_iff₀ (by positivity)] at hh

theorem Maximum.bounds (hb : Maximum t B) : 0 ≤ B ∧ B ≤ scale t ^ 2 := by
  obtain ⟨p,_,hn,rfl⟩ := hb.1
  have hh := (hop t).le_opNorm p
  rw [hn,mul_one] at hh
  exact ⟨sq_nonneg _,pow_le_pow_left₀ (norm_nonneg _) hh 2⟩

end

end QM.ManyBody.Exchange
