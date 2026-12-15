/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Scope.ThermalSelection
import DFT.Lattice.Bridge.PairingWidth

/-!
# Three cooling limits for fixed superconducting data

## Main results

* `cooling_limit` selects a unique state for each prescribed reference hopping.
* `limit_posDef_iff` characterizes the rank loss on cooling.
* `limit_eq_iff` distinguishes the three signs of the hopping.
-/

namespace DFT.Lattice.Bridge.PairedSites

open Matrix QM.ManyBody QM.Finite DFT.Scope Filter Topology
open scoped ComplexOrder Matrix.Norms.L2Operator
noncomputable section

private abbrev Op := FockOp 4
private abbrev State := MState (Finset (Fin 4))

private lemma interior (t : ℝ) :
    (fixedScope t).dens witness ∈ intrinsicInterior ℝ (fixedScope t).Be :=
  (fixedScope t).mem_intrinsicInterior_of_posDef full_rank_witness.1 full_rank_witness.2.1

/-- State selected by cooling with fixed charges and pair amplitudes. -/
def coolingState (t : ℝ) : MState (Finset (Fin 4)) :=
  ((fixedScope t).cooling_selection (interior t)).choose

lemma cooling_selected (t : ℝ) :
    (fixedScope t).Selected ((fixedScope t).dens witness) (coolingState t) :=
  ((fixedScope t).cooling_selection (interior t)).choose_spec.1

lemma cooling_ground (t : ℝ) :
    ∃ v, (fixedScope t).IsEnsGS v (coolingState t).m :=
  ((fixedScope t).cooling_selection (interior t)).choose_spec.2.2.1

lemma cooling_matches (t : ℝ) : Matches (coolingState t).m := by
  obtain ⟨_, hg⟩ := cooling_ground t
  exact (data_iff _ (hopping_hermitian t) hg.1).mp (cooling_selected t).1

/-- The state limit is independent of the path of fitting fields. -/
theorem cooling_limit (t : ℝ) (w : ℝ → Source → ℝ)
    (hw : ∀ β : ℝ, 0 < β → Matches (gibbs ((fixedScope t).ham (w β)) β)) :
    Tendsto (fun β => gibbs ((fixedScope t).ham (w β)) β) atTop (𝓝 (coolingState t).m) :=
  ((fixedScope t).cooling_selection (interior t)).choose_spec.2.2.2 w
    fun β hb => (matches_iff _ (hopping_hermitian t) β _).mp (hw β hb)

private lemma full_rank_forces_zero {t : ℝ} {Γ : Op} {v : Source → ℝ}
    (hg : (fixedScope t).IsEnsGS v Γ) (hp : Γ.PosDef) : t = 0 := by
  let S := fixedScope t
  have he : S.ham v = (S.E v : ℂ) • (1 : Op) := by
    refine hp.isUnit.mul_right_cancel ?_
    rw [IsEnsGS.ham_mul S hg, Matrix.smul_mul, Matrix.one_mul]
    rfl
  have h := fixed_entry t v
  change S.ham v {0} {2} = _ at h
  rw [he] at h
  simpa [Matrix.one_apply] using h.symm

/-- The selected state loses rank at every nonzero hopping. -/
theorem limit_posDef_iff (t : ℝ) : (coolingState t).m.PosDef ↔ t = 0 := by
  constructor
  · obtain ⟨_, h⟩ := cooling_ground t
    exact full_rank_forces_zero h
  rintro rfl
  obtain ⟨v, _, h⟩ := thermal_cooling
  have he (β : ℝ) : (fixedScope 0).ham (β⁻¹ • v) = sources (β⁻¹ • v) := by
    simp [fixedScope, sources, reference]
  have ht := cooling_limit 0 (fun β => β⁻¹ • v) (fun β hb => by
    rw [he]; exact (h β hb).2.1)
  have hc : (coolingState 0).m = gibbs (sources v) 1 :=
    tendsto_nhds_unique_of_eventuallyEq ht tendsto_const_nhds (by
      filter_upwards [eventually_gt_atTop 0] with β hb
      exact congrArg (fun A => gibbs A β) (he β) |>.trans (h β hb).1)
  rw [hc]
  exact gibbs_posDef ((scScope 0 isHermitian_zero).isHermitian_ham v) 1

private lemma lower_internal {d m : Type} [Fintype d] [Nonempty d] [Fintype m]
    (S : DFT.Scope ℂ d m) {v : m → ℝ} {Γ Δ : Matrix d d ℂ} (hg : S.IsEnsGS v Γ) (hp : Δ ∈ densMats)
    (hn : ¬ S.IsEnsGS v Δ) (hd : S.dens Γ = S.dens Δ) :
    trv S.H0 Γ < trv S.H0 Δ := by
  classical
  have he : trv (S.ham v) Γ < trv (S.ham v) Δ :=
    by
      rw [hg.2]
      apply lt_of_le_of_ne (S.E_le_trv v hp)
      exact fun h => hn ⟨hp, h.symm⟩
  rw [S.trv_ham, S.trv_ham, hd] at he
  exact lt_of_add_lt_add_right he

private lemma strict_hop {t : ℝ} (ht : t ≠ 0) :
    t * trv hop (coolingState t).m < t * trv hop witness := by
  obtain ⟨v, hg⟩ := cooling_ground t
  have he : trv (t • hop) (coolingState t).m < trv (t • hop) witness :=
    lower_internal (fixedScope t) hg full_rank_witness.2.1
      (fun hw => ht (full_rank_forces_zero hw full_rank_witness.1)) (cooling_selected t).1
  rwa [trv_smul, trv_smul] at he

private lemma scale_state (t r : ℝ) (hr : 0 < r) :
    coolingState t = coolingState (r * t) := by
  apply ((fixedScope (r * t)).cooling_selection (interior (r * t))).choose_spec.2.1
  refine ⟨(cooling_selected t).1, fun Y hy => ?_⟩
  have he (Z : State) : Ensemble.Cooling.energy (fixedScope (r * t)).H0 Z =
      r * Ensemble.Cooling.energy (fixedScope t).H0 Z := by
    change trv ((r * t) • hop) Z.m = r * trv (t • hop) Z.m
    rw [trv_smul, trv_smul, mul_assoc]
  obtain ⟨hl, hm⟩ := (cooling_selected t).2 Y hy
  rw [he, he]
  exact ⟨mul_le_mul_of_nonneg_left hl hr.le, fun h => hm (mul_left_cancel₀ hr.ne' h)⟩

private lemma opposite {s t : ℝ} (hs : s < 0) (ht : 0 < t) :
    coolingState s ≠ coolingState t := by
  intro he
  have hp := lt_of_mul_lt_mul_left (strict_hop ht.ne') ht.le
  rw [← he] at hp
  exact (strict_hop hs.ne).asymm (mul_lt_mul_of_neg_left hp hs)

/-- Cooling selects exactly three distinct states, labelled by hopping sign. -/
theorem limit_eq_iff (s t : ℝ) :
    coolingState s = coolingState t ↔ SignType.sign s = SignType.sign t := by
  constructor
  · intro he
    have hz : s = 0 ↔ t = 0 := by rw [← limit_posDef_iff, ← limit_posDef_iff t, he]
    rcases lt_trichotomy s 0 with hs | hs | hs
    · rw [sign_eq_neg_one_iff.mpr hs, eq_comm, sign_eq_neg_one_iff]
      exact lt_of_le_of_ne (le_of_not_gt (fun ht => opposite hs ht he)) (mt hz.mpr hs.ne)
    · rw [hs, hz.mp hs]
    · rw [sign_eq_one_iff.mpr hs, eq_comm, sign_eq_one_iff]
      exact lt_of_le_of_ne (le_of_not_gt (fun ht => opposite ht hs he.symm))
        (Ne.symm (mt hz.mpr hs.ne'))
  intro h
  rcases eq_or_ne s 0 with hs | hs
  · have ht := sign_eq_zero_iff.mp (h.symm.trans (sign_eq_zero_iff.mpr hs))
    rw [hs, ht]
  have hr : 0 < t / s := by
    rcases hs.lt_or_gt with hn | hp
    · exact div_pos_of_neg_of_neg (sign_eq_neg_one_iff.mp
        (h.symm.trans (sign_eq_neg_one_iff.mpr hn))) hn
    · exact div_pos (sign_eq_one_iff.mp (h.symm.trans (sign_eq_one_iff.mpr hp))) hp
  simpa only [div_mul_cancel₀ _ hs] using scale_state s (t / s) hr

end
end DFT.Lattice.Bridge.PairedSites
