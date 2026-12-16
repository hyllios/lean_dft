/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Lattice.Exchange.Lower

/-!
# Charge cost away from half filling

Every excess particle forces a doublon. The estimate applies to
arbitrary particle numbers without positivity or bipartiteness
of the hopping matrix.

## Main results

* `cost_floor` gives the configuration-independent interaction bound.
* `sector_floor` adds the kinetic estimate in any particle sector.
-/

namespace QM.ManyBody.Exchange

noncomputable section
open Matrix Finset
open scoped InnerProductSpace

variable {M : ℕ}

abbrev Sector (M N : ℕ) := numSector (M+M) N
abbrev Ground (t : Bonds M) (U : ℝ) (N : ℕ) (E : ℝ) :=
  IsGroundEnergyOn (hubbardHam t (fun _ => U)) (Sector M N) E

lemma pair_count (s : Config M) : s.card - M ≤ pairs s := by
  have he := card_spinConf (upPart s) (dnPart s)
  rw [spinConf_parts] at he
  have hh := Finset.card_union_add_card_inter (upPart s) (dnPart s)
  have hc := Finset.card_le_univ (upPart s ∪ dnPart s)
  rw [Fintype.card_fin] at hc
  unfold pairs
  omega

variable {N : ℕ} {t : Bonds M} {U E : ℝ} {p : State M}

theorem cost_floor (hp : p ∈ Sector M N) :
    (↑(N-M) : ℝ)*‖p‖^2 ≤ ⟪p,cost M p⟫_ℝ := by
  rw [real_part,← inner_self_re_eq_norm_sq,PiLp.inner_apply,PiLp.inner_apply,
    Complex.re_sum,Complex.re_sum,Finset.mul_sum]
  refine sum_le_sum fun s _ => ?_
  rw [pairs_apply]
  by_cases hn : p s = 0
  · simp [hn]
  have hc := pair_count s
  rw [mem_numSector_iff.mp hp s hn] at hc
  have hr : (↑(N-M) : ℝ) ≤ pairs s := by exact_mod_cast hc
  rw [← smul_eq_mul (pairs s : ℂ),inner_smul_right,inner_self_eq_norm_sq_to_K]
  simpa [sq] using mul_le_mul_of_nonneg_right hr (sq_nonneg ‖p s‖)

theorem sector_floor (t : Bonds M) (hu : 0 ≤ U) (hp : p ∈ Sector M N) :
    (U*↑(N-M)-scale t)*‖p‖^2 ≤ energy t U p := by
  rw [expand]
  linarith only [(abs_le.mp (hop_bound t p p)).1,mul_le_mul_of_nonneg_left (cost_floor hp) hu]

lemma ground_floor (hu : 0 ≤ U) (he : Ground t U N E) :
    U*↑(N-M)-scale t ≤ E := by
  obtain ⟨p,hp,hn,hh⟩ := he.2
  have h := sector_floor t hu hp
  rw [energy,hh,inner_smul_right,Complex.re_ofReal_mul,inner_self_re_eq_norm_sq] at h
  exact le_of_mul_le_mul_right h (sq_pos_of_pos (norm_pos_iff.mpr hn))

end

end QM.ManyBody.Exchange
