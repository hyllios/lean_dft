/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Collective.Pinned
import DFT.Lattice.Bridge.Collective.Occupation

/-!
# The staggered pair mode survives number pinning

At fixed temperature only an exponentially small fraction of the
state belongs to the uniform background. The occupation per site
converges to that of the selected number state.

## Main results

* `pinned_order` identifies the macroscopic mode at zero source.
* `pinned_limit` gives its limiting occupation per site.
-/

namespace DFT.Lattice.Bridge.Collective

noncomputable section
open Matrix QM.ManyBody Finset HardCore

variable {L : ℕ}

open Real Filter Topology

def pinnedOccupation (m : Level L) (β : ℝ) :=
  (1-residueWeight L β)*etaPairOccupation L m.val + residueWeight L β*occupation L

theorem pinned_order (m : Level L) (β : ℝ) (hL : 0 < L) :
    pairingMatrix (pinned m β 0) = 0 ∧ ‖etaPairMode L‖ = 1 ∧
    correlations (pinned m β 0) *ᵥ (etaPairMode L).ofLp =
      (pinnedOccupation m β : ℂ) • (etaPairMode L).ofLp := by
  refine ⟨pinned_anomalous m β,norm_etaPairMode hL,?_⟩
  have he : correlations (pinned m β 0) =
      ((1-residueWeight L β : ℝ) : ℂ) • correlations (fockDensity (etaPairState L m.val)) +
      (residueWeight L β : ℂ) • correlations (ensemble L β 0) := by
    ext i j
    simp only [pinned_mixture,correlations,Matrix.of_apply,Matrix.add_mul,Matrix.smul_mul,
      trace_add,trace_smul,Matrix.add_apply,Matrix.smul_apply]
  rw [he,pure_correlations,add_mulVec,smul_mulVec,smul_mulVec,
    etaPairDensity_mulVec (Nat.le_of_lt_succ m.isLt),averaged_mode hL β,smul_smul,smul_smul,
    ← add_smul,pinnedOccupation,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_mul]

lemma residue_limit {β : ℝ} (hb : 0 < β) :
    Tendsto (fun L => residueWeight L β) atTop (𝓝 0) := by
  have ht : Tendsto (fun L : ℕ => β*L) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hb
  have hq : Tendsto (fun L => tailWeight L β) atTop (𝓝 0) := by
    simpa [Function.comp_def,tailWeight] using tendsto_exp_neg_atTop_nhds_zero.comp ht
  have hl : Tendsto (fun L : ℕ => L*tailWeight L β) atTop (𝓝 0) := by
    have hh := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp ht).div_const β
    rw [zero_div] at hh
    apply hh.congr
    intro L
    simp only [Function.comp_apply,pow_one,tailWeight,neg_mul]
    field_simp
  have he := (hl.add hq).div (hl.const_add 1) (by norm_num)
  simpa [residueWeight,add_mul] using! he

theorem pinned_limit (m : ∀ L, Level L) {ν β : ℝ} (hb : 0 < β)
    (hν : Tendsto (fun L => ((m L).val : ℝ) / L) atTop (𝓝 ν)) :
    Tendsto (fun L => pinnedOccupation (m L) β / L) atTop (𝓝 (ν*(1-ν))) := by
  have he := tendsto_etaPairOccupation_per_site (fun L => (m L).val) hν
  have hw := residue_limit hb
  have hp := ((hw.const_sub 1).mul he).add (hw.mul occupation_limit)
  rw [sub_zero,one_mul,zero_mul,add_zero] at hp
  simpa only [pinnedOccupation,add_div,mul_div_assoc] using hp

end

end DFT.Lattice.Bridge.Collective
