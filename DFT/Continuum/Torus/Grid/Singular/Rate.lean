/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Continuum.Torus.Grid.Singular.TrialBound

/-!
# An explicit mesh condition for the inverse separation

A softening length greater than one mesh spacing and tending
to zero suffices, independently of the target density.

## Main results

* `resolved` gives the simultaneous limit under a mesh condition.
* `linear` specializes to cutoff equal to the Fourier radius.
-/

namespace DFT.Continuum.Torus.Grid.Singular

noncomputable section
open Filter Topology MeasureTheory ForMathlib UnitAddTorus
open DFT.Continuum.Torus.GroundState QM.ManyBody.Torus.Ring
open Finset
open scoped ENNReal Real ComplexConjugate InnerProductSpace

variable {N n spin b : ℕ}

variable (i l : Fin (n + 1)) (spin : ℕ)

theorem controlled {W : ℕ → Potential (n + 1)} {C : ℝ} {k : ℕ → ℕ}
    (hw : Increasing W) (ht : Tendsto k atTop atTop)
    (hk : ∀ᶠ b in atTop, Dominated W C (k b) b) :
    Inverse.Approximation (mesh W spin k) (search W spin) := by
  refine ⟨fun _ _ => lower_bound hw ht,
    fun ρ => recovery_of_near ρ (lower_bound hw ht) ?_⟩
  intro hf ε he
  let F := search W spin ρ
  have hc : F < ENNReal.ofReal (F.toReal + ε) := by
    conv_lhs => rw [← ENNReal.ofReal_toReal (show F ≠ ∞ from hf)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
  obtain ⟨v,hv⟩ := iInf_lt_iff.mp hc
  obtain ⟨hρ,h⟩ := iInf_lt_iff.mp hv
  obtain ⟨a, _, ha, hc'⟩ := ENNReal.lt_iff_exists_real_btwn.mp h
  have hp := ENNReal.ofReal_pos.mp ((bot_le.trans_lt ha) : 0 < ENNReal.ofReal a)
  have hu (j : ℕ) : energy (W j) v ≤ a :=
    ((ENNReal.ofReal_lt_ofReal_iff hp).mp
      ((le_iSup (fun d => ENNReal.ofReal (energy (W d) v)) j).trans_lt ha)).le
  have hc'' := (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < F.toReal + ε)).mp hc'
  obtain ⟨hb, _, hd, _⟩ := state_recovery (W 0) v
  rw [hρ] at hd
  filter_upwards [hb, Metric.tendsto_nhds.mp hd ε he, trial_upper v hk hu hc'']
    with b hb' hd' hcost
  exact ⟨_, hd', (lattice_le _ spin _ hb').trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < F.toReal + ε)).mpr hcost)⟩

theorem resolved {k : ℕ → ℕ} (ht : Tendsto k atTop atTop)
    (hk : ∀ᶠ b in atTop, k b + 1 < sites b) :
    Inverse.Approximation (mesh (soft i l) spin k) (search (soft i l) spin) := by
  apply controlled spin (C := 2) (soft_inc i l) ht
  filter_upwards [hk] with b hb
  exact ⟨by norm_num, dominates i l hb, cap i l hb⟩

theorem linear :
    Inverse.Approximation (mesh (soft i l) spin id) (search (soft i l) spin) := by
  apply resolved i l spin tendsto_id
  filter_upwards [eventually_ge_atTop 1] with b hb
  simp only [id_eq, sites]
  omega

end

end DFT.Continuum.Torus.Grid.Singular
