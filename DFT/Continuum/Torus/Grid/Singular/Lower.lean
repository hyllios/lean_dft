/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Continuum.Torus.Grid.Functional

/-!
# The singular search and its lower bound

The cutoff can grow at any speed in the lower bound. One subsequence
of trial states suffices for every fixed truncation.

## Main results

* `lower_bound` passes to the singular interaction in a common limiting state.
-/

namespace DFT.Continuum.Torus.Grid.Singular

noncomputable section
open Filter Topology MeasureTheory ForMathlib UnitAddTorus
open DFT.Continuum.Torus.GroundState QM.ManyBody.Torus.Ring
open scoped ENNReal

variable {n spin : ℕ} (W : ℕ → Potential (n + 1))

def Increasing : Prop := ∀ x, Monotone fun j => (W j).value x

def search (spin : ℕ) (ρ : CircleL1) : ℝ≥0∞ :=
  ⨅ u : UnitFermion n spin, ⨅ _ : density u = ρ, ⨆ j, ENNReal.ofReal (energy (W j) u)

lemma truncation_le (spin : ℕ) (ρ : CircleL1) (j : ℕ) :
    continuum (W j) spin ρ ≤ search W spin ρ := by
  refine le_iInf fun u => le_iInf fun hd => ?_
  exact iInf_le_of_le u (iInf_le_of_le hd (le_iSup (fun k => ENNReal.ofReal (energy (W k) u)) j))

variable {W} (hw : Increasing W)

include hw

lemma grid_mono (u : UnitFermion n spin) (b : ℕ) {i j : ℕ} (h : i ≤ j) :
    gridEnergy (W i) b u ≤ gridEnergy (W j) b u := by
  refine add_le_add le_rfl (Finset.sum_le_sum fun s _ => ?_)
  apply integral_mono_ae ((W i).integrable _ _) ((W j).integrable _ _)
  filter_upwards [probability_ae (samples b u s)] with x hx
  rw [hx]
  exact mul_le_mul_of_nonneg_right (hw _ h) (sq_nonneg _)

lemma mesh_mono (spin b : ℕ) (ρ : CircleL1) {i j : ℕ} (h : i ≤ j) :
    lattice (W i) spin b ρ ≤ lattice (W j) spin b ρ :=
  iInf_mono fun u => iInf_mono fun _ => ENNReal.ofReal_le_ofReal (grid_mono hw u b h)

theorem lower_bound {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    {ρ : CircleL1} {r : ℕ → CircleL1} (hr : Tendsto r atTop (𝓝 ρ)) :
    search W spin ρ ≤ liminf (fun b => lattice (W (k b)) spin b (r b)) atTop := by
  by_contra! h
  obtain ⟨a, _, ha, ha'⟩ := ENNReal.lt_iff_exists_real_btwn.mp h
  have hp := ENNReal.ofReal_pos.mp ((bot_le.trans_lt ha) : 0 < ENNReal.ofReal a)
  obtain ⟨m, hm, he⟩ := exists_seq_forall_of_frequently
    (frequently_lt_of_liminf_lt (h := ha))
  have hx (i) : ∃ u : UnitFermion n spin, OnGrid (m i) u ∧
      gridDensity (m i) u = r (m i) ∧ gridEnergy (W (k (m i))) (m i) u ≤ a := by
    obtain ⟨u, h⟩ := iInf_lt_iff.mp (he i)
    obtain ⟨⟨hg, hd⟩, hu⟩ := iInf_lt_iff.mp h
    exact ⟨u, hg, hd, ((ENNReal.ofReal_lt_ofReal_iff hp).mp hu).le⟩
  choose u hb hd hu using hx
  obtain ⟨v, f, hf, hv, _, hden, _⟩ := compactness (W 0) hm u hb
    (fun i => (grid_mono hw _ _ (Nat.zero_le _)).trans (hu i))
  have hdv : density v = ρ := tendsto_nhds_unique hden
    (((hr.comp hm).comp hf.tendsto_atTop).congr fun i => (hd _).symm)
  refine ha'.not_ge (iInf_le_of_le v (iInf_le_of_le hdv (iSup_le fun j => ?_)))
  have ht := hm.comp hf.tendsto_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hk.comp ht).eventually (eventually_ge_atTop j))
  refine ENNReal.ofReal_le_ofReal (energy_lower (W j) (u := fun i => u (f (i + N)))
    (ht.comp (tendsto_add_atTop_nat N)) (fun s => (hv s).comp (tendsto_add_atTop_nat N)) ?_)
  exact fun i => (grid_mono hw _ _ (hN (i + N) (Nat.le_add_left _ _))).trans (hu _)

end

end DFT.Continuum.Torus.Grid.Singular
