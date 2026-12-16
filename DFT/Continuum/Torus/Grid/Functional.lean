/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Continuum.Torus.Grid.Compactness

/-! # The interacting pure constrained search on refining rings -/

open Filter Topology MeasureTheory ForMathlib UnitAddTorus Finset
open DFT.Continuum.Torus.GroundState QM.ManyBody.Torus.Ring
open scoped Real ComplexConjugate InnerProductSpace ENNReal

namespace DFT.Continuum.Torus.Grid
noncomputable section

variable {N n spin b : ℕ}

variable (W : Potential (n + 1)) (spin : ℕ)

/-- Continuum constrained search. Its value is infinite for an empty fiber. -/
def continuum (ρ : CircleL1) : ℝ≥0∞ :=
  ⨅ v : UnitFermion n spin, ⨅ _ : density v = ρ, ENNReal.ofReal (energy W v)

/-- Nearest-neighbor mesh search over normalized fermionic interpolants. -/
def lattice (b : ℕ) (ρ : CircleL1) : ℝ≥0∞ :=
  ⨅ u : UnitFermion n spin, ⨅ _ : OnGrid b u ∧ gridDensity b u = ρ,
    ENNReal.ofReal (gridEnergy W b u)

lemma lattice_le (u : UnitFermion n spin) (h : OnGrid b u) :
    lattice W spin b (gridDensity b u) ≤ ENNReal.ofReal (gridEnergy W b u) :=
  iInf_le_of_le u (iInf_le_of_le ⟨h, rfl⟩ le_rfl)

theorem liminf_bound {ρ : CircleL1} {r : ℕ → CircleL1} (hr : Tendsto r atTop (𝓝 ρ)) :
    continuum W spin ρ ≤ liminf (fun b ↦ lattice W spin b (r b)) atTop := by
  by_contra! h
  obtain ⟨a, _, ha, ha'⟩ := ENNReal.lt_iff_exists_real_btwn.mp h
  have hp := ENNReal.ofReal_pos.mp ((bot_le.trans_lt ha) : 0 < ENNReal.ofReal a)
  obtain ⟨m, hm, he⟩ := exists_seq_forall_of_frequently
    (frequently_lt_of_liminf_lt (h := ha))
  have hx (i) : ∃ u : UnitFermion n spin, OnGrid (m i) u ∧
      gridDensity (m i) u = r (m i) ∧ gridEnergy W (m i) u ≤ a := by
    obtain ⟨u, h⟩ := iInf_lt_iff.mp (he i)
    obtain ⟨⟨hg, hd⟩, hu⟩ := iInf_lt_iff.mp h
    exact ⟨u, hg, hd, ((ENNReal.ofReal_lt_ofReal_iff hp).mp hu).le⟩
  choose u hb hd hu using hx
  obtain ⟨v, f, hf, _, _, hden, hcost⟩ := compactness W hm u hb hu
  have hv : density v = ρ := tendsto_nhds_unique hden
    (((hr.comp hm).comp hf.tendsto_atTop).congr fun i ↦ (hd _).symm)
  exact ha'.not_ge (iInf_le_of_le v (iInf_le_of_le hv (ENNReal.ofReal_le_ofReal hcost)))

private lemma near (ρ : CircleL1) (hρ : continuum W spin ρ ≠ ∞) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ b in atTop, ∃ d : CircleL1, dist d ρ < ε ∧
      lattice W spin b d < ENNReal.ofReal ((continuum W spin ρ).toReal + ε) := by
  have h : continuum W spin ρ < ENNReal.ofReal ((continuum W spin ρ).toReal + ε) := by
    conv_lhs => rw [← ENNReal.ofReal_toReal hρ]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
  obtain ⟨v, hv⟩ := iInf_lt_iff.mp h
  obtain ⟨hd, hcost⟩ := iInf_lt_iff.mp hv
  obtain ⟨hb, _, hden, ht⟩ := state_recovery W v
  rw [hd] at hden
  filter_upwards [hb, Metric.tendsto_nhds.mp hden ε he,
    (ENNReal.tendsto_ofReal ht).eventually (gt_mem_nhds hcost)] with b hb' hd' hcost'
  exact ⟨_, hd', (lattice_le W spin _ hb').trans_lt hcost'⟩


private lemma diagonal {X : Type*} (x : X) (P : ℕ → ℕ → X → Prop)
    (h : ∀ i, ∀ᶠ b in atTop, ∃ d, P i b d) :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧ ∃ r : ℕ → X, ∀ᶠ b in atTop, P (k b) b (r b) := by
  classical
  let k := fun b ↦ Nat.findGreatest (fun i ↦ ∃ d, P i b d) b
  have ht : Tendsto k atTop atTop := by
    refine tendsto_atTop.mpr fun i ↦ ?_
    filter_upwards [eventually_ge_atTop i, h i] with b hb hp
    exact Nat.le_findGreatest hb hp
  have he (b) : ∃ d, (∃ d, P 0 b d) → P (k b) b d := by
    by_cases hh : ∃ d, P 0 b d
    · obtain ⟨d, hd⟩ := Nat.findGreatest_spec (P := fun i ↦ ∃ d, P i b d) (Nat.zero_le b) hh
      exact ⟨d, fun _ ↦ hd⟩
    exact ⟨x, fun hp ↦ (hh hp).elim⟩
  choose r hr using he
  exact ⟨k, ht, r, (h 0).mono hr⟩

/-- Turn arbitrarily accurate local upper bounds into a single recovery sequence. -/
theorem recovery_of_near {X : Type*} [MetricSpace X] {F : X → ℝ≥0∞}
    {A : ℕ → X → ℝ≥0∞} (ρ : X)
    (hl : ∀ {r : ℕ → X}, Tendsto r atTop (𝓝 ρ) →
      F ρ ≤ liminf (fun b ↦ A b (r b)) atTop)
    (hn : F ρ ≠ ∞ → ∀ {ε : ℝ}, 0 < ε →
      ∀ᶠ b in atTop, ∃ d : X, dist d ρ < ε ∧ A b d < ENNReal.ofReal ((F ρ).toReal + ε)) :
    ∃ r : ℕ → X, Tendsto r atTop (𝓝 ρ) ∧
      Tendsto (fun b ↦ A b (r b)) atTop (𝓝 (F ρ)) := by
  by_cases hρ : F ρ = ∞
  · refine ⟨fun _ ↦ ρ, tendsto_const_nhds, tendsto_order.mpr ⟨fun a ha ↦ ?_, fun c hc ↦ ?_⟩⟩
    · exact eventually_lt_of_lt_liminf (ha.trans_le (hl tendsto_const_nhds))
    exact (hc.not_ge (hρ ▸ le_top)).elim
  let ε := fun i : ℕ ↦ 1 / ((i : ℝ) + 1)
  let cost := (F ρ).toReal
  let P (i b : ℕ) (d : X) := dist d ρ < ε i ∧ A b d < ENNReal.ofReal (cost + ε i)
  obtain ⟨k, hk, r, hr⟩ := diagonal ρ P (fun i ↦ hn hρ
    (show 0 < ε i by unfold ε; positivity))
  have he : Tendsto (fun b ↦ ε (k b)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hk
  have hd : Tendsto r atTop (𝓝 ρ) := by
    refine Metric.tendsto_nhds.mpr fun δ hδ ↦ ?_
    filter_upwards [hr, he.eventually (gt_mem_nhds hδ)] with b hb he'
    exact hb.1.trans he'
  have hu : Tendsto (fun b ↦ ENNReal.ofReal (cost + ε (k b))) atTop (𝓝 (F ρ)) := by
    simpa [cost, ENNReal.ofReal_toReal hρ] using ENNReal.tendsto_ofReal (he.const_add cost)
  refine ⟨r, hd, tendsto_order.mpr ⟨fun a ha ↦ ?_, fun c hc ↦ ?_⟩⟩
  · exact eventually_lt_of_lt_liminf (ha.trans_le (hl hd))
  filter_upwards [hr, hu.eventually (gt_mem_nhds hc)] with b hb he'
  exact hb.2.trans he'

theorem recovery (ρ : CircleL1) :
    ∃ r : ℕ → CircleL1, Tendsto r atTop (𝓝 ρ) ∧
      Tendsto (fun b ↦ lattice W spin b (r b)) atTop (𝓝 (continuum W spin ρ)) :=
  recovery_of_near ρ (liminf_bound W spin) (fun hρ ↦ near W spin ρ hρ)

/-- Γ-convergence in the strong L¹ topology, including empty density fibers. -/
theorem ring_limit :
    (∀ (ρ : CircleL1) (r : ℕ → CircleL1), Tendsto r atTop (𝓝 ρ) →
      continuum W spin ρ ≤ liminf (fun b ↦ lattice W spin b (r b)) atTop) ∧
    ∀ ρ : CircleL1, ∃ r : ℕ → CircleL1, Tendsto r atTop (𝓝 ρ) ∧
      Tendsto (fun b ↦ lattice W spin b (r b)) atTop (𝓝 (continuum W spin ρ)) :=
  ⟨fun _ _ ↦ liminf_bound W spin, recovery W spin⟩

end
end DFT.Continuum.Torus.Grid
