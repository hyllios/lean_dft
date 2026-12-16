/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Lattice.Bridge.BoseCubic.Local.Inverse
import QM.ManyBody.Bose.Hubbard.Gibbs

/-!
# The cold ideal inverse of stationary local Bose--Hubbard data

## Main results

* `cold_source` gives uniform disappearance of the intensive ideal source,
  including along paths with no limit of the physical order parameter.
* `source_limit` gives the corresponding joint limit for any such sequence.
-/

noncomputable section

namespace DFT.Lattice.Bridge.BoseCloud.Cubic.Local

open Filter Topology Real Set

variable {β ρ U : ℝ}

open QM.ManyBody.Bose.Hubbard

/-- Homogeneous neighbourhood data. The bath Hilbert space, all its internal
couplings, the local cutoff and the chemical potential can vary from box to box.
The amplitude is taken in a phase convention where it is real. -/
def Admissible (U ρ z : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (k : ℕ) (s : State (Level k × ι))
    (W : Op ι) (b : Fin 6 → Op ι) (μ h : ℝ), |h| ≤ 1 ∧ Homogeneous s b ρ z ∧
      Commute s.R (hamiltonian k W b U μ h)

lemma gibbs_admissible {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {k : ℕ} {W : Op ι} {b : Fin 6 → Op ι} {μ h z : ℝ} (hw : W.IsHermitian) (hh : |h| ≤ 1)
    (hs : Homogeneous (thermal k hw b U μ h β) b ρ z) : Admissible U ρ z :=
  ⟨ι, _, _, k, _, W, b, μ, h, hh, hs, QM.Finite.commute_gibbs (hermitian k hw b U μ h) β⟩

variable (hu : 0 < U) (hr : 0 < ρ) (hl : ρ < 1)

include hu hr hl

lemma Admissible.bounds {z : ℝ} (ha : Admissible U ρ z) :
    floorBound U ρ ≤ ρ - z ^ 2 ∧ |z| ≤ 1 := by
  obtain ⟨ι, fi, di, k, s, W, b, μ, h, hh, hs, he⟩ := ha
  exact ⟨stationary_bound hu hr hl hh hs he, (hs.data hl hh).amplitude_le⟩

theorem cold_source :
    ∃ b : ℝ, 0 < b ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∀ β ≥ b, ∀ z : ℝ, Admissible U ρ z →
        ∃! q, Represents β n (ρ - z ^ 2) z q ∧ q.1 < ε ∧ ‖q.2‖ < ε := by
  obtain ⟨b, hb, h⟩ := uniform_cooling (floor_pos hu hr hl)
  refine ⟨b, hb, fun ε he ↦ ?_⟩
  filter_upwards [h ε he] with n hn
  intro β ht z ha
  obtain ⟨hd, hz⟩ := ha.bounds hu hr hl
  exact hn β ht _ hd _ hz

theorem source_limit :
    ∃ b : ℝ, ∃ hb : 0 < b, ∀ (T Z : ℕ → ℝ) (ht : ∀ n, b ≤ T n),
      (∀ n, Admissible U ρ (Z n)) →
      Tendsto (fun n ↦ inverse (hb.trans_le (ht n))
        n (ρ - Z n ^ 2) (Z n)) atTop (𝓝 (0, 0)) := by
  obtain ⟨b, hb, h⟩ := cold_source hu hr hl
  refine ⟨b, hb, fun T Z ht ha ↦ ?_⟩
  refine Metric.tendsto_nhds.mpr fun ε he ↦ ?_
  filter_upwards [h ε he] with n hn
  obtain ⟨q, ⟨hrp, hg, hs⟩, _⟩ := hn _ (ht n) _ (ha n)
  have hd := (floor_pos hu hr hl).trans_le ((ha n).bounds hu hr hl).1
  rw [← (uniform_inverse (hb.trans_le (ht n)) n hd (Z n) q).mp hrp, Prod.dist_eq,
    dist_zero_right, dist_zero_right, Real.norm_of_nonneg hrp.1.le]
  exact max_lt hg hs

end DFT.Lattice.Bridge.BoseCloud.Cubic.Local
