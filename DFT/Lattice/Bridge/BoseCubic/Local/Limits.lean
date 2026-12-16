/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Lattice.Bridge.BoseCubic.Local.Source

/-!
# Removing the occupation cutoff before the volume limit

## Main results

* `cutoff_first` proves disappearance of both fitted fields for limits
  of local data, allowing the actual filling to converge to the target.
-/

noncomputable section

namespace DFT.Lattice.Bridge.BoseCloud.Cubic.Local

open Filter Topology Real Set

variable {β ρ U : ℝ}

open QM.ManyBody.Bose.Hubbard

/-- Limits of finite stationary data at fixed repulsion, in the two measured variables. -/
def LimitData (U ρ z : ℝ) :=
  (ρ, z) ∈ closure {x : ℝ × ℝ | Admissible U x.1 x.2}

lemma Admissible.limitData {z : ℝ} (h : Admissible U ρ z) : LimitData U ρ z :=
  subset_closure h

lemma LimitData.bounds {z : ℝ} (hu : 0 < U) (hr : 0 < ρ) (hl : ρ < 1)
    (h : LimitData U ρ z) : floorBound U ρ ≤ ρ - z ^ 2 ∧ |z| ≤ 1 := by
  let S := {x : ℝ × ℝ | x.1 ≤ 0} ∪ {x : ℝ × ℝ | 1 ≤ x.1} ∪
    ({x : ℝ × ℝ | floorBound U x.1 ≤ x.1 - x.2 ^ 2} ∩ {x : ℝ × ℝ | |x.2| ≤ 1})
  have hs : IsClosed S := by
    refine ((isClosed_le continuous_fst continuous_const).union
      (isClosed_le continuous_const continuous_fst)).union
        ((isClosed_le ?_ ?_).inter (isClosed_le ?_ continuous_const)) <;>
      (try unfold floorBound) <;> fun_prop
  have hh : {x : ℝ × ℝ | Admissible U x.1 x.2} ⊆ S := by
    intro x hx
    rcases le_or_gt x.1 0 with he | he
    · exact Or.inl (Or.inl he)
    rcases le_or_gt 1 x.1 with hf | hf
    · exact Or.inl (Or.inr hf)
    exact Or.inr (Admissible.bounds hu he hf hx)
  exact (closure_minimal hh hs h).resolve_left (not_or.mpr ⟨hr.not_ge, hl.not_ge⟩)

theorem cutoff_first (hu : 0 < U) (hr : 0 < ρ) (hl : ρ < 1) :
    ∃ b : ℝ, 0 < b ∧ ∀ (T R Z : ℕ → ℝ) (hp : ∀ n, 0 < T n),
      (∀ᶠ n in atTop, b ≤ T n) → Tendsto R atTop (𝓝 ρ) →
      (∀ᶠ n in atTop, LimitData U (R n) (Z n)) →
      Tendsto (fun n ↦ inverse (hp n) n (R n - Z n ^ 2) (Z n)) atTop (𝓝 (0, 0)) := by
  have hf := floor_pos hu hr hl
  obtain ⟨b, hb, h⟩ := uniform_cooling (half_pos hf)
  refine ⟨b, hb, fun T R Z hp ht hR ha ↦ ?_⟩
  have hc : Continuous (floorBound U) := by unfold floorBound; fun_prop
  have hh := (hc.continuousAt.tendsto.comp hR).eventually (lt_mem_nhds (half_lt_self hf))
  refine Metric.tendsto_nhds.mpr fun ε he ↦ ?_
  filter_upwards [h ε he, ht, hR.eventually (Ioo_mem_nhds hr hl), hh, ha]
    with n hn hT hρ hδ hz
  obtain ⟨hd, hZ⟩ := hz.bounds hu hρ.1 hρ.2
  have hD : floorBound U ρ / 2 ≤ R n - Z n ^ 2 := (le_of_lt hδ).trans hd
  obtain ⟨q, ⟨hrp, hg, hs⟩, _⟩ := hn _ hT _ hD _ hZ
  rw [← (uniform_inverse (hp n) n ((half_pos hf).trans_le hD) (Z n) q).mp hrp, Prod.dist_eq,
    dist_zero_right, dist_zero_right, Real.norm_of_nonneg hrp.1.le]
  exact max_lt hg hs

end DFT.Lattice.Bridge.BoseCloud.Cubic.Local
