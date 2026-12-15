/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.BoseLattice.FluxLattice

/-!
# The branch below the magnetic degeneracy

## Main results

* `branch` gives a uniform potential with fixed onsite pairing for each
  squeeze ratio between zero and one half.
-/

namespace DFT.Lattice.Bridge.BoseLattice.Paired.Flux

open Matrix Matrix.Spectral Complex
open scoped InnerProductSpace ComplexConjugate ComplexOrder
noncomputable section

def shift (t : ℝ) := (1 + t ^ 2) / (2 * t)
def depletion (t : ℝ) := t ^ 2 / (1 - t ^ 2)

lemma bounds {t : ℝ} (ht : 0 < t) (hl : t < 1 / 2) :
    0 < depletion t ∧ depletion t < 1 / 3 := by
  have hh : t ^ 2 < 1 / 4 := by nlinarith
  have hp : 0 < 1 - t ^ 2 := by linarith
  exact ⟨div_pos (by positivity) hp, (div_lt_iff₀ hp).mpr (by linarith)⟩

theorem branch {t : ℝ} (ht : 0 < t) (hl : t < 1 / 2) (φ : Fin 4 → ℂ) :
    ∃ η, Fits (field hop (fun _ ↦ shift t)) (-1) η (fun i ↦ ‖φ i‖ ^ 2 + depletion t) φ := by
  let c := 3 / (4 * (1 - t ^ 2))
  let r := 1 / (2 * t)
  have hh : 0 < 1 - t ^ 2 := by nlinarith
  have hc : 0 < c := by unfold c; positivity
  have hr : c < r := by
    apply (div_lt_div_iff₀ (by positivity : 0 < 4 * (1 - t ^ 2)) (by positivity : 0 < 2 * t)).mpr
    nlinarith
  let K := ((r - c : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) + (c : ℂ) • weight
  have hk : K.PosDef := (PosDef.one.smul (zero_lt_real.mpr (sub_pos.mpr hr))).add_posSemidef
    (positive.smul (zero_le_real.mpr hc.le))
  have hd (i : Fin 4) : K i i = r := by
    have hz := skew i i
    simp [K, weight]
    linear_combination (c : ℂ) / 6 * hz
  have ho (i j : Fin 4) (h : i ≠ j) : K i j = (c : ℂ) / 3 * B i j := by
    simp [K, weight, h]
    ring
  have hn : normal K (fun _ ↦ t) = field hop (fun _ ↦ shift t) := by
    ext i j
    by_cases h : i = j
    · subst j
      have hz : B i i = 0 := by linear_combination (1 / 2 : ℂ) * skew i i
      simp [normal, hd, hop, field, hz, shift, r]
      field_simp
    · have he : (c : ℂ) * (1 - (t : ℂ) ^ 2) = 3 / 4 := by
        have he : c * (1 - t ^ 2) = 3 / 4 := by unfold c; field_simp
        simpa using congrArg Complex.ofReal he
      simp [normal, ho i j h, ho j i (Ne.symm h), skew i j, hop, field, h]
      linear_combination B i j / 3 * he
  have hp : pairing K (fun _ ↦ t) = -1 := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [pairing, hd, r]
      field_simp
      ring
    · simp [pairing, ho i j h, ho j i (Ne.symm h), skew i j, h]
  have hf := factorized hk (fun _ ↦ ht.le) (fun _ ↦ by linarith : ∀ _ : Fin 4, t < 1) φ
  rw [hn, hp] at hf
  exact ⟨_, hf⟩

/-- Invert the depletion before reaching the zero modes. -/
theorem subcritical (φ : Fin 4 → ℂ) {d : ℝ} (hd : 0 < d) (hu : d < 1 / 3) :
    ∃ (v : Fin 4 → ℝ) (η : Fin 4 → ℂ),
      Fits (field hop v) (-1) η (fun i ↦ ‖φ i‖ ^ 2 + d) φ := by
  obtain ⟨hp, hl, he⟩ := BoseMode.Squeezed.inverse_strength hd.le
  let t := BoseMode.Squeezed.strength d
  change depletion t = d at he
  have ht : 0 < t := by
    refine lt_of_le_of_ne hp ?_
    intro h
    change 0 = t at h
    simp [depletion, ← h] at he
    linarith
  have hh : t < 1 / 2 := by
    have hh : t < 1 := hl
    have hb := (div_lt_iff₀ (by nlinarith : 0 < 1 - t ^ 2)).mp (he.trans_lt hu)
    nlinarith
  obtain ⟨η, hf⟩ := branch ht hh φ
  rw [he] at hf
  exact ⟨_, η, hf⟩

/-- The sum of the four potentials can get arbitrarily close to five
from above, and is unbounded as the depletion tends to zero. -/
lemma shifts {s : ℝ} (hs : 4 < s) :
    ∃ t, 0 < t ∧ t < 1 / 2 ∧ s < 4 * shift t ∧ 4 * shift t < s + 1 := by
  have hp : 0 < s := by linarith
  let t := 2 / s
  have ht : 0 < t := by unfold t; positivity
  have hl : t < 1 / 2 := (div_lt_iff₀ hp).mpr (by linarith)
  have he : 4 * shift t = s + 2 * t := by
    unfold shift t
    field_simp
    ring
  exact ⟨t, ht, hl, by linarith, by linarith⟩

end
end DFT.Lattice.Bridge.BoseLattice.Paired.Flux
