/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.LinearCombination

/-!
# Quadratic loss of idempotence in the paired sector

## Main results

* `defect_eq_det_sq` identifies both occupation defects with the squared determinant.
* `interaction_identity` evaluates that determinant from the four eigenvalue equations.
* `quadratic_onset` computes the positive second-order coefficient along an eigenbranch.
-/

namespace DFT.Lattice.Bridge.PairedSites

open Filter Topology Matrix
noncomputable section

/-- Paired block of the two-site Hamiltonian in the order vacuum, A, B, AB.
The interaction contributes only on AB, where both site counts are two. -/
def pairedBlock (t : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, -1, -1, 0; -1, -5 / 2, 0, -1; -1, 0, -10 / 3, -1; 0, -1, -1, -35 / 6 + 25 / 12 * t]

def defectA (a b c d : ℝ) := (b ^ 2 + d ^ 2) * (1 - (b ^ 2 + d ^ 2)) - (a * b + c * d) ^ 2

def defectB (a b c d : ℝ) := (c ^ 2 + d ^ 2) * (1 - (c ^ 2 + d ^ 2)) - (a * c + b * d) ^ 2

/-- For a normalized state both defects measure the same determinant. -/
theorem defect_eq_det_sq {a b c d : ℝ} (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1) :
    defectA a b c d = (a * d - b * c) ^ 2 ∧ defectB a b c d = (a * d - b * c) ^ 2 := by
  unfold defectA defectB
  rw [← h]
  constructor <;> ring

/-- Contract the four eigenvalue equations with the cofactors of the amplitude matrix. -/
theorem interaction_identity {a b c d E t : ℝ}
    (h : pairedBlock t *ᵥ ![a, b, c, d] = E • ![a, b, c, d]) :
    (2 * E + 35 / 6) * (a * d - b * c) = 25 / 12 * t * a * d := by
  have ha := congrFun h 0
  have hb := congrFun h 1
  have hc := congrFun h 2
  have hd := congrFun h 3
  simp [pairedBlock, mulVec, dotProduct, Fin.sum_univ_four] at ha hb hc hd
  linear_combination -d * ha + c * hb + b * hc - a * hd

/-- Both defects start quadratically on any continuous normalized real eigenbranch
with nonzero endpoint amplitudes and a nonvanishing energy denominator at zero. -/
theorem quadratic_onset {a b c d E : ℝ → ℝ}
    (ha : ContinuousAt a 0) (hd : ContinuousAt d 0) (hE : ContinuousAt E 0)
    (hn : ∀ᶠ t in 𝓝 0, a t ^ 2 + b t ^ 2 + c t ^ 2 + d t ^ 2 = 1)
    (he : ∀ᶠ t in 𝓝 0, pairedBlock t *ᵥ ![a t, b t, c t, d t] =
      E t • ![a t, b t, c t, d t])
    (hx : a 0 * d 0 ≠ 0) (hg : 2 * E 0 + 35 / 6 ≠ 0) :
    let L := (25 * a 0 * d 0 / (12 * (2 * E 0 + 35 / 6))) ^ 2
    0 < L ∧
    Tendsto (fun t => defectA (a t) (b t) (c t) (d t) / t ^ 2) (𝓝[≠] 0) (𝓝 L) ∧
    Tendsto (fun t => defectB (a t) (b t) (c t) (d t) / t ^ 2) (𝓝[≠] 0) (𝓝 L) := by
  let den := fun t => 2 * E t + 35 / 6
  let f := fun t => (25 * a t * d t / (12 * den t)) ^ 2
  have hden : ContinuousAt den 0 := (continuousAt_const.mul hE).add continuousAt_const
  have hcont : ContinuousAt f 0 :=
    (((continuousAt_const.mul ha).mul hd).div (continuousAt_const.mul hden)
      (mul_ne_zero (by norm_num) hg)).pow 2
  have hl := hcont.continuousWithinAt (s := ({0} : Set ℝ)ᶜ)
  have heq : ∀ᶠ t in 𝓝[≠] 0,
      f t = defectA (a t) (b t) (c t) (d t) / t ^ 2 ∧
      f t = defectB (a t) (b t) (c t) (d t) / t ^ 2 := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hn, nhdsWithin_le_nhds he,
      nhdsWithin_le_nhds (hden.eventually_ne hg)] with t ht hu hv hw
    change t ≠ 0 at ht
    obtain ⟨h₁, h₂⟩ := defect_eq_det_sq hu
    have hh := interaction_identity hv
    change den t * _ = _ at hh
    rw [h₁, h₂, and_self, ← div_pow]
    unfold f
    congr 1
    field_simp
    linear_combination -12 * hh
  refine ⟨?_, hl.tendsto.congr' (heq.mono fun _ h => h.1),
    hl.tendsto.congr' (heq.mono fun _ h => h.2)⟩
  apply sq_pos_of_ne_zero
  rw [mul_assoc 25]
  exact div_ne_zero (mul_ne_zero (by norm_num) hx) (mul_ne_zero (by norm_num) hg)

end

end DFT.Lattice.Bridge.PairedSites
