/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Lattice.Order.Grouped.Tail
import QM.ManyBody.Lattice.Order.Scale

/-!
# Ordering from grouped supports and sparse slices

## Main results

* An explicit sufficient inverse temperature of
  (45 + (128/63) log(1/Δ)) / Δ for a quarter spin per site.
-/
namespace QM.ManyBody.XXZ.Order
open QM.ManyBody.Ising Finset Real
open scoped Matrix.Norms.Operator
noncomputable section

variable {N : ℕ} {β Δ : ℝ}

private lemma four (s : Finset Edge) (hs : s.Nonempty)
    (hb : 0 < β) (hd : 0 < Δ) : activity N β Δ s ≤ mass N β Δ 4 s := by
  refine (no_empty N hb hd hs).trans_eq ?_
  apply coef_congr
  intro u _
  have he : states (wall (N := N)) 1 u = states wall 4 u := by
    ext i
    simp only [states, mem_filter, mem_univ, true_and]
    by_cases h : i.val.Nonempty
    · have hp : 4 ≤ (wall i).card := perimeter h
      simp only [hp, show 1 ≤ (wall i).card by omega]
    · simp [wall, not_nonempty_iff_eq_empty.mp h, walls, frame]
  rw [part_eq, part_eq]
  exact congrArg (fun T : Finset (Basis N) =>
    Matrix.trace (NormedSpace.exp (sub (generator N β Δ) T))) he

theorem paid_activity {x d : ℝ} (N : ℕ) (p : Point) (h : Paid β Δ x d 4) :
    ∑ s ∈ clusters N p, activity N β Δ s ≤ exp (-d) / 4 := by
  classical
  refine le_trans ?_ (paid_mass N p h)
  exact sum_le_sum fun s hs => four s (Around.nonempty (p := p) (mem_filter.mp hs).2.2)
    (zero_lt_one.trans_le h.cold) (h.pos.trans_le h.tilt)

/-- Use one eighth of the original travel parameter. -/
theorem refined_activity (N : ℕ) (p : Point) (hd : 0 < Δ) (hu : Δ ≤ 1)
    (ht : 45 - 128 / 63 * log Δ ≤ β * Δ) :
    ∑ s ∈ clusters N p, activity N β Δ s ≤
      exp (-(63 / 32 * (β * Δ - 45) + 4 * log Δ)) / 4 := by
  have hn := log_nonpos hd.le hu
  have hb : 1 ≤ β := by
    by_contra! h
    linarith [mul_lt_mul_of_pos_right h hd]
  have hl : log (Δ/8) = log Δ - 3 * log 2 := by
    rw [log_div hd.ne' (by norm_num), show (8:ℝ) = 2^3 by norm_num, log_pow]
    norm_num
  apply paid_activity (x := Δ/8)
  refine ⟨hb, by positivity, by linarith, hu, by decide, ?_, ?_⟩
  · unfold margin
    linarith [log_two_lt_d9]
  · unfold overhead margin
    norm_num
    linarith [log_two_lt_d9]

end
end QM.ManyBody.XXZ.Order

namespace QM.ManyBody.XXZ
noncomputable section

/-- Explicit over the full weak-axis range. -/
theorem refined_saturation {β Δ : ℝ} (hd : 0 < Δ) (hu : Δ ≤ 1)
    (ht : 45 - 128 / 63 * Real.log Δ ≤ β * Δ) :
    1 / 2 - Real.exp (-(63 / 32 * (β * Δ - 45) + 4 * Real.log Δ)) / 4 ≤
      freeSpontaneous β Δ := by
  have hp := pos_of_mul_pos_left
    (by linarith [Real.log_nonpos hd.le hu] : 0 < β * Δ) hd.le
  apply remove_pins hd hp
  intro N p
  linarith [(Order.history_peierls N p hp hd).trans (Order.refined_activity N p hd hu ht)]

theorem refined_quarter_bounds {Δ : ℝ} (hd : 0 < Δ) (hu : Δ ≤ 1) :
    -Real.log (18 * Δ) / 918 ≤ quarterBeta Δ ∧
    quarterBeta Δ ≤ (45 - 128 / 63 * Real.log Δ) / Δ := by
  let β := (45 - 128 / 63 * Real.log Δ) / Δ
  have hp : 0 < β := div_pos (by linarith [Real.log_nonpos hd.le hu]) hd
  have ht : 45 - 128 / 63 * Real.log Δ ≤ β * Δ := (div_le_iff₀ hd).mp le_rfl
  have he := Real.exp_le_one_iff.mpr
    (show -(63 / 32 * (β * Δ - 45) + 4 * Real.log Δ) ≤ 0 by linarith)
  have hh : 1 / 4 ≤ freeSpontaneous β Δ := by linarith [refined_saturation hd hu ht]
  exact ⟨(quarter_bounds hd hu).1, csInf_le ⟨0, fun _ h => h.1.le⟩ ⟨hp, hh⟩⟩

end
end QM.ManyBody.XXZ
