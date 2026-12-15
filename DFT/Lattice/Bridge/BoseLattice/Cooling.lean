/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.BoseLattice.Inverse

/-!
# Cooling a stable Bose reference at fixed data

## Main results

* `gap_bounds` bounds the lowest energy above and below by multiples of temperature.
* `cooling` shows it vanishes on cooling, for arbitrary fixed hopping.
-/

namespace DFT.Lattice.Bridge.BoseLattice

open Matrix Matrix.Spectral QM.ManyBody.BoseMode BoseMode Filter Topology
open scoped ComplexOrder
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {T A : Matrix ι ι ℂ} {β : ℝ} {d : ι → ℝ}

/-- Smallest normal-mode energy. -/
def lowest (hA : A.IsHermitian) := Finset.univ.inf' Finset.univ_nonempty hA.eigenvalues

lemma gap_bounds (hb : 0 < β) (ha : A.PosDef) (he : site (cfc (depletion β) A) = d)
    (i : ι) :
    gap β (∑ j, d j) ≤ lowest ha.isHermitian ∧ lowest ha.isHermitian ≤ gap β (d i) := by
  let hA := ha.isHermitian
  have hd (j : ι) : 0 < d j := he ▸ site_pos ha hb j
  have hp (k : ι) : 0 < depletion β (hA.eigenvalues k) :=
    inv_pos.mpr (depletion_den_pos hb (ha.eigenvalues_pos k))
  have hs : 0 < ∑ j, d j := Finset.sum_pos (fun j _ ↦ hd j) Finset.univ_nonempty
  constructor
  · apply Finset.le_inf'
    intro k _
    by_contra! h
    have hh := depletion_lt hb (ha.eigenvalues_pos k) h
    rw [← (inverse_depletion hb hs).mpr rfl] at hh
    exact hh.not_ge (mode_le_total hA hp he k)
  · by_contra! h
    obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty hA.eigenvalues
    have hl : depletion β (hA.eigenvalues k) < d i := by
      have hh := depletion_lt hb (gap_pos hb (hd i)) (h.trans_eq hk)
      rwa [← (inverse_depletion hb (hd i)).mpr rfl] at hh
    have hw : ∑ j, ‖(hA.eigenvectorBasis j).ofLp i‖ ^ 2 = 1 := by
      simpa [site, cfc_const_one ℝ A hA.isSelfAdjoint] using
        (site_expansion hA (fun _ ↦ 1) i).symm
    apply hl.not_ge
    calc
      d i = site (cfc (depletion β) A) i := congrFun he.symm i
      _ = _ := site_expansion hA _ _
      _ ≤ ∑ j, depletion β (hA.eigenvalues k) * ‖(hA.eigenvectorBasis j).ofLp i‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro j hj
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        rcases (hk.symm.trans_le (Finset.inf'_le hA.eigenvalues hj)).eq_or_lt with heq | hlt
        · rw [heq]
        · exact (depletion_lt hb (ha.eigenvalues_pos k) hlt).le
      _ = depletion β (hA.eigenvalues k) := by rw [← Finset.mul_sum, hw, mul_one]

/-- Every family of exact thermal fits at the same target data loses its gap. -/
theorem cooling (hT : T.IsHermitian) {n : ι → ℝ} {φ : ι → ℂ}
    {p : ℝ → (ι → ℝ) × (ι → ℂ)}
    (h : ∀ β : ℝ, 0 < β → Thermal T β n φ (p β)) :
    Tendsto (fun β ↦ lowest (hermitian hT (p β).1)) atTop (𝓝 0) := by
  let d (i : ι) := n i - ‖φ i‖ ^ 2
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hg (x : ℝ) : Tendsto (fun β ↦ gap β x) atTop (𝓝 0) :=
    tendsto_id.const_div_atTop (Real.log (1 + x⁻¹))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hg (∑ j, d j)) (hg (d i)) ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with β hb
    obtain ⟨⟨ha, he⟩, _⟩ := (thermal_iff hb).mp (h β hb)
    exact (gap_bounds hb ha he i).1
  · filter_upwards [eventually_gt_atTop 0] with β hb
    obtain ⟨⟨ha, he⟩, _⟩ := (thermal_iff hb).mp (h β hb)
    exact (gap_bounds hb ha he i).2

end
end DFT.Lattice.Bridge.BoseLattice
