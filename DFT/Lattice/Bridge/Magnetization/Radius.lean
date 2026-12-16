/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Magnetization.Phase

/-!
# An upper bound for the transverse moment of any ensemble

Average the squared coherence bound before fixing the total
magnetization. This allows different magnetizations in different
members of the ground ensemble.

## Main results

* `disk_bound` bounds all finite ground ensembles at the upper crossing.
-/

namespace DFT.Lattice.Bridge.Magnetization

noncomputable section
open Real SpinBreaking
open scoped ComplexConjugate

variable {t U h g : ℝ} {s : Sector}

variable {ι : Type*} [Fintype ι] {a : ι → ℝ}

lemma mean_sq (ha : ∀ i, 0 ≤ a i) (hn : ∑ i, a i = 1) (u : ι → ℝ) :
    (∑ i, a i * u i) ^ 2 ≤ ∑ i, a i * u i ^ 2 := by
  let m := ∑ i, a i * u i
  calc
    _ = ∑ i, (2 * m * (a i * u i) - m ^ 2 * a i) := by
      rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,hn]
      change m ^ 2 = 2 * m * m - m ^ 2 * 1
      ring
    _ ≤ _ := Finset.sum_le_sum fun i _ => by nlinarith [mul_nonneg (ha i) (sq_nonneg (u i - m))]

lemma mean_norm (ha : ∀ i, 0 ≤ a i) (hn : ∑ i, a i = 1) (w : ι → ℂ) :
    ‖∑ i, (a i : ℂ) * w i‖ ^ 2 ≤ ∑ i, a i * ‖w i‖ ^ 2 := by
  have hh : ‖∑ i, (a i : ℂ) * w i‖ ≤ ∑ i, a i * ‖w i‖ := by
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    exact Finset.sum_congr rfl fun i _ => by rw [norm_mul,Complex.norm_real,
      Real.norm_of_nonneg (ha i)]
  exact (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans (mean_sq ha hn (fun i => ‖w i‖))

def Disk (t U h M : ℝ) (w : ℂ) : Prop :=
  M ∈ Set.Icc (0 : ℝ) 1 ∧ 2 * mixing t U h * ‖w‖ ^ 2 ≤ M * (1 - M)

theorem disk_bound (ht : 0 < t) (hu : 0 < U) (ha : ∀ i, 0 ≤ a i)
    (hn : ∑ i, a i = 1) (v : ι → Sector) (hv : ∀ i, Upper t U h (v i)) :
    Disk t U h (∑ i, a i * total (v i)) (∑ i, (a i : ℂ) * coherence (v i)) := by
  have hi (i : ι) := (crossing_data ht hu (hv i)).1
  have he (i : ι) := (crossing_data ht hu (hv i)).2.1
  refine ⟨⟨Finset.sum_nonneg fun i _ => mul_nonneg (ha i) (hi i).1,
    (Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (ha i) (hi i).2).trans_eq hn⟩,?_⟩
  have hw := mean_norm ha hn (fun i => coherence (v i))
  have hm := mean_sq ha hn (fun i => total (v i))
  have hp := mix_positive t U h
  have hx : 2 * mixing t U h * (∑ i, a i * ‖coherence (v i)‖ ^ 2) =
      (∑ i, a i * total (v i)) - ∑ i, a i * total (v i) ^ 2 := by
    rw [Finset.mul_sum,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_left_comm,he]
    ring
  exact (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 2 * mixing t U h)).trans
    (by rw [hx]; nlinarith)

end

end DFT.Lattice.Bridge.Magnetization
