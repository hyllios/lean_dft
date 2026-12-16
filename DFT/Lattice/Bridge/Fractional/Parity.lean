/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Fractional.Hull

/-!
# Exclusion of odd sectors by attraction

Above the optimal even chord, every odd sector pays the same
positive cost. A further cost comes from extending the support
across half filling.

## Main results

* `odd_cost` quantifies the penalty for any odd probability.
* `skip` excludes both odd sectors from every optimal mixture.
-/

namespace DFT.Lattice.Bridge.Fractional

noncomputable section
open Real KohnSham HubbardDimer

variable {t U θ ν : ℝ}

lemma interpolation (ht : 0 < t) (hu : U < 0) (hn : ν ∈ Set.Icc (0 : ℝ) 4) :
    numberEnsembleEnergy (table t U) ν =
      E0 t U / 2 * ν + (U - E0 t U) * max (ν - 2) 0 := by
  rcases le_total ν 2 with h|h
  · have hh := left_pair ht hu (show ν / 2 ∈ Set.Icc (0 : ℝ) 1 from
      ⟨by linarith [hn.1],by linarith⟩)
    rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at hh
    rw [hh,max_eq_right (by linarith : ν - 2 ≤ 0)]
    ring
  have hh := right_pair ht hu (show (ν - 2) / 2 ∈ Set.Icc (0 : ℝ) 1 from
    ⟨by linarith,by linarith [hn.2]⟩)
  rw [show 2 + 2 * ((ν - 2) / 2) = ν by ring] at hh
  rw [hh,max_eq_left (by linarith : 0 ≤ ν - 2)]
  ring

theorem odd_cost (ht : 0 < t) (hu : U < 0) (p : Fin 5 → ℝ)
    (hp : ∀ k, 0 ≤ p k) (hs : ∑ k, p k = 1) (hm : ∑ k, p k * k.val = ν) :
    numberEnsembleEnergy (table t U) ν + saving t U * (p 1 + p 3) ≤
      ∑ k, p k * table t U k := by
  have h0 := hp 0
  have h1 := hp 1
  have h2 := hp 2
  have h3 := hp 3
  have h4 := hp 4
  norm_num [Fin.sum_univ_succ] at hs hm
  have hn : ν ∈ Set.Icc (0 : ℝ) 4 := ⟨by linarith,by linarith⟩
  have hh : max (ν - 2) 0 ≤ p 3 + 2 * p 4 := max_le (by linarith) (by linarith)
  have he := mul_le_mul_of_nonneg_left hh (attraction ht hu).2.1.le
  rw [interpolation ht hu hn,saving]
  norm_num [Fin.sum_univ_succ,table]
  rw [← hm] at *
  linarith only [he]

theorem skip (ht : 0 < t) (hu : U < 0) (p : Fin 5 → ℝ)
    (hp : ∀ k, 0 ≤ p k) (hs : ∑ k, p k = 1) (hm : ∑ k, p k * k.val = ν)
    (he : ∑ k, p k * table t U k = numberEnsembleEnergy (table t U) ν) :
    p 1 = 0 ∧ p 3 = 0 := by
  have hh := odd_cost ht hu p hp hs hm
  rw [he] at hh
  have hf : p 1 + p 3 ≤ 0 := nonpos_of_mul_nonpos_right
    (by linarith only [hh] : saving t U * (p 1 + p 3) ≤ 0) (attraction ht hu).1
  constructor <;> linarith [hp 1,hp 3]

end

end DFT.Lattice.Bridge.Fractional
