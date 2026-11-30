/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Field

/-!
# Boltzmann weights: the classical Gibbs inequality and the zero-temperature limit

For finitely many energies `x_i`, the Boltzmann weights `q_i = e^{-x_i} / Σ_j e^{-x_j}` minimize
`Σ_i r_i (x_i + log r_i)` over probability vectors `r` (the classical Gibbs variational principle),
and as `β → ∞` the weights `e^{-βE_k} / Σ_l e^{-βE_l}` tend to the uniform distribution on the
minimizers of `E`.

## Main results

* `Real.neg_log_sum_exp_le`, `Real.neg_log_sum_exp_eq_iff` (**classical Gibbs inequality**):
  `-log Σ_i e^{-x_i} ≤ Σ_i r_i (x_i + log r_i)`, with equality iff `r_i = e^{-x_i} / Σ_j e^{-x_j}`.
* `Real.tendsto_exp_div_sum_exp_atTop`: `e^{-βE_k} / Σ_l e^{-βE_l} → 1_{E_k = m} / #{l | E_l = m}`,
  where `m = min_l E_l`.
-/

namespace Real

open Filter Topology

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- `e^{-βc} → 1_{c = 0}` as `β → ∞`, for `c ≥ 0`. -/
lemma tendsto_exp_neg_mul_atTop {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun β : ℝ => exp (-β * c)) atTop (𝓝 (if c = 0 then 1 else 0)) := by
  split_ifs with h
  · simp [h]
  · have hc' : 0 < c := lt_of_le_of_ne hc (Ne.symm h)
    have : Tendsto (fun β : ℝ => β * c) atTop atTop := tendsto_id.atTop_mul_const hc'
    exact (tendsto_exp_neg_atTop_nhds_zero.comp this).congr fun β => by simp [neg_mul]

/-- **Zero-temperature limit of Boltzmann weights**: as `β → ∞`,
`e^{-βE_k} / Σ_l e^{-βE_l}` tends to `1 / g` on the `g` minimizers of `E` and to `0` elsewhere. -/
theorem tendsto_exp_div_sum_exp_atTop (E : ι → ℝ) (k : ι) :
    Tendsto (fun β : ℝ => exp (-β * E k) / ∑ l, exp (-β * E l)) atTop
      (𝓝 (if E k = Finset.univ.inf' Finset.univ_nonempty E then
        ((Finset.univ.filter fun l => E l = Finset.univ.inf' Finset.univ_nonempty E).card : ℝ)⁻¹
        else 0)) := by
  classical
  set m := Finset.univ.inf' Finset.univ_nonempty E
  have hm : ∀ l, 0 ≤ E l - m := fun l => sub_nonneg.mpr (Finset.inf'_le _ (Finset.mem_univ l))
  have hshift : ∀ β : ℝ, exp (-β * E k) / ∑ l, exp (-β * E l) =
      exp (-β * (E k - m)) / ∑ l, exp (-β * (E l - m)) := by
    intro β
    have : ∀ l, exp (-β * (E l - m)) = exp (-β * E l) * exp (β * m) := fun l => by
      rw [← exp_add]; ring_nf
    simp_rw [this, ← Finset.sum_mul]
    rw [mul_div_mul_right _ _ (exp_pos _).ne']
  simp_rw [hshift]
  have hnum := tendsto_exp_neg_mul_atTop (hm k)
  have hden : Tendsto (fun β : ℝ => ∑ l, exp (-β * (E l - m))) atTop
      (𝓝 (∑ l, if E l - m = 0 then (1 : ℝ) else 0)) :=
    tendsto_finsetSum _ fun l _ => tendsto_exp_neg_mul_atTop (hm l)
  have hcard : (∑ l, if E l - m = 0 then (1 : ℝ) else 0) =
      ((Finset.univ.filter fun l => E l = m).card : ℝ) := by
    rw [Finset.sum_boole]; simp [sub_eq_zero]
  rw [hcard] at hden
  have hpos : (0 : ℝ) < (Finset.univ.filter fun l => E l = m).card := by
    obtain ⟨l, -, hl⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty E
    exact_mod_cast Finset.card_pos.mpr ⟨l, by simp [m, hl]⟩
  convert hnum.div hden hpos.ne' using 2
  simp only [sub_eq_zero]
  split_ifs <;> simp

/-! ### The classical Gibbs inequality -/

section Gibbs

variable {ι : Type*} [Fintype ι]

/-- The excess `Σ r_i (x_i + log r_i) + log Z` as a sum of nonnegative terms
`r_i log r_i - r_i log q_i - (r_i - q_i)`, `q_i = e^{-x_i} / Z`. -/
private lemma gibbs_excess {r x : ι → ℝ} (h1 : ∑ i, r i = 1) (hZ : 0 < ∑ j, exp (-x j)) :
    ∑ i, r i * (x i + log (r i)) + log (∑ j, exp (-x j)) =
      ∑ i, (r i * log (r i) - r i * log (exp (-x i) / ∑ j, exp (-x j)) -
        (r i - exp (-x i) / ∑ j, exp (-x j))) := by
  set Z := ∑ j, exp (-x j)
  have hq : ∑ i, exp (-x i) / Z = 1 := by rw [← Finset.sum_div, div_self hZ.ne']
  simp only [Finset.sum_sub_distrib, hq, h1, sub_self, sub_zero]
  have : ∀ i, log (exp (-x i) / Z) = -x i - log Z := fun i => by
    rw [log_div (exp_pos _).ne' hZ.ne', log_exp]
  simp_rw [this, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h1, one_mul]
  rw [← sub_eq_zero]
  simp only [mul_add, Finset.sum_add_distrib, mul_neg, Finset.sum_neg_distrib]
  ring

private lemma gibbs_term_nonneg {r q : ℝ} (hr : 0 ≤ r) (hq : 0 < q) :
    0 ≤ r * log r - r * log q - (r - q) := by
  rcases hr.eq_or_lt with rfl | hr
  · simpa using hq.le
  · have := log_le_sub_one_of_pos (div_pos hq hr)
    rw [log_div hq.ne' hr.ne'] at this
    have h2 : r * (log q - log r) ≤ r * (q / r - 1) := mul_le_mul_of_nonneg_left this hr.le
    have h3 : r * (q / r - 1) = q - r := by field_simp
    linarith

private lemma gibbs_term_eq_zero {r q : ℝ} (hr : 0 ≤ r) (hq : 0 < q)
    (h : r * log r - r * log q - (r - q) = 0) : r = q := by
  rcases hr.eq_or_lt with rfl | hr
  · simp at h; linarith
  · by_contra hne
    have := log_lt_sub_one_of_pos (div_pos hq hr) (by
      rw [Ne, div_eq_one_iff_eq hr.ne']; exact Ne.symm hne)
    rw [log_div hq.ne' hr.ne'] at this
    have h2 : r * (log q - log r) < r * (q / r - 1) := mul_lt_mul_of_pos_left this hr
    have h3 : r * (q / r - 1) = q - r := by field_simp
    linarith

/-- **Classical Gibbs inequality**: for a probability vector `r`,
`-log Σ_i e^{-x_i} ≤ Σ_i r_i (x_i + log r_i)`. -/
theorem neg_log_sum_exp_le {r : ι → ℝ} (hr : ∀ i, 0 ≤ r i) (h1 : ∑ i, r i = 1) (x : ι → ℝ) :
    -log (∑ i, exp (-x i)) ≤ ∑ i, r i * (x i + log (r i)) := by
  have hne : Nonempty ι := by
    by_contra h; rw [not_nonempty_iff] at h; simp at h1
  have hZ : 0 < ∑ j, exp (-x j) := Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty
  have := gibbs_excess h1 hZ
  have hpos : 0 ≤ ∑ i, (r i * log (r i) - r i * log (exp (-x i) / ∑ j, exp (-x j)) -
      (r i - exp (-x i) / ∑ j, exp (-x j))) :=
    Finset.sum_nonneg fun i _ => gibbs_term_nonneg (hr i) (div_pos (exp_pos _) hZ)
  linarith

/-- **Equality in the classical Gibbs inequality** holds only for the Boltzmann weights. -/
theorem neg_log_sum_exp_eq_iff {r : ι → ℝ} (hr : ∀ i, 0 ≤ r i) (h1 : ∑ i, r i = 1) (x : ι → ℝ) :
    -log (∑ i, exp (-x i)) = ∑ i, r i * (x i + log (r i)) ↔
      ∀ i, r i = exp (-x i) / ∑ j, exp (-x j) := by
  have hne : Nonempty ι := by
    by_contra h; rw [not_nonempty_iff] at h; simp at h1
  have hZ : 0 < ∑ j, exp (-x j) := Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty
  have hex := gibbs_excess h1 hZ
  constructor
  · intro h
    have hsum : ∑ i, (r i * log (r i) - r i * log (exp (-x i) / ∑ j, exp (-x j)) -
        (r i - exp (-x i) / ∑ j, exp (-x j))) = 0 := by linarith
    rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      gibbs_term_nonneg (hr i) (div_pos (exp_pos _) hZ)] at hsum
    exact fun i => gibbs_term_eq_zero (hr i) (div_pos (exp_pos _) hZ) (hsum i (Finset.mem_univ i))
  · intro h
    have : ∀ i, r i * log (r i) - r i * log (exp (-x i) / ∑ j, exp (-x j)) -
        (r i - exp (-x i) / ∑ j, exp (-x j)) = 0 := fun i => by rw [← h i]; ring
    simp only [this, Finset.sum_const_zero] at hex
    linarith

end Gibbs

end Real
