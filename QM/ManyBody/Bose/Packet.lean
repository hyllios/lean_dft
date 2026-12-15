/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Bose.MeanField
import QM.Finite.Ensemble.TrialEnergy

/-!
# Number packets for the interacting Bose mode

## Main results

* `packet_norm` and `packet_energy` control a block of consecutive occupations.
* `upper` gives the finite-volume error at positive temperature.
-/

namespace QM.ManyBody.Bose.Repulsive
open Matrix QM.Finite Filter Topology
open scoped Matrix.Norms.L2Operator ComplexOrder
noncomputable section

def packet (k m : ℕ) : Idx k → ℂ :=
  fun i => if i.val ∈ Finset.Ico m (m + k) then 1 else 0

variable {k m : ℕ}

private lemma packet_sum (hc : m + k ≤ k ^ 4 + 1) (u : Idx k → ℂ)
    (f : ℕ → ℂ) (hf : ∀ i : Idx k, i.val ∈ Finset.Ico m (m + k) → u i = f i.val) :
    star (packet k m) ⬝ᵥ u = ∑ n ∈ Finset.Ico m (m + k), f n := by
  let g (n : ℕ) := if n ∈ Finset.Ico m (m + k) then f n else 0
  have he (i : Idx k) : star (packet k m) i * u i = g i.val := by
    by_cases h : i.val ∈ Finset.Ico m (m + k)
    · simp [packet, g, -Finset.mem_Ico, h, hf i h]
    simp [packet, g, -Finset.mem_Ico, h]
  simp only [dotProduct, he]
  rw [Fin.sum_univ_eq_sum_range g]
  unfold g
  rw [← Finset.sum_filter]
  congr 1
  ext n
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  omega

lemma packet_norm (hc : m + k ≤ k ^ 4 + 1) :
    star (packet k m) ⬝ᵥ packet k m = ((k : ℝ) : ℂ) := by
  rw [packet_sum hc _ (fun _ => 1) (by intro i hi; simp [packet, hi])]
  simp

private lemma diag_action (μ : ℝ) (i : Idx k) (hi : i.val ∈ Finset.Ico m (m + k)) :
    ((D k * D k - (μ : ℂ) • D k) *ᵥ packet k m) i =
      ((occupation k i.val ^ 2 - μ * occupation k i.val : ℝ) : ℂ) := by
  rw [D, diagonal_mul_diagonal, ← diagonal_smul, diagonal_sub]
  rw [mulVec, dotProduct, Finset.sum_eq_single i]
  · simp [packet, -Finset.mem_Ico, hi, pow_two]
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

private lemma off_action (hc : m + k ≤ k ^ 4 + 1) (i : Idx k)
    (hi : i.val ∈ Finset.Ico m (m + k)) :
    (A k *ᵥ packet k m) i =
    if i.val + 1 < m + k then (Real.sqrt (occupation k (i.val + 1)) : ℂ) else 0 := by
  rw [mulVec, dotProduct]
  split_ifs with h
  · let j : Idx k := ⟨i.val + 1, by omega⟩
    rw [Finset.sum_eq_single j]
    · simp [A, packet, show j.val = i.val + 1 from rfl, Finset.mem_Ico, h,
        le_trans (Finset.mem_Ico.mp hi).1 (Nat.le_succ _)]
    · intro l _ hl
      have hh : i.val + 1 ≠ l.val := fun e => hl (Fin.ext e.symm)
      simp [A, hh]
    · simp
  apply Finset.sum_eq_zero
  intro l _
  by_cases e : i.val + 1 = l.val
  · have hh : l.val ∉ Finset.Ico m (m + k) := fun he => h (e.symm ▸ (Finset.mem_Ico.mp he).2)
    simp [packet, hh]
  simp [A, e]

variable {x μ h β : ℝ}

private lemma diagonal_bound (hk : 0 < k) (hc : m + k ≤ k ^ 4 + 1)
    (hl : x ^ 2 * k ^ 2 ≤ (m : ℝ)) (hu : (m : ℝ) ≤ x ^ 2 * k ^ 2 + 1)
    (hp : 0 ≤ μ) :
    (star (packet k m) ⬝ᵥ ((D k * D k - (μ : ℂ) • D k) *ᵥ packet k m)).re ≤
      k * ((x ^ 2 + (k : ℝ)⁻¹) ^ 2 - μ * x ^ 2) := by
  rw [packet_sum hc _ (fun n => ((occupation k n ^ 2 - μ * occupation k n : ℝ) : ℂ))
    (diag_action μ), Complex.re_sum]
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  let c := (x ^ 2 + (k : ℝ)⁻¹) ^ 2 - μ * x ^ 2
  calc
    _ ≤ ∑ _n ∈ Finset.Ico m (m + k), c := by
      apply Finset.sum_le_sum
      intro n hn
      obtain ⟨hl', hu'⟩ := Finset.mem_Ico.mp hn
      have he : x ^ 2 ≤ occupation k n :=
        (le_div_iff₀ (by positivity : 0 < (k : ℝ) ^ 2)).mpr (hl.trans (by exact_mod_cast hl'))
      have hf : occupation k n ≤ x ^ 2 + (k : ℝ)⁻¹ := by
        apply (div_le_iff₀ (by positivity : 0 < (k : ℝ) ^ 2)).mpr
        have hnk : (n : ℝ) + 1 ≤ m + (k : ℝ) := by exact_mod_cast hu'
        have ee : (k : ℝ)⁻¹ * (k : ℝ) ^ 2 = k := by field_simp
        rw [add_mul, ee]
        linarith
      rw [Complex.ofReal_re]
      exact sub_le_sub (pow_le_pow_left₀ ((sq_nonneg _).trans he) hf _)
        (mul_le_mul_of_nonneg_left he hp)
    _ = _ := by simp [c, mul_sub]

private lemma off_bound (hk : 0 < k) (hc : m + k ≤ k ^ 4 + 1)
    (hl : x ^ 2 * k ^ 2 ≤ (m : ℝ)) :
    ((k : ℝ) - 1) * x ≤ (star (packet k m) ⬝ᵥ (A k *ᵥ packet k m)).re := by
  rw [packet_sum hc _ (fun n => if n + 1 < m + k then
      (Real.sqrt (occupation k (n + 1)) : ℂ) else 0) (off_action hc), Complex.re_sum]
  have he : m + k = m + (k - 1) + 1 := by omega
  rw [he]
  rw [Finset.sum_Ico_succ_top (by omega)]
  simp only [← he, lt_self_iff_false, ↓reduceIte, Complex.zero_re, add_zero]
  calc
    _ = ∑ _n ∈ Finset.Ico m (m + (k - 1)), x := by
      simp [Nat.cast_sub hk]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro n hn
      obtain ⟨hl', hu'⟩ := Finset.mem_Ico.mp hn
      rw [ite_eq_left (by omega), Complex.ofReal_re]
      apply Real.le_sqrt_of_sq_le
      exact (le_div_iff₀ (by positivity : 0 < (k : ℝ) ^ 2)).mpr
        (hl.trans (by exact_mod_cast (show m ≤ n + 1 by omega)))

lemma packet_energy (hk : 0 < k) (hc : m + k ≤ k ^ 4 + 1)
    (hl : x ^ 2 * k ^ 2 ≤ (m : ℝ)) (hu : (m : ℝ) ≤ x ^ 2 * k ^ 2 + 1)
    (hp : 0 ≤ μ) (hh : 0 ≤ h) :
    (star (packet k m) ⬝ᵥ (energy k μ h *ᵥ packet k m)).re ≤
      k * ((x ^ 2 + (k : ℝ)⁻¹) ^ 2 - μ * x ^ 2) - 2 * h * (k - (1 : ℝ)) * x := by
  let u := packet k m
  have he : (star u ⬝ᵥ ((A k)ᴴ *ᵥ u)).re = (star u ⬝ᵥ (A k *ᵥ u)).re := by
    rw [Matrix.star_dotProduct u ((A k)ᴴ *ᵥ u), star_mulVec, conjTranspose_conjTranspose,
      ← dotProduct_mulVec]
    simp
  unfold energy
  rw [sub_mulVec, smul_mulVec, add_mulVec, dotProduct_sub, dotProduct_smul,
    dotProduct_add, smul_eq_mul, Complex.sub_re, Complex.re_ofReal_mul, Complex.add_re, he]
  apply sub_le_sub (diagonal_bound hk hc hl hu hp)
  linarith [mul_le_mul_of_nonneg_left (off_bound hk hc hl) hh]

private lemma entropy (hk : 0 < k) :
    Real.log (Fintype.card (Idx k)) ≤ 8 * k := by
  simp only [Idx, Fintype.card_fin, Nat.cast_add, Nat.cast_pow, Nat.cast_one]
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hl : (k : ℝ) ^ 4 + 1 ≤ (2 * k : ℝ) ^ 4 := by
    nlinarith [one_le_pow₀ hk' (n := 4)]
  apply (Real.log_le_log (by positivity) hl).trans
  rw [Real.log_pow]
  norm_num
  linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * k by positivity)]

/-- The box size needed for the trial packet is independent of the chemical potential. -/
theorem upper_uniform (hb : 0 < β) (hh : 0 ≤ h) (x : ℝ) :
    ∀ᶠ k : ℕ in atTop, ∀ μ : ℝ, 0 ≤ μ → excess k β μ h x ≤
      (2 * x ^ 2 + 2 * h * x + 8 / β + (k : ℝ)⁻¹) * (k : ℝ)⁻¹ := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (x ^ 2 + 1)),
    eventually_ge_atTop (1 : ℕ)] with k hkc hk μ hp
  let m := ⌈x ^ 2 * (k : ℝ) ^ 2⌉₊
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hu : (m : ℝ) ≤ x ^ 2 * k ^ 2 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hl : x ^ 2 * k ^ 2 ≤ (m : ℝ) := Nat.le_ceil _
  have hc : m + k ≤ k ^ 4 + 1 := by
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hh1 : (k : ℝ) ≤ k ^ 2 := by nlinarith
    have hh2 : x ^ 2 + 1 ≤ (k : ℝ) ^ 2 := hkc.trans hh1
    have hh3 : (m : ℝ) + k ≤ (k : ℝ) ^ 4 + 1 := by
      nlinarith [mul_le_mul_of_nonneg_right hh2 (sq_nonneg (k : ℝ))]
    exact_mod_cast hh3
  have he := gibbs_trial (hermitian k μ h) (show 0 < β * (k : ℝ) ^ 2 by positivity)
    hk' (packet_norm hc)
  have ht := add_le_add (div_le_div_of_nonneg_right (packet_energy hk hc hl hu hp hh) hk'.le)
    (div_le_div_of_nonneg_right (entropy hk) (by positivity : 0 ≤ β * (k : ℝ) ^ 2))
  unfold excess ρ minimum
  refine (sub_le_sub (he.trans ht) (le_refl _)).trans_eq ?_
  field_simp
  ring

theorem upper (hb : 0 < β) (hp : 0 ≤ μ) (hh : 0 ≤ h) (x : ℝ) :
    ∀ᶠ k : ℕ in atTop, excess k β μ h x ≤
      (2 * x ^ 2 + 2 * h * x + 8 / β + (k : ℝ)⁻¹) * (k : ℝ)⁻¹ :=
  (upper_uniform hb hh x).mono fun _ hk ↦ hk μ hp

end
end QM.ManyBody.Bose.Repulsive
