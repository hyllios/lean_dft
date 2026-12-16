/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.UniformGas.Rounded

/-!
# Reduction to finite arrays of constant-density cubes

## Main results

* `grid_reduction` reduces the matching lower bound to the local-density
  limit on fixed arrays with positive integer mean populations per cell.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Real Topology
open QM.ManyBody.Localization.Interface

namespace QM.ManyBody.UniformGas

/-- Local-density limit in the original coordinates. -/
def LocalLimit (ρ : X → ℝ) :=
  Tendsto (normalized ρ) atTop (𝓝 (bulk * (∫ x, ρ x ^ (4 / 3 : ℝ))))

/-- The classical local-density conjecture for bounded, boundedly supported
profiles continuous almost everywhere. -/
def ClassicalLDA : Prop :=
  ∀ ρ : X → ℝ, Profile ρ → Bornology.IsBounded (Function.support ρ) →
    (∀ᵐ x, ContinuousAt ρ x) → LocalLimit ρ

/-- Only one fixed grid and list of mean populations at a time. -/
def ArrayLimit : Prop :=
  ∀ (d : ℝ) (F : Finset Index) (m : Index → ℕ), 0 < d → (∀ i ∈ F, 0 < m i) →
    LocalLimit (arrayDensity d F m)

variable {ρ f : X → ℝ} {a s : ℝ}

private lemma dense_le_ceil (g : Profile f) (h : ∀ x, ρ x ≤ s * f x) (n : ℕ) :
    dense ρ n ≤ dense f ⌈s * n⌉₊ := by
  rw [dense, dense, measure, measure]
  have hi : measure ρ ≤ ENNReal.ofReal s • measure f := by
    rw [measure, measure, ← withDensity_smul _ g.measurable.ennreal_ofReal]
    apply withDensity_mono
    filter_upwards with x
    rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul' (g.nonneg x)]
    exact ENNReal.ofReal_le_ofReal (h x)
  change (n : ℝ≥0∞) • measure ρ ≤ (⌈s * n⌉₊ : ℝ≥0∞) • measure f
  have he : (n : ℝ≥0∞) * ENNReal.ofReal s ≤ (⌈s * n⌉₊ : ℝ≥0∞) := by
    simpa only [mul_comm s, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      using ENNReal.ofReal_le_ofReal (Nat.le_ceil (s * n))
  intro B
  have hu := mul_le_mul_right (hi B) (n : ℝ≥0∞)
  simp only [smul_apply, smul_eq_mul, ← mul_assoc] at hu ⊢
  exact hu.trans (mul_le_mul_left he _)

private lemma scaled_limit (g : Profile f) (hg : LocalLimit f) (hs : 0 < s) :
    Tendsto (fun n : ℕ ↦ search (dense f ⌈s * n⌉₊) / (n : ℝ) ^ (4 / 3 : ℝ)) atTop
      (𝓝 (bulk * (∫ x, (s * f x) ^ (4 / 3 : ℝ)))) := by
  have ht := tendsto_natCast_atTop_atTop.const_mul_atTop hs
  have hu := (tendsto_nat_ceil_div_atTop.comp ht).mul_const s
  rw [one_mul] at hu
  have hl := (hg.comp (tendsto_nat_ceil_atTop.comp ht)).mul
    (hu.rpow_const (p := 4 / 3) (.inr (by norm_num)))
  simp_rw [Real.mul_rpow hs.le (g.nonneg _), integral_const_mul]
  rw [← mul_assoc, mul_right_comm bulk]
  apply hl.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  let k := ⌈s * n⌉₊
  have hk : 0 < k := Nat.ceil_pos.mpr (by positivity)
  change search (dense f k) / (k : ℝ) ^ (4 / 3 : ℝ) *
    ((k : ℝ) / (s * n) * s) ^ (4 / 3 : ℝ) = search (dense f k) / (n : ℝ) ^ (4 / 3 : ℝ)
  rw [show (k : ℝ) / (s * n) * s = k / (n : ℝ) by field_simp,
    Real.div_rpow (by positivity) (by positivity)]
  field_simp

lemma ArrayLimit.lower (H : ArrayLimit) (h : Profile ρ)
    (hs : Bornology.IsBounded (Function.support ρ)) (ht : ∀ᵐ x, ContinuousAt ρ x)
    (ha : a < bulk * (∫ x, ρ x ^ (4 / 3 : ℝ))) :
    ∀ᶠ n in atTop, a < normalized ρ n := by
  obtain ⟨d, F, m, hd, hm, hi, he⟩ := array_majorant h hs ht ha
  have g := array_profile hd F m
  have hu := scaled_limit g (H d F m hd hm) (by positivity : 0 < d ^ 4)
  filter_upwards [hu.eventually (lt_mem_nhds he)] with n hn
  exact hn.trans_le (div_le_div_of_nonneg_right
    (antitone (h.available n) (g.available _) (dense_le_ceil g hi n)) (by positivity))

/-- The hard direction needs no uniformity of the convergence in the array data. -/
theorem grid_reduction : ClassicalLDA ↔ ArrayLimit := by
  constructor
  · intro H d F m hd _
    exact H _ (array_profile hd F m) (array_bounded hd F m) (array_continuous hd F m)
  · intro H ρ h hs ht
    exact tendsto_order.mpr ⟨fun _ ha ↦ H.lower h hs ht ha, fun _ hb ↦ high_density h hb⟩

end QM.ManyBody.UniformGas
end
