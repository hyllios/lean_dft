/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Schrodinger.Basis.Cutoff

/-!
# Fourier form domain and cubic projections

## Main results

* `mass_cut` gives convergence of projected masses.
* `lost_eq` identifies the complementary kinetic form with the shell series.
* `high_mass` controls the discarded mass by the discarded kinetic energy.
-/

namespace QM.Schrodinger.Basis.Ritz
open QM.Schrodinger.Kato Filter Topology
noncomputable section

abbrev Vector := Index → ℂ

def weight (n : Index) := ‖wave n‖ ^ 2 / 2

def mass (v : Vector) := ∑' n, ‖v n‖ ^ 2
def kinetic (v : Vector) := ∑' n, weight n * ‖v n‖ ^ 2

def Domain (v : Vector) :=
  Summable (fun n => ‖v n‖ ^ 2) ∧ Summable (fun n => weight n * ‖v n‖ ^ 2)

def Band (K : ℕ) (v : Vector) := ∀ n ∉ box K, v n = 0

def cut (K : ℕ) (v : Vector) : Vector := fun n => if n ∈ box K then v n else 0

def lost (K : ℕ) (v : Vector) := kinetic (cut K v - v)

variable {v p : Vector} {K : ℕ}

lemma weight_nonneg (n : Index) : 0 ≤ weight n := by unfold weight; positivity

lemma mass_nonneg (v : Vector) : 0 ≤ mass v := tsum_nonneg fun _ => sq_nonneg _

lemma kinetic_nonneg (v : Vector) : 0 ≤ kinetic v :=
  tsum_nonneg fun n => mul_nonneg (weight_nonneg n) (sq_nonneg _)

lemma band (K : ℕ) (v : Vector) : Band K (cut K v) := by
  intro n hn
  simp [cut, hn]

lemma Band.domain (hv : Band K v) : Domain v := by
  constructor
  · exact summable_of_ne_finset_zero (s := box K) (by intro n hn; simp [hv n hn])
  exact summable_of_ne_finset_zero (s := box K) (by intro n hn; simp [hv n hn])

lemma Band.residual (hv : Band K v) (hp : Domain p) (z : ℂ) : Domain (v - z • p) := by
  have he : ∀ᶠ n in cofinite, v n = 0 := by
    refine eventually_cofinite.mpr ((box K).finite_toSet.subset ?_)
    exact fun n hn => by_contra fun h => hn (hv n h)
  constructor
  · refine (summable_congr_cofinite ?_).mpr (hp.1.mul_left (‖z‖ ^ 2))
    filter_upwards [he] with n hn
    simp [hn, mul_pow]
  refine (summable_congr_cofinite ?_).mpr (hp.2.mul_left (‖z‖ ^ 2))
  filter_upwards [he] with n hn
  simp [hn, mul_pow, mul_left_comm]

lemma Domain.high (hp : Domain p) (K : ℕ) : Domain (cut K p - p) := by
  simpa using (band K p).residual hp 1

private lemma monotone_box : Monotone box := by
  intro k l h n hn
  exact mem_box.mpr fun i => (mem_box.mp hn i).trans (by omega)

lemma boxes : Tendsto box atTop atTop := by
  refine tendsto_atTop_finset_of_monotone monotone_box fun n => ?_
  refine ⟨Finset.univ.sup (fun i => (n i).natAbs), mem_box.mpr fun i => ?_⟩
  have h := Finset.le_sup (f := fun i => (n i).natAbs) (Finset.mem_univ i)
  rw [← Int.natCast_natAbs]
  exact_mod_cast h

lemma mass_cut (hp : Domain p) : Tendsto (fun K => mass (cut K p)) atTop (𝓝 (mass p)) := by
  refine (hp.1.hasSum.comp boxes).congr fun K => ?_
  unfold mass
  rw [tsum_eq_sum (s := box K) (by intro n hn; simp [cut, hn])]
  apply Finset.sum_congr rfl
  intro n hn
  simp [cut, hn]

lemma lost_le (hp : Domain p) (K : ℕ) : lost K p ≤ kinetic p := by
  refine (hp.high K).2.tsum_le_tsum (fun n => ?_) hp.2
  by_cases hn : n ∈ box K
  · simpa [cut, hn] using mul_nonneg (weight_nonneg n) (sq_nonneg ‖p n‖)
  simp [cut, hn]

lemma lost_le_residual (hv : Band K v) (hp : Domain p) (z : ℂ) :
    ‖z‖ ^ 2 * lost K p ≤ kinetic (v - z • p) := by
  rw [lost, kinetic, ← tsum_mul_left]
  refine ((hp.high K).2.mul_left _).tsum_le_tsum (fun n => ?_) (hv.residual hp z).2
  by_cases hn : n ∈ box K
  · simp only [Pi.sub_apply, cut, hn, ↓reduceIte, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero]
    exact mul_nonneg (weight_nonneg n) (sq_nonneg _)
  simp [cut, hn, hv n hn, mul_pow, mul_left_comm]

def threshold (K : ℕ) := (2 * Real.pi) ^ 2 * (K : ℝ) ^ 2 / 2

lemma threshold_top : Tendsto threshold atTop atTop := by
  unfold threshold
  have h := (tendsto_pow_atTop (α := ℝ) (n := 2) (by decide)).comp tendsto_natCast_atTop_atTop
  exact (h.const_mul_atTop (by positivity)).atTop_div_const (by norm_num)

lemma high_weight {n : Index} (h : n ∉ box K) : threshold K ≤ weight n := by
  rw [mem_box] at h
  push Not at h
  obtain ⟨i, hi⟩ := h
  rw [threshold, weight, wave, norm_smul, mul_pow ‖_‖ ‖_‖, Real.norm_eq_abs, sq_abs,
    EuclideanSpace.norm_sq_eq]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply le_trans _ (Finset.single_le_sum (f := fun j => ‖frequency n j‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  have hl : (K : ℝ) ≤ |(n i : ℝ)| := by exact_mod_cast hi.le
  simpa [frequency, Real.norm_eq_abs] using pow_le_pow_left₀ (by positivity) hl 2

theorem high_mass (hp : Domain p) (K : ℕ) :
    threshold K * mass (cut K p - p) ≤ lost K p := by
  rw [mass, ← tsum_mul_left]
  refine ((hp.high K).1.mul_left _).tsum_le_tsum (fun n => ?_) (hp.high K).2
  by_cases hn : n ∈ box K
  · simp [cut, hn]
  exact mul_le_mul_of_nonneg_right (high_weight hn) (sq_nonneg _)

lemma lost_eq {f : R3 → ℝ} (hp : Domain (coefficient f))
    (hs : Summable (fun j => layer f (K + j))) :
    lost K (coefficient f) = tail f K := by
  let v := cut K (coefficient f) - coefficient f
  let g (n : Index) := weight n * ‖v n‖ ^ 2
  let S (j : ℕ) := ∑ n ∈ box (K + j), g n
  have he (j : ℕ) : layer f (K + j) = S (j + 1) - S j := by
    unfold S
    rw [← Nat.add_assoc, ← Finset.sum_sdiff_eq_sub (monotone_box (Nat.le_succ (K + j)))]
    apply Finset.sum_congr rfl
    intro n hn
    have hh : n ∉ box K := fun h =>
      (Finset.mem_sdiff.mp hn).2 (monotone_box (Nat.le_add_right K j) h)
    simp [g, weight, term, v, cut, hh]
    ring
  have hz : S 0 = 0 := by
    apply Finset.sum_eq_zero
    intro n hn
    simp [g, v, cut, show n ∈ box K from hn]
  have ht := hs.hasSum.tendsto_sum_nat
  change Tendsto _ atTop (𝓝 (tail f K)) at ht
  simp_rw [he, Finset.sum_range_sub, hz, sub_zero] at ht
  have hb : Tendsto (fun n => K + n) atTop atTop := by
    simpa only [add_comm K] using tendsto_add_atTop_nat K
  have ht' : Tendsto S atTop (𝓝 (lost K (coefficient f))) :=
    (hp.high K).2.hasSum.comp (boxes.comp hb)
  exact tendsto_nhds_unique ht' ht

end
end QM.Schrodinger.Basis.Ritz
