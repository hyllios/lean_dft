/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Green.Superconductivity.CrossedBands
import QM.Green.Superconductivity.EinsteinCutoff
import QM.Finite.Matsubara
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Migdal scaling for the crossed-band one-loop vertex

The Einstein vertex switches two transverse orbitals. Energies are in
half-bandwidth units, ε is the frequency ratio, r = βΩ is held fixed and
lam = 2g²/(ΩE). The signed relative vertex uses minus the product of the
two electronic lines. No estimate on higher diagrams is assumed.

## Main results

* `uniform_vertex` is uniform in both external Matsubara labels and cutoffs.
* `remove_cutoffs` passes to the continuum band and infinite oscillator together.
* `static_limit` gives the sharp linear coefficient at zero frequency transfer.
-/

namespace QM.Green.Migdal
open QM.Finite Filter Topology
open scoped Real
noncomputable section

def phonon (r : ℝ) (m : ℤ) := r ^ 2 / (r ^ 2 + (2 * π * m) ^ 2)

def summand (B : ℝ → ℝ) (r ε : ℝ) (s t m : ℤ) :=
  phonon r m * (B (ε * fermionFreq r (s - m)) * B (ε * fermionFreq r (t - m)))

def vertex (r ε lam : ℝ) (s t : ℤ) (N L : ℕ) :=
  lam * ε / r * attenuation r L * ∑' m, summand (band N) r ε s t m

def limitVertex (r ε lam : ℝ) (s t : ℤ) :=
  lam * ε / r * ∑' m, summand bulk r ε s t m

def slope (r lam : ℝ) := lam / r * ((∑' m, phonon r m) * (π / 2) ^ 2)

variable {r ε : ℝ}

lemma phonon_nonneg (r : ℝ) (m : ℤ) : 0 ≤ phonon r m := by unfold phonon; positivity

theorem phonon_sum (r : ℝ) : Summable (phonon r) := by
  apply Summable.of_norm_bounded_eventually
    ((Real.summable_one_div_int_pow.mpr (by decide : 1 < 2)).mul_left (r ^ 2 / (2 * π) ^ 2))
  filter_upwards [eventually_cofinite_ne (0 : ℤ)] with m hm
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  rw [Real.norm_eq_abs, abs_of_nonneg (phonon_nonneg _ _)]
  unfold phonon
  calc
    _ ≤ r ^ 2 / (2 * π * m) ^ 2 := div_le_div_of_nonneg_left (sq_nonneg _)
      (by positivity) (le_add_of_nonneg_left (sq_nonneg _))
    _ = _ := by rw [mul_pow (2 * π)]; ring

private lemma majorize {B : ℝ → ℝ} (hb : ∀ a, |B a| ≤ π / 2) (r ε : ℝ) (s t m : ℤ) :
    ‖summand B r ε s t m‖ ≤ phonon r m * (π / 2) ^ 2 := by
  rw [summand, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (phonon_nonneg _ _), sq]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (hb _) (hb _) (abs_nonneg _) (by positivity))
    (phonon_nonneg _ _)

lemma bulk_bound (a : ℝ) : |bulk a| ≤ π / 2 := by
  by_cases ha : a = 0
  · simpa [bulk, ha] using (half_pos Real.pi_pos).le
  exact le_of_tendsto (band_limit ha).abs (Eventually.of_forall fun N => uniform N a)

theorem absolute (N : ℕ) (r ε : ℝ) (s t : ℤ) :
    Summable (summand (band N) r ε s t) :=
  Summable.of_norm_bounded ((phonon_sum r).mul_right _) (majorize (uniform N) r ε s t)

private lemma prefactor (hr : 0 < r) (he : 0 < ε) (lam z : ℝ) (L : ℕ)
    (hz : ‖z‖ ≤ (∑' m, phonon r m) * (π / 2) ^ 2) :
    |lam * ε / r * attenuation r L * z| ≤ slope r |lam| * ε := by
  obtain ⟨hl, hu⟩ := attenuation_bounds hr L
  rw [abs_mul, abs_mul, abs_div, abs_mul, abs_of_pos he, abs_of_pos hr, abs_of_nonneg hl]
  rw [Real.norm_eq_abs] at hz
  have ht := (mul_le_of_le_one_left (abs_nonneg z) hu).trans hz
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ |lam| * ε / r)).trans_eq ?_
  unfold slope
  ring

theorem finite_vertex (hr : 0 < r) (he : 0 < ε) (lam : ℝ) (s t : ℤ) (N L : ℕ)
    (F : Finset ℤ) :
    |lam * ε / r * attenuation r L * ∑ m ∈ F, summand (band N) r ε s t m| ≤
      slope r |lam| * ε := by
  apply prefactor hr he
  rw [← tsum_mul_right]
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum
    (fun m _ => majorize (uniform N) r ε s t m)).trans
      (((phonon_sum r).mul_right _).sum_le_tsum F
        (fun m _ => mul_nonneg (phonon_nonneg r m) (sq_nonneg _))))

theorem uniform_vertex (hr : 0 < r) (he : 0 < ε) (lam : ℝ) (s t : ℤ) (N L : ℕ) :
    |vertex r ε lam s t N L| ≤ slope r |lam| * ε := by
  apply le_of_tendsto (((absolute N r ε s t).hasSum.const_mul
    (lam * ε / r * attenuation r L)).abs)
  exact Eventually.of_forall (finite_vertex hr he lam s t N L)

theorem remove_cutoffs (hr : 0 < r) (he : 0 < ε) (lam : ℝ) (s t : ℤ) :
    Tendsto (fun p : ℕ × ℕ => vertex r ε lam s t p.1 p.2)
      (atTop ×ˢ atTop) (𝓝 (limitVertex r ε lam s t)) := by
  have ht : Tendsto (fun N => ∑' m, summand (band N) r ε s t m) atTop
      (𝓝 (∑' m, summand bulk r ε s t m)) := by
    refine tendsto_tsum_of_dominated_convergence ((phonon_sum r).mul_right ((π / 2) ^ 2))
      (fun m => ?_) (Eventually.of_forall fun N => majorize (uniform N) r ε s t)
    have hh (j : ℤ) := band_limit (mul_ne_zero he.ne' (fermionFreq_ne_zero hr.ne' (j - m)))
    exact ((hh s).mul (hh t)).const_mul _
  have hx := (((attenuation_limit hr).comp (tendsto_snd (f := atTop (α := ℕ)))).const_mul
    (lam * ε / r)).mul (ht.comp tendsto_fst)
  rw [mul_one] at hx
  exact hx

theorem limit_bound (hr : 0 < r) (he : 0 < ε) (lam : ℝ) (s t : ℤ) :
    |limitVertex r ε lam s t| ≤ slope r |lam| * ε :=
  le_of_tendsto (remove_cutoffs hr he lam s t).abs
    (Eventually.of_forall fun p => uniform_vertex hr he lam s t p.1 p.2)

private lemma square_limit {a : ℝ} (ha : a ≠ 0) :
    Tendsto (fun ε => bulk (ε * a) * bulk (ε * a)) (𝓝[>] 0) (𝓝 ((π / 2) ^ 2)) := by
  simp only [bulk, one_div, mul_inv]
  rcases ha.lt_or_gt with h | h
  · have hh := (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp
      (tendsto_inv_nhdsGT_zero.atTop_mul_const_of_neg (inv_lt_zero.mpr h))
    simpa only [Function.comp_apply, neg_mul_neg, sq] using hh.mul hh
  have hh := (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
    (tendsto_inv_nhdsGT_zero.atTop_mul_const (inv_pos.mpr h))
  rw [sq]
  exact hh.mul hh

theorem static_limit (hr : 0 < r) (lam : ℝ) (s : ℤ) :
    Tendsto (fun ε => limitVertex r ε lam s s / ε) (𝓝[>] 0) (𝓝 (slope r lam)) := by
  have he : Tendsto (fun ε => ∑' m, summand bulk r ε s s m) (𝓝[>] 0)
      (𝓝 ((∑' m, phonon r m) * (π / 2) ^ 2)) := by
    rw [← tsum_mul_right]
    refine tendsto_tsum_of_dominated_convergence ((phonon_sum r).mul_right ((π / 2) ^ 2))
      (fun m => ?_) (Eventually.of_forall fun ε => majorize bulk_bound r ε s s)
    exact (square_limit (fermionFreq_ne_zero hr.ne' (s - m))).const_mul _
  apply (he.const_mul (lam / r)).congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε' : 0 < ε := hε
  unfold limitVertex
  field_simp

theorem slope_pos (hr : 0 < r) {lam : ℝ} (hl : 0 < lam) : 0 < slope r lam := by
  have hp : 0 < ∑' m, phonon r m := (phonon_sum r).tsum_pos (phonon_nonneg _) 0
    (by unfold phonon; positivity)
  unfold slope
  positivity

end
end QM.Green.Migdal
