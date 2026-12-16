/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.Bose.Order
import DFT.Continuum.Torus.Thermal.PartitionResponse

/-!
# Stability and a quadratic bound under bounded perturbations

## Main results

* `pressure_variation` sums the quadratic errors uniformly in a neighborhood
  of the given potential along a bounded test direction.
-/

noncomputable section

namespace DFT.Continuum.Torus.Bose

open Set Real Filter Topology ForMathlib SturmLiouville DFT.Continuum.Line.GroundState
open DFT.Continuum.Torus.GroundState Thermal QM.ManyBody.BoseMode

variable {v w : RingDual} {s : RingSpectrum free v} {u : RingSpectrum free w} {β : ℝ}

open QM.ManyBody.Torus.Ring

private lemma observable_bound (s : RingSpectrum free v) (hb : 0 < β)
    (L : StrongDual ℝ CircleL1) :
    |localPotential L (s.gibbs_ensemble hb).density| ≤ localBound 0 L := by
  let Γ := s.gibbs_ensemble hb
  have H := Γ.density_series.hasSum.mapL (localPotential L)
  have bd (i : s.Index) : |localPotential L (stateDensity (s.u i))| ≤ localBound 0 L := by
    rw [← localVector_diag L s i]
    refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    rw [s.basis.orthonormal.1, mul_one]
    exact localVector_unit_bound L s i
  have mass := Γ.mass.mul_right (localBound 0 L)
  rw [one_mul] at mass
  rw [abs_le]
  constructor
  · refine hasSum_le ?_ mass.neg H
    intro (i : s.Index)
    rw [map_smul, smul_eq_mul, ← mul_neg]
    exact mul_le_mul_of_nonneg_left (abs_le.mp (bd i)).1 (Γ.nonneg i)
  · refine hasSum_le ?_ H mass
    intro (i : s.Index)
    rw [map_smul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (abs_le.mp (bd i)).2 (Γ.nonneg i)

private lemma heat_upper (s : RingSpectrum free v) (u : RingSpectrum free w)
    (hb : 0 < β) (L : StrongDual ℝ CircleL1) {t a : ℝ} (hw : w = v + t • localPotential L)
    (ht : |t| * localBound 0 L ≤ a) :
    u.partition β ≤ exp (β * a) * s.partition β := by
  let Γ := u.gibbs_ensemble hb
  have h : (v - w) Γ.density ≤ a := by
    have hh := (mul_le_mul_of_nonneg_left (observable_bound u hb L) (abs_nonneg t)).trans ht
    rw [← abs_mul, abs_le] at hh
    rw [sub_apply, show w Γ.density = v Γ.density + t * localPotential L Γ.density by
      rw [hw]; rfl]
    change -a ≤ t * localPotential L Γ.density ∧ _ at hh
    linarith
  rw [mul_comm, ← div_le_iff₀ (exp_pos _), div_eq_mul_inv, ← exp_neg]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (u.partition_pos hb).le) (heat_support u s hb)
  rw [← neg_mul]
  exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left h (neg_nonpos.mpr hb.le))

private lemma majorant (s : RingSpectrum free v) (u : RingSpectrum free w)
    (hb : 0 < β) {a : ℝ} (low : ∀ i, a ≤ s.E i)
    (h : ∀ n, u.partition (time β n) ≤ exp (time β n * (a / 2)) * s.partition (time β n))
    (n : ℕ) :
    u.partition (time β n) ≤ exp (β * (a / 2)) * s.partition β *
      exp (-β * (a / 2)) ^ n := by
  refine (h n).trans ((mul_le_mul_of_nonneg_left (heat_decay hb low n)
    (exp_nonneg _)).trans_eq ?_)
  rw [← mul_assoc, ← exp_nat_mul, ← exp_add, mul_right_comm (exp (β * (a / 2))),
    ← exp_nat_mul, ← exp_add]
  congr 2
  unfold time
  ring

private lemma uniform_heat (hb : 0 < β) (he : ∀ i, 0 < s.E i)
    (L : StrongDual ℝ CircleL1) :
    ∃ g : ℕ → ℝ, Summable (fun n ↦ time β n * g n) ∧
      ∀ᶠ t : ℝ in 𝓝 0, ∀ u : RingSpectrum free (v + t • localPotential L),
        (∀ j, 0 < u.E j) ∧
        ∀ n, s.partition (time β n) + u.partition (time β n) ≤ g n := by
  obtain ⟨a, ha, low⟩ := gap_exists he
  let q := exp (-β * (a / 2))
  let D := exp (β * (a / 2)) * s.partition β
  have hq : ‖q‖ < 1 := geom_lt hb (half_pos ha)
  have hg := summable_geometric_of_norm_lt_one hq
  have small : ∀ᶠ t : ℝ in 𝓝 0, |t| * localBound 0 L < a / 2 := by
    have hc : Continuous (fun t : ℝ ↦ |t| * localBound 0 L) := by fun_prop
    exact hc.continuousAt.eventually_lt continuousAt_const (by simpa using half_pos ha)
  refine ⟨fun n ↦ 2 * (D * q ^ n), ?_, ?_⟩
  · apply (((summable_pow_mul_geometric_of_norm_lt_one 1 hq).add hg).mul_left (2 * D * β)).congr
    intro n
    unfold time
    ring
  filter_upwards [small] with t ht
  intro u
  have mv (n : ℕ) : s.partition (time β n) ≤ D * q ^ n := by
    apply majorant s s hb low _ n
    intro m
    exact le_mul_of_one_le_left (s.partition_pos (time_pos hb m)).le
      (one_le_exp_iff.mpr (mul_pos (time_pos hb m) (half_pos ha)).le)
  have mu (n : ℕ) : u.partition (time β n) ≤ D * q ^ n :=
    majorant s u hb low (fun m ↦ heat_upper s u (time_pos hb m) L rfl ht.le) n
  refine ⟨stable_of_sum hb ?_, fun n ↦ by linarith [mv n, mu n]⟩
  apply ((hg.mul_left D).div_const β).of_nonneg_of_le
  · exact fun n ↦ (div_pos (u.partition_pos (time_pos hb n)) (time_pos hb n)).le
  intro n
  refine le_trans (div_le_div_of_nonneg_left (u.partition_pos (time_pos hb n)).le hb
    (show β ≤ time β n by unfold time; nlinarith [Nat.cast_nonneg (α := ℝ) n])) ?_
  exact div_le_div_of_nonneg_right (mu n) hb.le

theorem pressure_variation (hb : 0 < β) (he : ∀ i, 0 < s.E i)
    (L : StrongDual ℝ CircleL1) :
    ∃ C : ℝ, ∀ᶠ t : ℝ in 𝓝 0, ∀ u : RingSpectrum free (v + t • localPotential L),
      (∀ j, 0 < u.E j) ∧
      pressure u β ≤ pressure s β - t * (2 * localPotential L (density s β)) + C * t ^ 2 := by
  obtain ⟨g, hg, ev⟩ := uniform_heat hb he L
  refine ⟨(∑' n, time β n * g n) * localBound 0 L ^ 2, ?_⟩
  filter_upwards [ev] with t ht
  intro u
  obtain ⟨hu, high⟩ := ht u
  refine ⟨hu, ?_⟩
  apply hasSum_le _ (pressure_sum hb hu)
    (((pressure_sum hb he).sub ((slope_sum hb he (localPotential L)).mul_left t)).add
      ((hg.hasSum.mul_right (localBound 0 L ^ 2)).mul_right (t ^ 2)))
  intro n
  have hn := time_pos hb n
  have H := s.partition_perturbation u hn L t rfl
  have HH := H.trans (add_le_add_right
    (mul_le_mul_of_nonneg_left (high n) (by positivity : 0 ≤ (-time β n * t) ^ 2 *
      (localBound 0 L) ^ 2)) _)
  simp only [slope]
  field_simp
  linarith

end DFT.Continuum.Torus.Bose
