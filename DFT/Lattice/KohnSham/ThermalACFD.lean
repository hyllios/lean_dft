/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Finite.GibbsVariational
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import QM.Finite.BosonicSum

/-!
# Thermal adiabatic connection at fixed lattice density

## Main results

* `integral_pairEnergy` integrates the interaction along a fixed-density Gibbs path to give the intrinsic
  free-energy difference, without derivatives of the external potential.
* `thermal_acfd` expresses the correlation free energy through bosonic Matsubara modes.
-/

namespace DFT.Lattice.KohnSham.Thermal
open Matrix QM.Finite Filter Topology MeasureTheory
noncomputable section

private theorem slopes {F w : ℝ → ℝ}
    (h : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      F s ≤ F t + (s - t) * w t) : AntitoneOn w (Set.Icc 0 1) := by
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with rfl|hlt
  · exact le_rfl
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hlt)
  linarith only [h x hx y hy, h y hy x hx]

private theorem integrate_support {F w : ℝ → ℝ}
    (h : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      F s ≤ F t + (s - t) * w t) :
    (∫ t in (0 : ℝ)..1, w t) = F 1 - F 0 := by
  have ha := slopes h
  have hc : AbsolutelyContinuousOnInterval F 0 1 := by
    apply LipschitzOnWith.absolutelyContinuousOnInterval
      (K := (|w 0| + |w 1|).toNNReal)
    rw [Set.uIcc_of_le zero_le_one]
    apply LipschitzOnWith.of_le_add_mul'
    intro x hx y hy
    have hw : |w y| ≤ |w 0| + |w 1| := by
      have h₀ := ha (Set.left_mem_Icc.mpr zero_le_one) hy hy.1
      have h₁ := ha hy (Set.right_mem_Icc.mpr zero_le_one) hy.2
      exact abs_le.mpr ⟨by linarith [neg_le_abs (w 1), abs_nonneg (w 0)],
        by linarith [le_abs_self (w 0), abs_nonneg (w 1)]⟩
    rw [Real.dist_eq]
    refine (h x hx y hy).trans (add_le_add_right ?_ _)
    refine (le_abs_self _).trans ?_
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right hw (abs_nonneg _)
  refine Eq.trans (intervalIntegral.integral_congr_ae_restrict ?_) hc.integral_deriv_eq_sub
  apply (ae_restrict_iff' measurableSet_uIoc).2
  filter_upwards [hc.ae_differentiableAt, volume.ae_ne (1 : ℝ)] with t ht hne hmem
  rw [Set.uIoc_of_le zero_le_one] at hmem
  have hi : t ∈ Set.Icc (0 : ℝ) 1 := ⟨hmem.1.le, hmem.2⟩
  have hd := ht (by rw [Set.uIcc_of_le zero_le_one]; exact hi)
  have hm : IsLocalMax (fun s => F s - s * w t) t := by
    filter_upwards [Icc_mem_nhds hmem.1 (lt_of_le_of_ne hmem.2 hne)] with s hs
    change F s - s * w t ≤ F t - t * w t
    linarith only [h s hs t hi]
  have hg : HasDerivAt (fun s => s * w t) (w t) t := by
    simpa using (hasDerivAt_id t).mul_const (w t)
  exact (sub_eq_zero.mp (hm.hasDerivAt_eq_zero (hd.hasDerivAt.sub hg))).symm

variable {V d : Type*} [Fintype V] [Fintype d] [DecidableEq d] [Nonempty d]

/-- Pair interaction. The coefficients include the conventional factor 1/2
when summing over ordered pairs. -/
def interaction (n : V → Matrix d d ℂ) (U : V → V → ℝ) :=
  ∑ x, ∑ y, (U x y : ℂ) • (n x * n y)

/-- Kinetic, pair and local potential terms at coupling t. -/
def ham (T : Matrix d d ℂ) (n : V → Matrix d d ℂ) (U : V → V → ℝ)
    (v : ℝ → V → ℝ) (t : ℝ) :=
  T + (t : ℂ) • interaction n U + ∑ x, (v t x : ℂ) • n x

/-- A Gibbs realization of the prescribed density throughout the coupling interval. -/
structure Path (T : Matrix d d ℂ) (n : V → Matrix d d ℂ) (U : V → V → ℝ)
    (v : ℝ → V → ℝ) (ρ : V → ℝ) (β : ℝ) : Prop where
  positive : 0 < β
  commute : ∀ x y, Commute (n x) (n y)
  hermitian : ∀ t ∈ Set.Icc (0 : ℝ) 1, (ham T n U v t).IsHermitian
  fixed : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, expect (gibbs (ham T n U v t) β) (n x) = ρ x
variable {T : Matrix d d ℂ} {n : V → Matrix d d ℂ} {U : V → V → ℝ}
  {v : ℝ → V → ℝ} {ρ : V → ℝ} {β : ℝ}

/-- Free energy with the work of the external potential removed. -/
def intrinsic (T : Matrix d d ℂ) (n : V → Matrix d d ℂ) (U : V → V → ℝ)
    (v : ℝ → V → ℝ) (ρ : V → ℝ) (β t : ℝ) :=
  freeEnergy (ham T n U v t) β - ∑ x, v t x * ρ x

def pairEnergy (T : Matrix d d ℂ) (n : V → Matrix d d ℂ) (U : V → V → ℝ)
    (v : ℝ → V → ℝ) (β t : ℝ) :=
  (expect (gibbs (ham T n U v t) β) (interaction n U)).re

omit [Nonempty d] in
private lemma trial (p : Path T n U v ρ β) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (s : ℝ) :
    (expect (gibbs (ham T n U v t) β) (ham T n U v s)).re =
      (expect (gibbs (ham T n U v t) β) T).re + s * pairEnergy T n U v β t +
        ∑ x, v s x * ρ x := by
  let G := gibbs (ham T n U v t) β
  have hd (x) : trace (G * n x) = ρ x := p.fixed t ht x
  change (trace (G * (T + (s : ℂ) • interaction n U +
    ∑ x, (v s x : ℂ) • n x))).re = (trace (G * T)).re +
      s * (trace (G * interaction n U)).re + _
  simp [Matrix.mul_add, Matrix.mul_sum, trace_add, trace_smul,
    trace_sum, hd, Complex.re_sum]

theorem support (p : Path T n U v ρ β) (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    intrinsic T n U v ρ β s ≤ intrinsic T n U v ρ β t + (s - t) * pairEnergy T n U v β t := by
  have h := peierls_bogoliubov (p.hermitian s hs) (p.hermitian t ht) p.positive
  rw [Matrix.mul_sub, trace_sub, Complex.sub_re] at h
  have h₁ := trial p ht s
  have h₂ := trial p ht t
  unfold expect at h₁ h₂
  unfold intrinsic
  linarith only [h,h₁,h₂]

/-- Thermal adiabatic connection. No continuity of the realizing potential is required. -/
theorem integral_pairEnergy (p : Path T n U v ρ β) :
    (∫ t in (0 : ℝ)..1, pairEnergy T n U v β t) =
      intrinsic T n U v ρ β 1 - intrinsic T n U v ρ β 0 :=
  integrate_support (support p)

/-- Subtract the tangent at the noninteracting end. -/
def correlation (T : Matrix d d ℂ) (n : V → Matrix d d ℂ) (U : V → V → ℝ)
    (v : ℝ → V → ℝ) (ρ : V → ℝ) (β : ℝ) :=
  intrinsic T n U v ρ β 1 - intrinsic T n U v ρ β 0 - pairEnergy T n U v β 0

theorem correlation_nonpos (p : Path T n U v ρ β) : correlation T n U v ρ β ≤ 0 := by
  unfold correlation
  linarith only [support p 1 (Set.right_mem_Icc.mpr zero_le_one) 0 (Set.left_mem_Icc.mpr zero_le_one)]
/-- Positive connected correlation, summed over both signs and zero. -/
def modes (H A B : Matrix d d ℂ) (β : ℝ) :=
  limUnder atTop (fun N : ℕ => (β : ℂ)⁻¹ * ∑ k ∈ Finset.Ico (-(N : ℤ)) N,
    connectedBosonMode H β A B k)

omit [Nonempty d] in
private lemma modes_eq (p : Path T n U v ρ β) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (x y : V) :
    modes (ham T n U v t) (n x) (n y) β =
      expect (gibbs (ham T n U v t) β) (n x * n y) - ρ x * (ρ y : ℂ) := by
  unfold modes
  rw [(tendsto_density_modes (p.hermitian t ht) p.positive (p.commute x y)).limUnder_eq,
    gibbsCovariance, p.fixed t ht, p.fixed t ht]

omit [Nonempty d] in
private lemma pair_sum (t : ℝ) :
    pairEnergy T n U v β t = ∑ x, ∑ y, U x y *
      (expect (gibbs (ham T n U v t) β) (n x * n y)).re := by
  simp [pairEnergy, expect, interaction, Matrix.mul_sum, trace_sum,
    trace_smul, Complex.re_sum]

/-- Thermal lattice ACFD in the positive connected-correlation convention.
The Matsubara limit is taken before the coupling integral. -/
theorem thermal_acfd (p : Path T n U v ρ β) :
    correlation T n U v ρ β =
      ∫ t in (0 : ℝ)..1, ∑ x, ∑ y, U x y *
        (modes (ham T n U v t) (n x) (n y) β -
          modes (ham T n U v 0) (n x) (n y) β).re := by
  have hi : IntervalIntegrable (pairEnergy T n U v β) volume 0 1 := by
    apply AntitoneOn.intervalIntegrable
    rw [Set.uIcc_of_le zero_le_one]
    exact slopes (support p)
  unfold correlation
  rw [← integral_pairEnergy p]
  have he : (∫ _t in (0 : ℝ)..1, pairEnergy T n U v β 0) = pairEnergy T n U v β 0 := by
    simp
  refine Eq.trans (congrArg (_ - ·) he.symm) ?_
  rw [← intervalIntegral.integral_sub hi intervalIntegrable_const]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le zero_le_one] at ht
  simp only [pair_sum, modes_eq p ht, modes_eq p (Set.left_mem_Icc.mpr zero_le_one),
    sub_sub_sub_cancel_right, Complex.sub_re, mul_sub, Finset.sum_sub_distrib]

end
end DFT.Lattice.KohnSham.Thermal
