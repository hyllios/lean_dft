/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.Bose.Compactness
import DFT.Continuum.Torus.Bose.Variation
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# The thermal scalar inverse for Bose depletion on the unit ring

## Main results

* `thermal_inverse` realizes every strictly positive periodic H¹ depletion
  by a unique potential in the ring dual.
* `fits_iff` characterizes the spectral condition up to equality almost everywhere.
* `gap_bound` bounds all energies below in terms of the total depletion.
-/

noncomputable section

namespace DFT.Continuum.Torus.Bose

open Set Real Filter Topology ForMathlib SturmLiouville DFT.Continuum.Line.GroundState
open DFT.Continuum.Torus.GroundState Thermal QM.ManyBody.BoseMode

variable {v w : RingDual} {s : RingSpectrum free v} {u : RingSpectrum free w} {β : ℝ}

open QM.ManyBody.Torus.Ring MeasureTheory

theorem density_of_minimum (hb : 0 < β) (he : ∀ i, 0 < s.E i) {ρ : periodicSpace}
    (h : Minimum s β ρ) : density s β = ρ := by
  apply densityEmbedding_injective
  apply sub_eq_zero.mp
  apply SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ)
  intro L
  let k := localPotential L
  let a := k (density s β) - k ρ
  obtain ⟨C, ev⟩ := pressure_variation hb he L
  let f (t : ℝ) := 2 * a * t - C * t ^ 2
  have max : IsLocalMax f 0 := by
    filter_upwards [ev] with t ht
    let u := ringSpectrum free (v + t • k)
    obtain ⟨hu, high⟩ := ht u
    have low := h _ u hu
    change pressure s β + 2 * v ρ ≤ pressure u β + 2 * (v ρ + t * k ρ) at low
    change pressure u β ≤ pressure s β - t * (2 * k (density s β)) + C * t ^ 2 at high
    dsimp only [f, a]
    linarith
  have H := hasDerivAt_id (0 : ℝ)
  have diff : HasDerivAt f (2 * a) 0 := by
    simpa [f, Pi.sub_def] using (H.const_mul (2 * a)).sub ((H.pow 2).const_mul C)
  have zero := max.hasDerivAt_eq_zero diff
  rw [map_sub]
  change a = 0
  linarith

private lemma transfer {r : RingSpectrum free v} (hb : 0 < β) (he : ∀ i, 0 < s.E i)
    {ρ : periodicSpace} (h : Minimum s β ρ) :
    (∀ i, 0 < r.E i) ∧ Minimum r β ρ := by
  have eq (b : ℝ) (hb' : 0 < b) : r.partition b = s.partition b := by
    apply le_antisymm
    · exact (trial_eq r hb').symm.le.trans (trial_le s hb' _)
    · exact (trial_eq s hb').symm.le.trans (trial_le r hb' _)
  have heq : (fun n ↦ r.partition (time β n) / time β n) =
      fun n ↦ s.partition (time β n) / time β n := by
    funext n
    rw [eq _ (time_pos hb n)]
  refine ⟨stable_of_sum hb (by rw [heq]; exact (pressure_sum hb he).summable), ?_⟩
  intro w u hu
  rw [show pressure r β = pressure s β from congrArg tsum heq]
  exact h w u hu

theorem potential_unique (hb : 0 < β) (he : ∀ i, 0 < s.E i) (hu : ∀ j, 0 < u.E j)
    (h : density s β = density u β) : w = v := by
  by_contra hne
  have h₁ := strict_support hb he hu hne
  have h₂ := strict_support hb hu he (Ne.symm hne)
  rw [h, sub_apply] at h₁
  rw [sub_apply] at h₂
  linarith

theorem thermal_inverse (hb : 0 < β) (ρ : periodicSpace)
    (hp : ∀ t ∈ Icc (0 : ℝ) 1, 0 < fnE ρ.val t) :
    ∃! v : RingDual, ∀ s : RingSpectrum free v, (∀ i, 0 < s.E i) ∧ density s β = ρ := by
  obtain ⟨v, s, he, h⟩ := exists_minimum hb ρ hp
  refine ⟨v, fun r ↦ ?_, fun w hw ↦ ?_⟩
  · obtain ⟨hr, hm⟩ := transfer (r := r) hb he h
    exact ⟨hr, density_of_minimum hb hr hm⟩
  · obtain ⟨hu, hd⟩ := hw (ringSpectrum free w)
    exact potential_unique hb he hu ((density_of_minimum hb he h).trans hd.symm)

theorem fits_iff (hb : 0 < β) (n : ℝ → ℝ) (φ : ℝ → ℂ) :
    Fits β n φ ↔ ∃ ρ : periodicSpace, (∀ t ∈ Icc (0 : ℝ) 1, 0 < fnE ρ.val t) ∧
      (fun t ↦ n t - ‖φ t‖ ^ 2) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fnE ρ.val := by
  constructor
  · rintro ⟨v, s, he, h⟩
    obtain ⟨c, hc, low⟩ := density_positive s hb he
    exact ⟨density s β, fun t ht ↦ hc.trans_le (low t ht), h⟩
  · rintro ⟨ρ, hp, h⟩
    obtain ⟨v, hv, _⟩ := thermal_inverse hb ρ hp
    obtain ⟨he, hd⟩ := hv (ringSpectrum free v)
    exact ⟨v, ringSpectrum free v, he, by rw [hd]; exact h⟩

theorem gap_bound (hb : 0 < β) (he : ∀ i, 0 < s.E i) (i : s.Index) :
    log (1 + (2 * ringIntegral (density s β))⁻¹) / β ≤ s.E i := by
  have H := (density_series s hb he).mapL ringIntegral
  have mass : HasSum (fun j ↦ depletion β (s.E j)) (2 * ringIntegral (density s β)) := by
    apply (H.mul_left 2).congr_fun
    intro j
    rw [map_smul, smul_eq_mul, state_mass]
    push_cast
    ring
  have hd (j) : 0 < depletion β (s.E j) := inv_pos.mpr (depletion_den_pos hb (he j))
  have le := mass.summable.le_tsum i (fun j _ ↦ (hd j).le)
  rw [mass.tsum_eq] at le
  have hl := (inv_le_inv₀ ((hd i).trans_le le) (hd i)).mpr le
  rw [depletion, inv_inv] at hl
  rw [div_le_iff₀ hb, mul_comm (s.E i) β,
    log_le_iff_le_exp (add_pos one_pos (inv_pos.mpr ((hd i).trans_le le)))]
  linarith

end DFT.Continuum.Torus.Bose
