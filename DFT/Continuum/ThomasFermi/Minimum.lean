/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Continuum.ThomasFermi.Fatou
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Existence and uniqueness of the relaxed Thomas–Fermi density

Completeness of the kinetic amplitudes yields an almost everywhere
convergent subsequence. Lower semicontinuity identifies the minimum.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology
open QM.ManyBody.LiebOxford (X)

namespace DFT.Continuum.ThomasFermi
noncomputable section

/-- Energy infimum under the mass constraint. -/
def minimum (c : ℝ) (V : X → ℝ) (N : ℝ) :=
  sInf {e | ∃ ρ, Admissible N ρ ∧ energy c V ρ = e}

/-- An admissible density attaining the infimum. -/
structure Minimizer (c : ℝ) (V : X → ℝ) (N : ℝ) (ρ : X → ℝ) : Prop
    extends Admissible N ρ where
  attains : energy c V ρ = minimum c V N

variable {c N : ℝ} {V ρ σ : X → ℝ}
variable {f : ℕ → X → ℝ}

private theorem bounded (hc : 0 < c) (hv : Controlled V) (N : ℝ) :
    BddBelow {e | ∃ ρ, Admissible N ρ ∧ energy c V ρ = e} := by
  obtain ⟨B, hB⟩ := lower_bound hc hv N
  exact ⟨B, fun _ ⟨ρ, h, he⟩ => he ▸ hB ρ h⟩

theorem Admissible.lower (h : Admissible N ρ) (hc : 0 < c) (hv : Controlled V) :
    minimum c V N ≤ energy c V ρ :=
  csInf_le (bounded hc hv N) ⟨ρ, h, rfl⟩

private theorem close (hc : 0 < c) (hv : Controlled V) (h : Admissible N ρ)
    (k : Admissible N σ) {ε : ℝ} (he : 0 < ε)
    (hr : energy c V ρ < minimum c V N + c / 6 * ε ^ 2)
    (hs : energy c V σ < minimum c V N + c / 6 * ε ^ 2) :
    dist h.amplitude k.amplitude < ε := by
  by_contra! hle
  have hd := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he.le hle 2)
    (show 0 ≤ c / 6 by positivity)
  linarith only [hd, hr, hs, (h.average k).lower hc hv, convexity hc hv h.toTrial k.toTrial]

theorem cauchy (hc : 0 < c) (hv : Controlled V) (h : ∀ i, Admissible N (f i))
    (he : Tendsto (fun i => energy c V (f i)) atTop (𝓝 (minimum c V N))) :
    CauchySeq (fun i => (h i).amplitude) := by
  refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
  obtain ⟨M, hM⟩ := eventually_atTop.mp (he.eventually (gt_mem_nhds
    (show minimum c V N < minimum c V N + c / 6 * ε ^ 2 from
      lt_add_of_pos_right _ (by positivity))))
  exact ⟨M, fun i hi j hj => close hc hv (h i) (h j) hε (hM i hi) (hM j hj)⟩

private theorem subsequence (hN : 0 ≤ N) (h : ∀ i, Admissible N (f i))
    (hh : CauchySeq (fun i => (h i).amplitude)) :
    ∃ ρ, Admissible N ρ ∧ ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∀ᵐ x ∂volume, Tendsto (fun i => f (ns i) x) atTop (𝓝 (ρ x)) := by
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete hh
  obtain ⟨ns, hs, ht⟩ := (tendstoInMeasure_of_tendsto_Lp hu).exists_seq_tendsto_ae
  let ρ := fun x => |u x| ^ (6 / 5 : ℝ)
  have hm : Measurable ρ := by
    have := (Lp.stronglyMeasurable u).measurable
    unfold ρ
    fun_prop
  have hn (x) : 0 ≤ ρ x := by unfold ρ; positivity
  have hl : ∀ᵐ x ∂volume, Tendsto (fun i => f (ns i) x) atTop (𝓝 (ρ x)) := by
    filter_upwards [ht, ae_all_iff.mpr fun i => (h i).toTrial.amplitude_ae] with x hx hx'
    refine (hx.abs.rpow_const (p := 6 / 5) (Or.inr (by norm_num))).congr'
      (.of_forall fun i => ?_)
    rw [hx' (ns i), root, abs_of_nonneg (Real.rpow_nonneg ((h _).nn x) _),
      ← Real.rpow_mul ((h _).nn x)]
    norm_num
  have hk : Integrable fun x => power (ρ x) := by
    refine ((memLp_two_iff_integrable_sq
      (Lp.stronglyMeasurable u).aestronglyMeasurable).mp (Lp.memLp u)).congr ?_
    refine .of_forall fun x => ?_
    dsimp [power, ρ]
    rw [← Real.rpow_mul (abs_nonneg _), show (6 / 5 : ℝ) * (5 / 3) = 2 by norm_num,
      Real.rpow_two, sq_abs]
  obtain ⟨hi, hb⟩ := mass_limit hN (fun i => h (ns i)) hm hn hl
  exact ⟨ρ, ⟨⟨hm, hn, hi, hk⟩, hb⟩, ns, hs, hl⟩

/-- Existence at any nonnegative mass cap, without a confinement hypothesis. -/
theorem relaxed (hc : 0 < c) (hv : Controlled V) (hN : 0 ≤ N) :
    ∃ ρ, Minimizer c V N ρ := by
  obtain ⟨u, _, hu, hm⟩ := exists_seq_tendsto_sInf
    (S := {e | ∃ ρ, Admissible N ρ ∧ energy c V ρ = e})
    ⟨_, fun _ => 0, Admissible.zero hN, rfl⟩ (bounded hc hv N)
  change ∀ i, ∃ ρ, Admissible N ρ ∧ energy c V ρ = u i at hm
  choose f hf he using hm
  have ht : Tendsto (fun i => energy c V (f i)) atTop (𝓝 (minimum c V N)) := by
    simp_rw [he]
    exact hu
  obtain ⟨ρ, hρ, ns, hs, hl⟩ := subsequence hN hf (cauchy hc hv hf ht)
  exact ⟨ρ, hρ, le_antisymm (lower_limit hc hv (fun i => hf (ns i)) hρ.toTrial hl
    (ht.comp hs.tendsto_atTop)) (hρ.lower hc hv)⟩

theorem Minimizer.convergence (h : Minimizer c V N ρ) (hc : 0 < c) (hv : Controlled V)
    (hf : ∀ i, Admissible N (f i))
    (he : Tendsto (fun i => energy c V (f i)) atTop (𝓝 (minimum c V N))) :
    Tendsto (fun i => (hf i).amplitude) atTop (𝓝 h.amplitude) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hlt : minimum c V N < minimum c V N + c / 6 * ε ^ 2 :=
    lt_add_of_pos_right _ (by positivity)
  filter_upwards [he.eventually (gt_mem_nhds hlt)] with i hi
  exact close hc hv (hf i) h.toAdmissible hε hi (h.attains.trans_lt hlt)

theorem Minimizer.unique (h : Minimizer c V N ρ) (k : Minimizer c V N σ)
    (hc : 0 < c) (hv : Controlled V) : ρ =ᵐ[volume] σ := by
  have he : h.amplitude = k.amplitude := by
    apply dist_le_zero.mp
    by_contra! hpos
    have hlt : minimum c V N < minimum c V N + c / 6 * dist h.amplitude k.amplitude ^ 2 :=
      lt_add_of_pos_right _ (by positivity)
    exact lt_irrefl _ (close hc hv h.toAdmissible k.toAdmissible hpos
      (h.attains.trans_lt hlt) (k.attains.trans_lt hlt))
  filter_upwards [h.toTrial.amplitude_ae, k.toTrial.amplitude_ae] with x hx hy
  exact (Real.rpow_left_inj (h.nn x) (k.nn x) (by norm_num : (5 / 6 : ℝ) ≠ 0)).mp
    (hx.symm.trans (he ▸ hy))

end
end DFT.Continuum.ThomasFermi
