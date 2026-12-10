/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Coulomb.EnsembleEpigraph
import ForMathlib.MeasureTheory.Function.L1Dual
import DFT.Continuum.Coulomb.PhysicalPotential
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.Holder

/-!
# Molecular ensemble Lieb duality

## Main results

The countable-ensemble functional on L¹ ∩ L³ is the Lieb supremum over L∞ + L^(3/2).
The duality holds at finite and infinite values with the usual integral pairing.
-/

noncomputable section
open scoped ENNReal
open MeasureTheory Filter Topology QM.Schrodinger.Kato
namespace DFT.Continuum.Coulomb
private abbrev Dens := R3 →₁[volume] ℝ
variable {N : ℕ}

private lemma trial_nonneg (u : MolecularFormTrial N) : 0 ≤ u.internalEnergy := by
  apply add_nonneg
  · unfold QM.Schrodinger.HVZ.formKinetic
    positivity
  · exact integral_nonneg fun x => by unfold MolecularTrial.repulsion; positivity

private lemma density_nonneg (u : MolecularFormTrial N) : ∀ᵐ x ∂volume, 0 ≤ u.densityL1 x := by
  filter_upwards [u.coe_densityL1] with x hx
  rw [hx]
  unfold MolecularFormTrial.density oneDensity
  exact Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _

/-- Densities in the physical space L¹ ∩ L³, modulo almost-everywhere equality. -/
def LiebDensity := {ρ : Dens // MemLp (ρ : R3 → ℝ) 3 volume}

/-- Real potentials in L∞ + L^(3 / 2), modulo almost-everywhere equality. -/
def LiebPotential := {v : R3 →ₘ[volume] ℝ // ∃ (b : Lp ℝ ⊤ (volume : Measure R3))
    (s : Lp ℝ (3 / 2) (volume : Measure R3)), v = b.val + s.val}

private lemma integrable_pair (v : LiebPotential) (ρ : LiebDensity) :
    Integrable fun x => v.val x * ρ.val x := by
  obtain ⟨b, s, hv⟩ := v.property
  have : ENNReal.HolderTriple (3 / 2 : ℝ≥0∞) 3 1 :=
    ENNReal.HolderTriple.of_toReal ⟨by norm_num [ENNReal.toReal_div], by norm_num, by norm_num⟩
  apply (((Lp.memLp b).integrable_mul (Lp.memLp ρ.val)).add
    ((Lp.memLp s).integrable_mul ρ.property)).congr
  rw [hv]
  filter_upwards [AEEqFun.coeFn_add b.val s.val] with x hx
  simp [hx, add_mul]

/-- Physical potentials define external fields on the full molecular form domain. -/
def LiebPotential.toFormPotential (v : LiebPotential) (N : ℕ) : MolecularFormPotential N := by
  refine ⟨v.val, fun u => ?_⟩
  obtain ⟨b, s, hv⟩ := v.property
  apply (((Lp.memLp b).integrable_mul (Lp.memLp u.densityL1)).add
    (u.integrable_potential_density s)).congr
  rw [hv]
  filter_upwards [AEEqFun.coeFn_add b.val s.val, u.coe_densityL1] with x hx hd
  simp [hx, hd, add_mul]

private lemma formEnergy_eq (v : LiebPotential) (N : ℕ) :
    molecularFormEnergy (v.toFormPotential N) = ⨅ u : MolecularFormTrial N,
      ((u.internalEnergy + ∫ x, v.val x * u.densityL1 x : ℝ) : EReal) := by
  unfold molecularFormEnergy
  apply iInf_congr
  intro u
  congr 2
  exact integral_congr_ae (u.coe_densityL1.symm.mono fun x hx => congrArg (v.val x * ·) hx)

private lemma ensemble_variational (v : LiebPotential) (ρ : LiebDensity) {e : ℝ}
    (h : IsEnsemblePair N ρ.val e) :
    molecularFormEnergy (v.toFormPotential N) ≤ ((e + ∫ x, v.val x * ρ.val x : ℝ) : EReal) := by
  obtain ⟨u, p, hp, h1, hd, hE⟩ := h
  have H := Lp.hasSum_coeFn_tsum (tsum_eNorm_ne_top_iff_summable_norm.mpr
    (hasSum_norm_weighted_density u hp h1).summable)
  rw [hd.tsum_eq] at H
  have H' : ∀ᵐ x ∂volume, HasSum (fun i => p i * (u i).densityL1 x) (ρ.val x) := by
    filter_upwards [H, ae_all_iff.mpr (fun i => Lp.coeFn_smul (p i) (u i).densityL1)] with x hx he
    simpa only [he, Pi.smul_apply, smul_eq_mul] using hx
  have hn := ae_all_iff.mpr (fun i => density_nonneg (u i))
  let D (n : ℕ) (x : R3) := ∑ i ∈ Finset.range n, p i * (u i).densityL1 x
  have hD (n) : ∀ᵐ x ∂volume, 0 ≤ D n x ∧ D n x ≤ ρ.val x := by
    filter_upwards [hn, H'] with x hx hsum
    exact ⟨Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (hx i),
      sum_le_hasSum _ (fun i _ => mul_nonneg (hp i) (hx i)) hsum⟩
  have hsingle (i) : Integrable fun x => p i * (v.val x * (u i).densityL1 x) :=
    (((v.toFormPotential N).property (u i)).congr
      ((u i).coe_densityL1.symm.mono fun x hx => congrArg (v.val x * ·) hx)).const_mul _
  have hlim : Tendsto (fun n => ∫ x, v.val x * D n x) atTop (𝓝 (∫ x, v.val x * ρ.val x)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => ‖v.val x * ρ.val x‖)
    · intro n
      dsimp [D]
      fun_prop
    · exact (integrable_pair v ρ).norm
    · intro n
      filter_upwards [hD n] with x hx
      simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hx.1, abs_of_nonneg (hx.1.trans hx.2)]
      exact mul_le_mul_of_nonneg_left hx.2 (abs_nonneg _)
    · filter_upwards [H'] with x hx
      exact hx.tendsto_sum_nat.const_mul _
  by_contra! hlt
  obtain ⟨a, ha, ha'⟩ := EReal.exists_between_coe_real hlt
  have hterm (i) : p i * a ≤ p i * (u i).internalEnergy +
      ∫ x, p i * (v.val x * (u i).densityL1 x) := by
    rw [integral_const_mul, ← mul_add]
    rw [formEnergy_eq] at ha'
    exact mul_le_mul_of_nonneg_left (EReal.coe_le_coe_iff.mp (ha'.le.trans
      (iInf_le (fun u : MolecularFormTrial N =>
        ((u.internalEnergy + ∫ x, v.val x * u.densityL1 x : ℝ) : EReal)) (u i)))) (hp i)
  have heq n : ∑ i ∈ Finset.range n, ∫ x, p i * (v.val x * (u i).densityL1 x) =
      ∫ x, v.val x * D n x := by
    rw [← integral_finsetSum _ (fun i _ => hsingle i)]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by simp [D, Finset.mul_sum, mul_left_comm]
  have hle := le_of_tendsto_of_tendsto' (h1.tendsto_sum_nat.mul_const a) (hE.tendsto_sum_nat.add hlim)
    (fun n => by simpa only [Finset.sum_add_distrib, Finset.sum_mul, heq] using
      Finset.sum_le_sum (s := Finset.range n) (fun i _ => hterm i))
  exact (EReal.coe_lt_coe_iff.mp ha).not_ge (by simpa using hle)

-- A separator with zero vertical coefficient can occur outside the representable densities.
-- Add a small positive coefficient using nonnegativity of every trial's internal energy.
private lemma exists_trial_minorant {ρ : Dens} {r : ℝ} (hr : (r : EReal) < ensembleLevyLieb N ρ) :
    ∃ V : Dens →L[ℝ] ℝ, ∀ u : MolecularFormTrial N,
      r + V ρ ≤ u.internalEnergy + V u.densityL1 := by
  let C := {z : Dens × ℝ | ensembleLevyLieb N z.1 ≤ (z.2 : EReal)}
  have hC : IsClosed C := by dsimp [C]; rw [ensembleLevyLieb_epigraph]; exact isClosed_closure
  have hc : Convex ℝ C := by
    dsimp [C]; rw [ensembleLevyLieb_epigraph]; exact (convex_convexHull _ _).closure
  obtain ⟨L, b, hb, hsep⟩ := geometric_hahn_banach_point_closed hc hC (show (ρ, r) ∉ C from hr.not_ge)
  let U := L.comp (ContinuousLinearMap.inl ℝ Dens ℝ)
  let c := L (0, 1)
  have split (σ : Dens) (t : ℝ) : L (σ, t) = U σ + t * c := by
    rw [show (σ, t) = (σ, 0) + t • ((0 : Dens), 1) by simp, map_add, map_smul]
    rfl
  have epi (u : MolecularFormTrial N) (t : ℝ) (ht : u.internalEnergy ≤ t) :
      b < U u.densityL1 + t * c := by
    rw [← split]
    apply hsep
    change (_, t) ∈ {z : Dens × ℝ | ensembleLevyLieb N z.1 ≤ (z.2 : EReal)}
    rw [ensembleLevyLieb_epigraph]
    apply subset_closure (subset_convexHull ℝ _ ?_)
    exact (iInf_le (fun z : {w : MolecularFormTrial N // w.density =ᵐ[volume] ⇑u.densityL1} =>
      (z.val.internalEnergy : EReal)) ⟨u, u.coe_densityL1.symm⟩).trans (EReal.coe_le_coe_iff.mpr ht)
  rw [split] at hb
  by_cases hn : Nonempty (MolecularFormTrial N)
  · have hc0 : 0 ≤ c := by
      by_contra! h
      let u := hn.some
      let t := max u.internalEnergy ((b - U u.densityL1) / c)
      have := epi u t (le_max_left ..)
      have htc := mul_le_mul_of_nonpos_right (le_max_right u.internalEnergy ((b - U u.densityL1) / c)) h.le
      rw [div_mul_cancel₀ _ h.ne] at htc
      dsimp [t] at *
      linarith
    let δ := (b - (U ρ + r * c)) / (|r| + 1)
    have hden : 0 < |r| + 1 := by positivity
    have hδ : 0 < δ := div_pos (sub_pos.mpr hb) hden
    have hδr : δ * r ≤ b - (U ρ + r * c) := by
      have hh := mul_le_mul_of_nonneg_left (show r ≤ |r|+1 by linarith [le_abs_self r]) hδ.le
      simpa [δ, hden.ne'] using hh
    have hcc : 0 < c + δ := by linarith
    refine ⟨(c + δ)⁻¹ • U, fun u => ?_⟩
    simp only [smul_apply, smul_eq_mul, ← div_eq_inv_mul]
    apply le_of_mul_le_mul_right _ hcc
    rw [add_mul, add_mul, div_mul_cancel₀ _ hcc.ne', div_mul_cancel₀ _ hcc.ne']
    nlinarith [epi u _ le_rfl, mul_nonneg (trial_nonneg u) hδ.le]
  · exact ⟨0, fun u => (hn ⟨u⟩).elim⟩

/-- **Molecular Lieb duality.** The countable-ensemble constrained search is the
supremum of the ground energy minus the potential pairing on the physical spaces. -/
theorem ensembleLevyLieb_eq_lieb (N : ℕ) (ρ : LiebDensity) :
    ensembleLevyLieb N ρ.val = ⨆ v : LiebPotential,
      molecularFormEnergy (v.toFormPotential N) - ((∫ x, v.val x * ρ.val x : ℝ) : EReal) := by
  apply le_antisymm
  · by_contra! h
    obtain ⟨r, hr, hF⟩ := EReal.exists_between_coe_real h
    obtain ⟨L, hL⟩ := exists_trial_minorant hF
    let w (x : R3) := Real.sqrt (hydrogenDensity 1 0 x)
    have hpos x : 0 < hydrogenDensity 1 0 x := hydrogenDensity_pos one_pos _ _
    have hc : Continuous w := by unfold w hydrogenDensity; fun_prop
    have hw : MemLp w 2 volume := (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr (by
      simpa only [w, Real.sq_sqrt (hpos _).le] using integrable_hydrogenDensity one_pos (0 : R3))
    obtain ⟨b, hb⟩ := L1.exists_bounded_multiplier L hc (fun x => Real.sqrt_pos.mpr (hpos x)) hw
    let v : LiebPotential := ⟨b.val, b, 0, by simp⟩
    have hbound : (r : EReal) ≤ molecularFormEnergy (v.toFormPotential N) - ((∫ x, v.val x * ρ.val x : ℝ) : EReal) := by
      rw [General.coe_le_sub_coe, formEnergy_eq]
      apply le_iInf
      intro u
      apply EReal.coe_le_coe_iff.mpr
      simpa only [hb] using hL u
    exact hr.not_ge (hbound.trans (le_iSup (fun z : LiebPotential =>
      molecularFormEnergy (z.toFormPotential N) - ((∫ x, z.val x * ρ.val x : ℝ) : EReal)) v))
  · apply iSup_le
    intro v
    apply le_iInf
    intro e
    rw [General.sub_coe_le]
    exact ensemble_variational v ρ e.property

end DFT.Continuum.Coulomb
