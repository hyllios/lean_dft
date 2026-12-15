/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Continuum.ThomasFermi.Energy

/-!
# Lower semicontinuity under almost everywhere convergence

Adding a small multiple of the mass and a fixed integrable majorant
allows us to use Fatou even at the nuclear singularities.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology
open QM.ManyBody.LiebOxford (X)

namespace DFT.Continuum.ThomasFermi
noncomputable section

variable {c N : ℝ} {V ρ σ : X → ℝ}
variable {f : ℕ → X → ℝ} {e : ℝ}

theorem mass_limit (hN : 0 ≤ N) (h : ∀ i, Admissible N (f i))
    (hm : Measurable ρ) (hn : ∀ x, 0 ≤ ρ x)
    (ht : ∀ᵐ x ∂volume, Tendsto (fun i => f i x) atTop (𝓝 (ρ x))) :
    Integrable ρ ∧ (∫ x, ρ x) ≤ N := by
  have he : ∫⁻ x, ENNReal.ofReal (ρ x) ≤ ENNReal.ofReal N := by
    let F (i : ℕ) (x : X) := ENNReal.ofReal (f i x)
    calc
      _ = ∫⁻ x, liminf (fun i => F i x) atTop := by
        refine lintegral_congr_ae ?_
        filter_upwards [ht] with x hx using (ENNReal.tendsto_ofReal hx).liminf_eq.symm
      _ ≤ liminf (fun i => ∫⁻ x, F i x) atTop :=
        lintegral_liminf_le (fun i => (h i).meas.ennreal_ofReal)
      _ ≤ _ := by
        refine liminf_le_of_frequently_le (Eventually.frequently (.of_forall fun i => ?_))
        unfold F
        rw [← ofReal_integral_eq_lintegral_ofReal (h i).mass (.of_forall (h i).nn)]
        exact ENNReal.ofReal_le_ofReal (h i).bound
  have hi : Integrable ρ :=
    ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (.of_forall hn)).mpr
      (he.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall hn)] at he
  exact ⟨hi, (ENNReal.ofReal_le_ofReal_iff hN).mp he⟩

private theorem truncate {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (hi : ∀ i, Integrable (F i) μ) (hj : Integrable g μ)
    (hn : ∀ i x, 0 ≤ F i x) (hg : ∀ x, 0 ≤ g x)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun i => F i x) atTop (𝓝 (g x))) :
    ∃ a : ℕ → ℝ, Tendsto a atTop (𝓝 (∫ x, g x ∂μ)) ∧ ∀ i, a i ≤ ∫ x, F i x ∂μ := by
  refine ⟨fun i => ∫ x, min (F i x) (g x) ∂μ, ?_, ?_⟩
  · refine tendsto_integral_of_dominated_convergence g
      (fun i => ((hi i).inf hj).aestronglyMeasurable) hj (fun i => .of_forall fun x => ?_) ?_
    · rw [Real.norm_of_nonneg (le_min (hn _ _) (hg _))]
      exact min_le_right _ _
    · filter_upwards [ht] with x hx
      simpa using hx.min (tendsto_const_nhds (x := g x))
  · exact fun i => integral_mono ((hi i).inf hj) (hi i) fun x => min_le_left _ _

private theorem pair_limit (ht : ∀ᵐ x ∂volume, Tendsto (fun i => f i x) atTop (𝓝 (ρ x))) :
    ∀ᵐ p ∂volume.prod volume,
      Tendsto (fun i => pair (f i) (f i) p) atTop (𝓝 (pair ρ ρ p)) := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ht,
    Measure.quasiMeasurePreserving_snd.ae ht]
    with p hp hq
  exact (hp.const_mul _).mul hq

theorem lower_limit (hc : 0 < c) (hv : Controlled V) (h : ∀ i, Admissible N (f i))
    (hρ : Trial ρ) (ht : ∀ᵐ x ∂volume, Tendsto (fun i => f i x) atTop (𝓝 (ρ x)))
    (he : Tendsto (fun i => energy c V (f i)) atTop (𝓝 e)) : energy c V ρ ≤ e := by
  obtain ⟨b, hb, hb'⟩ := truncate (fun i => pair_int (h i).toTrial (h i).toTrial)
    (pair_int hρ hρ) (fun i => pair_nn (h i).toTrial (h i).toTrial) (pair_nn hρ hρ)
    (pair_limit ht)
  suffices ∀ ε : ℝ, 0 < ε → energy c V ρ ≤ e + ε * N by
    have hl : Tendsto (fun ε : ℝ => e + ε * N) (𝓝[>] 0) (𝓝 e) := by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds
        (show Tendsto (fun ε : ℝ => e + ε * N) (𝓝 0) (𝓝 (e + 0 * N)) from
          (tendsto_id.mul_const N).const_add e)
        (s := Ioi 0))
    exact ge_of_tendsto hl (eventually_mem_nhdsWithin.mono fun ε hε => this ε hε)
  intro ε hε
  obtain ⟨w, hw, hw'⟩ := hv.majorant c ε hc hε
  have hn {σ : X → ℝ} (k : Trial σ) (x : X) : 0 ≤ shifted c ε V w σ x := by
    unfold shifted site
    linarith only [hw' x _ (k.nn x)]
  have hs : ∀ᵐ x ∂volume, Tendsto (fun i => shifted c ε V w (f i) x) atTop
      (𝓝 (shifted c ε V w ρ x)) := by
    filter_upwards [ht] with x hx
    exact ((((hx.rpow_const (p := 5 / 3) (Or.inr (by norm_num))).const_mul c).sub
      (hx.const_mul _)).add (hx.const_mul ε)).add_const _
  obtain ⟨a, ha, ha'⟩ := truncate (fun i => (h i).toTrial.shifted_int hv hw)
    (hρ.shifted_int hv hw) (fun i => hn (h i).toTrial) (hn hρ) hs
  have hu := le_of_tendsto_of_tendsto' (ha.add (hb.div_const 2))
    ((he.add_const (ε * N)).add_const (∫ x, w x)) fun i => by
      linarith only [ha' i, hb' i, shift_energy (c := c) (ε := ε) (h i).toTrial hv hw,
        mul_le_mul_of_nonneg_left (h i).bound hε.le]
  linarith only [hu, shift_energy (c := c) (ε := ε) hρ hv hw,
    mul_nonneg hε.le (show 0 ≤ ∫ x, ρ x from integral_nonneg hρ.nn)]

end
end DFT.Continuum.ThomasFermi
