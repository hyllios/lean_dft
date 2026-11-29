/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TDDFT.SpectralCompactness
import DFT.Continuum.Torus.TDDFT.SpectralFatou

/-!
# The physical potential along the compact spectral limit

## Main results

The elliptic potential of the limiting state solves the density inversion equation. Its
Schrödinger potential is continuous in L², bounded in H¹ and square integrable in H².
Statements are (statement pending approval).
-/

namespace DFT.Continuum.Torus.TDDFT

open Set Filter MeasureTheory Topology

variable {N D : ℕ} [NeZero N] {fermionic : Bool} {Vee : Fn D}
variable {ι : Type} {b : HilbertBasis ι ℂ (exchangeSector N D fermionic)} {E : ι → ℝ}
variable {hf : ∀ L : ℝ, {i | E i ≤ L}.Finite}

local notation3 "S" => ↥(exchangeSector N D fermionic)

/-- The elliptic and Schrödinger potentials, with the convergence and bounds of Lemma 3.9. -/
structure SpectralPotentialLimit (Vee : Fn D) (ρ ρ'' V W : ℝ → Fn D) (A : ℕ → ℝ → Fn D)
    (Ψ : ℝ → Wf N D) (τ B : ℝ) : Prop where
  spec : ∀ t ∈ Icc 0 τ, IsReal (V t) ∧ IsVPsi Vee ρ ρ'' t (Ψ t) (V t)
  elliptic : BddHs 2 V τ
  bounded : BddHs 1 W τ
  continuous : ∀ t ∈ Icc 0 τ,
    Tendsto (fun r => normL2Sq (W r - W t)) (𝓝[Icc 0 τ] t) (𝓝 0)
  converge : ∀ t ∈ Icc 0 τ, Tendsto (fun n => normL2Sq (A n t - W t)) atTop (𝓝 0)
  uniform : ∃ M ≥ 0, ∀ n, ∀ t ∈ Icc 0 τ, normL2Sq (A n t) ≤ M
  ae_h2 : ∀ᵐ t ∂volume.restrict (Icc 0 τ), MemHs 2 (W t)
  integrable : IntervalIntegrable (fun t => normHsSq 2 (W t)) volume 0 τ
  integral_le : (∫ t in (0 : ℝ)..τ, normHsSq 2 (W t)) ≤ B

private theorem limit_spatial (hD : D ≤ 3) (hv : VeeAssumption Vee) {x₀ : S}
    {ρ ρ' ρ'' : ℝ → Fn D} {T c : ℝ} (data : DensityData N fermionic x₀.val ρ ρ' ρ'' T c) (B : ℝ) :
    ∃ K ≥ 0, ∀ t ∈ Icc 0 T, ∀ a : Wf N D, MemH12 a → normH12Sq a ≤ B →
      let v := nxV Vee ρ ρ'' t a
      let w := nxU Vee ρ ρ' ρ'' T t a
      (IsReal v ∧ IsVPsi Vee ρ ρ'' t a v) ∧ normHsSq 2 v ≤ K ∧
        MemHs 1 w ∧ normHsSq 1 w ≤ K := by
  obtain ⟨_, _, hQ⟩ := nx_qPsi_bound (N := N) hD hv
  obtain ⟨_, _, hV⟩ := data.nx_V_spec (Vee := Vee) hD
  obtain ⟨C, hC, hvb⟩ := paper_aux_V_bound hD hv data
  obtain ⟨J, hJ, hjb⟩ := du_divCurrent_bound (N := N) hD
  obtain ⟨_, _, hr, _, _⟩ := data.mem_D
  obtain ⟨R, hR⟩ := hr.bdd
  let A := C * (1 + B) ^ 2
  let K := 8 * A + 4 * (J * B ^ 2) + 4 * max R 0
  have hA : 0 ≤ A := mul_nonneg hC (sq_nonneg _)
  have hJB : 0 ≤ J * B ^ 2 := mul_nonneg hJ (sq_nonneg _)
  have hK : A ≤ K := by dsimp [K]; linarith [le_max_right R 0]
  refine ⟨K, hA.trans hK, fun t ht a ha hab => ?_⟩
  let v := nxV Vee ρ ρ'' t a
  obtain ⟨hvr, hvs, _⟩ := hV t ht a ha (hQ a ha).1 (paper_aux_isReal_qPsi hD hv ha)
  have hn := normH12Sq_nonneg' ha
  have hv2 : normHsSq 2 v ≤ A :=
    (hvb t ht a ha v hvs).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith) (add_le_add le_rfl hab) 2) hC)
  have hv1 := memHs_mono (by decide : 1 ≤ 2) hvs.1
  have hr1 := memHs_mono (by decide : 1 ≤ 2) (hR t ht).1
  obtain ⟨hj1, hj⟩ := hjb a ha
  have hj' := hj.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn hab 2) hJ)
  refine ⟨⟨hvr, hvs⟩, hv2.trans hK, ?_, ?_⟩
  · simpa only [nxU, nx_clamp_of_mem ht] using (hv1.sub hj1).sub hr1
  · rw [nxU, nx_clamp_of_mem ht]
    change normHsSq 1 (v - divCurrent a - ρ' t) ≤ K
    have hv1b := du_normHsSq_le_of_le (by decide : 1 ≤ 2) hvs.1
    have hr1b := du_normHsSq_le_of_le (by decide : 1 ≤ 2) (hR t ht).1
    have hsub := du_normHsSq_sub_le hv1 hj1
    have hsub' := du_normHsSq_sub_le (hv1.sub hj1) hr1
    change normHsSq 1 v ≤ 2 * normHsSq 2 v at hv1b
    change normHsSq 1 (v - divCurrent a) ≤ _ at hsub
    change normHsSq 1 (v - divCurrent a - ρ' t) ≤ 2 * normHsSq 1 (v - divCurrent a) + _ at hsub'
    dsimp only [K]
    linarith [(hR t ht).2.trans (le_max_left R 0)]

private theorem limit_coeff {α : Type*} {l : Filter α} {f : α → Fn D} {g : Fn D}
    (hm : ∀ᶠ i in l, MemL2 (f i - g))
    (hc : Tendsto (fun i => normL2Sq (f i - g)) l (𝓝 0)) (q : Mom D) :
    Tendsto (fun i => f i q) l (𝓝 (g q)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have h := hc.sqrt
  rw [Real.sqrt_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h
  filter_upwards [hm] with i hi
  exact Real.le_sqrt_of_sq_le (hi.le_tsum q fun _ _ => sq_nonneg _)

set_option maxHeartbeats 800000 in -- Estimates use both the sector and Fourier coefficient types.
/-- The self-consistent potentials of normalized spectral solutions converge to the physical
potential of their mixed-norm limit. All time estimates hold up to both endpoints. -/
theorem SpectralLimitData.potential
    (he : ∀ i, MemHsN 2 (b i).val ∧ hamAct Vee 0 (b i).val = (E i : ℂ) • (b i).val)
    (hD : D ≤ 3) (hv : VeeAssumption Vee) {ρ ρ' ρ'' : ℝ → Fn D} {T τ B c : ℝ}
    (hτ : τ ∈ Ioc 0 T) {x₀ : S} (data : DensityData N fermionic x₀.val ρ ρ' ρ'' T c)
    {L : ℕ → ℝ} {ψ : (n : ℕ) → ℝ → (b.energyProjection E hf (L n)).range} {x : ℝ → S}
    (d : SpectralLimitData b E hf Vee ρ ρ' ρ'' T τ B x₀ L ψ x) :
    let Ψ := fun t => ((x t).val : Wf N D)
    let V := fun t => nxV Vee ρ ρ'' t (Ψ t)
    SpectralPotentialLimit Vee ρ ρ'' V (nlsPot V ρ' Ψ)
      (fun n t => nxU Vee ρ ρ' ρ'' T t (ψ n t).val.val) Ψ τ B := by
  let X (t : ℝ) : Wf N D := (x t).val
  let V (t : ℝ) := nxV Vee ρ ρ'' t (X t)
  let W := nlsPot V ρ' X
  let U (t : ℝ) (a : Wf N D) := nxU Vee ρ ρ' ρ'' T t a
  let A (n : ℕ) (t : ℝ) := U t (ψ n t).val.val
  have hsub : Icc 0 τ ⊆ Icc 0 T := Icc_subset_Icc le_rfl hτ.2
  have heq (t : ℝ) (ht : t ∈ Icc 0 τ) : W t = U t (X t) := by
    simp only [U, W, nlsPot, V, nxU, nx_clamp_of_mem (hsub ht)]
  obtain ⟨K, hK, hk⟩ := limit_spatial hD hv data B
  have hX t (ht : t ∈ Icc 0 τ) := hk t (hsub ht) (X t)
    (d.limit_h12 t ht).1 (d.limit_h12 t ht).2
  have hW t (ht : t ∈ Icc 0 τ) : MemHs 1 (W t) ∧ normHsSq 1 (W t) ≤ K := by
    rw [heq t ht]
    exact (hX t ht).2.2
  have hA n t (ht : t ∈ Icc 0 τ) := hk t (hsub ht) (ψ n t).val.val
    (d.approx_h12 n t ht).1 (d.approx_h12 n t ht).2
  have h2A n t : MemHs 2 (A n t) :=
    (data.spectralPotential_props b E hf he hD hv (L n)).1 t (ψ n t)
  obtain ⟨_, _, hQ⟩ := nx_qPsi_bound (N := N) hD hv
  obtain ⟨C, hC, hU⟩ := data.nx_U_lip hD hv
  have hlip (t : ℝ) (ht : t ∈ Icc 0 τ) (a z : Wf N D)
      (ha : MemH12 a ∧ normH12Sq a ≤ B) (hz : MemH12 z ∧ normH12Sq z ≤ B)
      (ha2 : MemHsN 2 a) (hz2 : MemHsN 2 z) :
      normL2Sq (U t a - U t z) ≤ C * normH11Sq (a - z) * (2 * B) := by
    apply (hU t (hsub ht) a z ha.1 hz.1 ha2 hz2 (hQ _ ha.1).1 (hQ _ hz.1).1
      (paper_aux_isReal_qPsi hD hv ha.1) (paper_aux_isReal_qPsi hD hv hz.1)).trans
    exact mul_le_mul_of_nonneg_left (by linarith [ha.2, hz.2]) (mul_nonneg hC (normH11Sq_nonneg' _))
  have hconv (t : ℝ) (ht : t ∈ Icc 0 τ) :
      Tendsto (fun n => normL2Sq (A n t - W t)) atTop (𝓝 0) := by
    have h11 : Tendsto (fun n => normH11Sq (((ψ n t).val.val : Wf N D) - X t)) atTop (𝓝 0) := by
      apply tendsto_order.2
      refine ⟨fun a ha => Eventually.of_forall fun n => ha.trans_le (normH11Sq_nonneg' _),
        fun ε hε => (d.uniform_h11 ε hε).mono fun _ hn => hn t ht⟩
    have hlim := (h11.const_mul C).mul_const (2 * B)
    simp only [mul_zero, zero_mul] at hlim
    rw [heq t ht]
    exact squeeze_zero (fun _ => nx_normL2Sq_nonneg _) (fun n => hlip t ht _ _
      (d.approx_h12 n t ht) (d.limit_h12 t ht) (d.approx_h2 n t ht).1 (d.limit_h2 t ht).1) hlim
  have hcont (t : ℝ) (ht : t ∈ Icc 0 τ) :
      Tendsto (fun r => normL2Sq (W r - W t)) (𝓝[Icc 0 τ] t) (𝓝 0) := by
    have h12 := (d.limit_h12 t ht).1
    have htime := (data.nx_U_time hD h12 (hQ _ h12).1 (paper_aux_isReal_qPsi hD hv h12)
      (hsub ht)).mono_left (nhdsWithin_mono t hsub)
    have hlim := ((((d.continuous_h11 t ht).const_mul C).mul_const (2 * B)).const_mul 2).add
      (htime.const_mul 2)
    simp only [mul_zero, zero_mul, add_zero] at hlim
    refine squeeze_zero' (Eventually.of_forall fun _ => nx_normL2Sq_nonneg _) ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [heq r hr, heq t ht]
    have hmid := (hk r (hsub hr) (X t) h12 (d.limit_h12 t ht).2).2.2.1.memL2
    have htri := nx_normL2Sq_sub_le (qb_memL2_sub (hX r hr).2.2.1.memL2 hmid)
      (qb_memL2_sub hmid (hX t ht).2.2.1.memL2)
    have hdiff := hlip r hr _ _ (d.limit_h12 r hr) (d.limit_h12 t ht)
      (d.limit_h2 r hr).1 (d.limit_h2 t ht).1
    exact htri.trans (add_le_add (mul_le_mul_of_nonneg_left hdiff zero_le_two) le_rfl)
  have hcoef (q : Mom D) : ContinuousOn (fun t => W t q) (Icc 0 τ) := fun t ht => by
    apply limit_coeff _ (hcont t ht)
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact qb_memL2_sub (hW r hr).1.memL2 (hW t ht).1.memL2
  obtain ⟨hae, hint, hbound⟩ := spectral_H2_fatou hτ.1.le (fun n t _ => h2A n t)
    (fun t ht q => limit_coeff (Eventually.of_forall fun n =>
      qb_memL2_sub (h2A n t).memL2 (hW t ht).1.memL2) (hconv t ht) q)
    (fun q => (hcoef q).aestronglyMeasurable measurableSet_Icc)
    d.potential_integrable d.potential_bound
  exact ⟨fun t ht => (hX t ht).1, ⟨K, fun t ht => ⟨(hX t ht).1.2.1, (hX t ht).2.1⟩⟩,
    ⟨K, hW⟩, hcont, hconv, ⟨K, hK, fun n t ht =>
      (nx_normL2Sq_le_H1 (hA n t ht).2.2.1).trans (hA n t ht).2.2.2⟩, hae, hint, hbound⟩

end DFT.Continuum.Torus.TDDFT
