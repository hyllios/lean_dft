/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TDDFT.ViscositySpectralODE
import DFT.Continuum.Torus.TDDFT.PaperWeak39

/-!
# Weak limits of the viscosity-dependent fields

## Main results

* `viscosity_limit_potential` extracts the Bochner weak limit from normalized
  spectral solutions and identifies it with the ν-dependent constitutive field.
-/

namespace DFT.Continuum.Torus.TDDFT

open Set Filter MeasureTheory Topology

variable {N D : ℕ} [NeZero N] {fermionic : Bool} {Vee : Fn D}
variable {ι : Type} {b : HilbertBasis ι ℂ (exchangeSector N D fermionic)} {E : ι → ℝ}
variable {hf : ∀ L : ℝ, {i | E i ≤ L}.Finite}

local notation3 "S" => ↥(exchangeSector N D fermionic)

private theorem limit_spatial (ν : ℝ) (hD : D ≤ 3) (hv : VeeAssumption Vee) {x₀ : S}
    {ρ ρ' ρ'' : ℝ → Fn D} {T c : ℝ} (data : DensityData N fermionic x₀.val ρ ρ' ρ'' T c) (B : ℝ) :
    ∃ K ≥ 0, ∀ t ∈ Icc 0 T, ∀ a : Wf N D, MemH12 a → normH12Sq a ≤ B →
      let v := nxV Vee ρ ρ'' t a
      let w := nxUViscosity ν Vee ρ ρ' ρ'' T t a
      (IsReal v ∧ IsVPsi Vee ρ ρ'' t a v) ∧ normHsSq 2 v ≤ K ∧
        MemHs 1 w ∧ normHsSq 1 w ≤ K := by
  obtain ⟨_, _, hQ⟩ := nx_qPsi_bound (N := N) hD hv
  obtain ⟨_, _, hV⟩ := data.nx_V_spec (Vee := Vee) hD
  obtain ⟨C, hC, hvb⟩ := paper_aux_V_bound hD hv data
  obtain ⟨J, hJ, hjb⟩ := du_divCurrent_bound (N := N) hD
  obtain ⟨_, _, hr, _, _⟩ := data.mem_D
  obtain ⟨R, hR⟩ := hr.bdd
  let A := C * (1 + B) ^ 2
  let K := 4*A + 2*ν^2*(2*(J*B^2)+4*max R 0)
  have hA : 0 ≤ A := mul_nonneg hC (sq_nonneg _)
  have hJB : 0 ≤ J * B ^ 2 := mul_nonneg hJ (sq_nonneg _)
  have hK : A ≤ K := by
    have hp : 0 ≤ 2*ν^2*(2*(J*B^2)+4*max R 0) := by positivity
    dsimp only [K]; linarith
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
  have hg := hj1.neg.sub hr1
  have he : nxUViscosity ν Vee ρ ρ' ρ'' T t a = v - (-ν) • (-divCurrent a - ρ' t) := by
    simp only [nxUViscosity, nx_clamp_of_mem ht, v, neg_smul, sub_neg_eq_add]
  rw [he]
  refine ⟨⟨hvr, hvs⟩, hv2.trans hK, hv1.sub (hg.smul (-ν)), ?_⟩
  have hh := du_normHsSq_sub_le hv1 (hg.smul (-ν))
  have hsub := du_normHsSq_sub_le hj1.neg hr1
  rw [du_normHsSq_neg] at hsub
  have hscale (f : Fn D) : normHsSq 1 ((-ν) • f) = ν^2 * normHsSq 1 f := by
    simp only [normHsSq, Pi.smul_apply, norm_smul, norm_neg, Real.norm_eq_abs,
      mul_pow, sq_abs, ← tsum_mul_left]
    exact tsum_congr fun _ => by ring
  rw [hscale] at hh
  have hv1b := du_normHsSq_le_of_le (s := 1) (by decide : 1 ≤ 2) hvs.1
  have hr1b := du_normHsSq_le_of_le (s := 1) (by decide : 1 ≤ 2) (hR t ht).1
  have hgb : normHsSq 1 (-divCurrent a - ρ' t) ≤ 2*(J*B^2)+4*max R 0 := by
    linarith [(hR t ht).2.trans (le_max_left R 0)]
  dsimp only [K]
  nlinarith only [hh, hv1b, hv2, mul_le_mul_of_nonneg_left hgb (sq_nonneg ν)]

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

set_option maxHeartbeats 950000 in -- Compare finite and limiting Sobolev representatives.
/-- A subsequence of the actual projected feedback fields has exactly the weak
limit and energy bound asserted by the physical nonlinear relation. -/
theorem viscosity_limit_potential {ν : ℝ}
    (he : ∀ i, MemHsN 2 (b i).val ∧ hamAct Vee 0 (b i).val = (E i : ℂ) • (b i).val)
    (hD : D ≤ 3) (hv : VeeAssumption Vee) {ρ ρ' ρ'' : ℝ → Fn D} {T τ B c : ℝ}
    (hτ : τ ∈ Ioc 0 T) {x₀ : S} (data : DensityData N fermionic x₀.val ρ ρ' ρ'' T c)
    {L : ℕ → ℝ} {ψ : (n : ℕ) → ℝ → (b.energyProjection E hf (L n)).range} {x : ℝ → S}
    (d : SpectralFlowLimitData b E hf Vee (nxUViscosity ν Vee ρ ρ' ρ'' T) T τ B x₀ L ψ x) :
    let Ψ := fun t => ((x t).val : Wf N D)
    let V := fun t => nxV Vee ρ ρ'' t (Ψ t)
    let A := fun n t => nxUViscosity ν Vee ρ ρ' ρ'' T t (ψ n t).val.val
    let W := nlsPotViscosity ν V ρ' Ψ
    SpectralPotentialLimit Vee ρ ρ'' V W A Ψ τ B ∧ SpectralWeakPotentialWitness τ B A W := by
  let X (t : ℝ) : Wf N D := (x t).val
  let V (t : ℝ) := nxV Vee ρ ρ'' t (X t)
  let W := nlsPotViscosity ν V ρ' X
  let U (t : ℝ) (a : Wf N D) := nxUViscosity ν Vee ρ ρ' ρ'' T t a
  let A (n : ℕ) (t : ℝ) := U t (ψ n t).val.val
  have hsub : Icc 0 τ ⊆ Icc 0 T := Icc_subset_Icc le_rfl hτ.2
  have heq (t : ℝ) (ht : t ∈ Icc 0 τ) : W t = U t (X t) := by
    simp only [U, W, nlsPotViscosity, V, nxUViscosity, nx_clamp_of_mem (hsub ht)]
  obtain ⟨K, hK, hk⟩ := limit_spatial ν hD hv data B
  have hX t (ht : t ∈ Icc 0 τ) := hk t (hsub ht) (X t)
    (d.limit_h12 t ht).1 (d.limit_h12 t ht).2
  have hW t (ht : t ∈ Icc 0 τ) : MemHs 1 (W t) ∧ normHsSq 1 (W t) ≤ K := by
    rw [heq t ht]
    exact (hX t ht).2.2
  have hA n t (ht : t ∈ Icc 0 τ) := hk t (hsub ht) (ψ n t).val.val
    (d.approx_h12 n t ht).1 (d.approx_h12 n t ht).2
  have h2A n t : MemHs 2 (A n t) :=
    (viscosity_spectral_field b E hf he ν hD hv data (L n)).1 t (ψ n t)
  obtain ⟨_, _, hQ⟩ := nx_qPsi_bound (N := N) hD hv
  obtain ⟨C, hC, hU⟩ := viscosity_field_lipschitz ν hD hv data
  have hlip (t : ℝ) (ht : t ∈ Icc 0 τ) (a z : Wf N D)
      (ha : MemH12 a ∧ normH12Sq a ≤ B) (hz : MemH12 z ∧ normH12Sq z ≤ B)
      (ha2 : MemHsN 2 a) (hz2 : MemHsN 2 z) :
      normL2Sq (U t a - U t z) ≤ C * normH11Sq (a - z) * (2 * B) := by
    apply (hU t (hsub ht) a z ha.1 hz.1 ha2 hz2).trans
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
    have htime := (viscosity_field_time ν hD data h12 (hQ _ h12).1 (paper_aux_isReal_qPsi hD hv h12)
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
  have h2 n t (z : (b.energyProjection E hf (L n)).range) : MemHs 2 (U t z.val.val) :=
    (viscosity_spectral_field b E hf he ν hD hv data (L n)).1 t z
  have hcoord n q : ContinuousOn (fun t => A n t q) (Icc 0 τ) := by
    obtain ⟨_, _, hlip, _, htme⟩ := viscosity_spectral_field b E hf he ν hD hv data (L n)
    obtain ⟨K, _, hk⟩ := hlip 1
    intro t ht
    have hct := ((d.ode n t (hsub ht)).mono hsub).continuousWithinAt
    have hdiff : Tendsto (fun s => ‖ψ n s - ψ n t‖ ^ 2) (𝓝[Icc 0 τ] t) (𝓝 0) := by
      simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hct).pow 2
    have hl := ((hdiff.const_mul (2*K)).add
      (((htme (ψ n t) t).mono_left nhdsWithin_le_nhds).const_mul 2))
    simp only [mul_zero, add_zero] at hl
    apply limit_coeff (Eventually.of_forall fun s =>
      qb_memL2_sub (h2 n s _).memL2 (h2 n t _).memL2) _ q
    refine squeeze_zero' (Eventually.of_forall fun _ => nx_normL2Sq_nonneg _) ?_ hl
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hb := hk s (ψ n s) (ψ n t) (d.unit n s (hsub hs)).le (d.unit n t (hsub ht)).le
    have hh := nx_normL2Sq_sub_le
      (qb_memL2_sub (h2 n s (ψ n s)).memL2 (h2 n s (ψ n t)).memL2)
      (qb_memL2_sub (h2 n s (ψ n t)).memL2 (h2 n t (ψ n t)).memL2)
    exact hh.trans (by linarith)
  have hM n t (ht : t ∈ Icc 0 τ) : normL2Sq (A n t) ≤ K :=
    (nx_normL2Sq_le_H1 (hA n t ht).2.2.1).trans (hA n t ht).2.2.2
  have weak : SpectralWeakPotentialWitness τ B A W := by
    apply spectral_potential_weak_subsequence hτ.1.le (A := A) (W := W)
      (fun n t _ => h2A n t) hcoord _ _ d.potential_integrable d.potential_bound
    · intro t ht q
      exact limit_coeff (Eventually.of_forall fun n =>
        qb_memL2_sub (h2A n t).memL2 (hW t ht).1.memL2) (hconv t ht) q
    · intro q
      refine ⟨√K, fun n t ht => Real.le_sqrt_of_sq_le ?_⟩
      exact ((h2A n t).memL2.le_tsum q fun _ _ => sq_nonneg _).trans (hM n t ht)
  refine ⟨?_, weak⟩
  obtain ⟨_, _, y, _, _, _, hid, hy⟩ := weak
  have hf := weak_potential_H2_bound (W := W) hτ.1.le y hid hy
  exact ⟨fun t ht => (hX t ht).1, ⟨K, fun t ht => ⟨(hX t ht).1.2.1, (hX t ht).2.1⟩⟩,
    ⟨K, hW⟩, hcont, hconv, ⟨K, hK, hM⟩, hf.1, hf.2.1, hf.2.2⟩

end DFT.Continuum.Torus.TDDFT
