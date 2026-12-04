/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.SpectralLimit.LimitPotential

/-!
# Uniform convergence of the three one-body fields in Lemma 3.9

The constants in the three difference estimates are independent of time
and of the physical spectral cutoff.
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Set Filter MeasureTheory Topology

variable {N D : ℕ} [NeZero N] {fermionic : Bool} {Vee : Fn D}
variable {ι : Type} {b : HilbertBasis ι ℂ (exchangeSector N D fermionic)} {E : ι → ℝ}
variable {hf : ∀ L : ℝ, {i | E i ≤ L}.Finite}

local notation3 "S" => ↥(exchangeSector N D fermionic)

private theorem differences
    (hD : D ≤ 3) (hv : VeeAssumption Vee) {ρ ρ' ρ'' : ℝ → Fn D} {T B c : ℝ}
    {x₀ : S} (data : DensityData N fermionic x₀.val ρ ρ' ρ'' T c) (hB : 0 ≤ B) :
    ∃ K > 0, ∀ t ∈ Icc 0 T, ∀ a z : Wf N D, MemH12 a → MemH12 z → MemHsN 2 a → MemHsN 2 z →
      normH12Sq a ≤ B → normH12Sq z ≤ B →
      let e := K * normH11Sq (a - z)
      normL2Sq (nxV Vee ρ ρ'' t a - nxV Vee ρ ρ'' t z) ≤ e ∧
        normL2Sq (divCurrent a - divCurrent z) ≤ e ∧
        normL2Sq (nxU Vee ρ ρ' ρ'' T t a - nxU Vee ρ ρ' ρ'' T t z) ≤ e := by
  obtain ⟨Cv,hv0,hv'⟩ := data.nx_V_lip hD hv
  obtain ⟨Cj,hj0,hj⟩ := nx_dj_lip (N := N) hD
  obtain ⟨Cu,hu0,hu⟩ := data.nx_U_lip hD hv
  obtain ⟨_,_,hq⟩ := nx_qPsi_bound (N := N) hD hv
  let K := 1+Cv*(2*B)+Cj*(4*B)+Cu*(2*B)
  refine ⟨K,by dsimp [K]; positivity,fun t ht a z ha hz ha2 hz2 hab hzb => ?_⟩
  have h11a := nx_H11_le_H12 ha
  have h11z := nx_H11_le_H12 hz
  have he := normH11Sq_nonneg' (a - z)
  have hsum : normH12Sq a + normH12Sq z ≤ 2*B := by linarith
  have hmix : normH11Sq a + normH11Sq z ≤ 4*B := by linarith [h11a.2,h11z.2]
  have hqa := (hq _ ha).1
  have hqz := (hq _ hz).1
  have hra := paper_aux_isReal_qPsi hD hv ha
  have hrz := paper_aux_isReal_qPsi hD hv hz
  have h1 := hv' t ht a z ha hz hqa hqz hra hrz
  have h1' := h1.trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (nx_H1_le_H11 (h11a.1.sub h11z.1)) hv0)
    hsum (add_nonneg (normH12Sq_nonneg' ha) (normH12Sq_nonneg' hz)) (mul_nonneg hv0 he))
  have h2' := ((hj a z ha2 hz2 h11a.1 h11z.1).2).trans
    (mul_le_mul_of_nonneg_left hmix (mul_nonneg hj0 he))
  have h3' := (hu t ht a z ha hz ha2 hz2 hqa hqz hra hrz).trans
    (mul_le_mul_of_nonneg_left hsum (mul_nonneg hu0 he))
  have hK (C : ℝ) (hC : C ≤ K) : C*normH11Sq (a - z) ≤ K*normH11Sq (a - z) :=
    mul_le_mul_of_nonneg_right hC he
  have hs : 0 ≤ Cv*(2*B) := by positivity
  have hj' : 0 ≤ Cj*(4*B) := by positivity
  have hu' : 0 ≤ Cu*(2*B) := by positivity
  dsimp only
  exact ⟨h1'.trans (by calc _ = Cv*(2*B)*normH11Sq (a - z) := by ring
                         _ ≤ _ := hK _ (by dsimp only [K]; linarith)),
    h2'.trans (by calc _ = Cj*(4*B)*normH11Sq (a - z) := by ring
                       _ ≤ _ := hK _ (by dsimp only [K]; linarith)),
    h3'.trans (by calc _ = Cu*(2*B)*normH11Sq (a - z) := by ring
                       _ ≤ _ := hK _ (by dsimp only [K]; linarith))⟩

/-- Uniform strong L² convergence of the genuine elliptic field, divergence
of current and feedback on the closed compactness interval. -/
theorem SpectralLimitData.uniform_fields
    (he : ∀ i, MemHsN 2 (b i).val ∧ hamAct Vee 0 (b i).val = (E i : ℂ) • (b i).val)
    (hD : D ≤ 3) (hv : VeeAssumption Vee) {ρ ρ' ρ'' : ℝ → Fn D} {T τ B c : ℝ}
    (hτ : τ ∈ Ioc 0 T) {x₀ : S} (data : DensityData N fermionic x₀.val ρ ρ' ρ'' T c)
    {L : ℕ → ℝ} {ψ : (n : ℕ) → ℝ → (b.energyProjection E hf (L n)).range} {x : ℝ → S}
    (d : SpectralLimitData b E hf Vee ρ ρ' ρ'' T τ B x₀ L ψ x) :
    let Φ := fun t => ((x t).val : Wf N D)
    let V := fun t => nxV Vee ρ ρ'' t (Φ t)
    let W := nlsPot V ρ' Φ
    let z := fun n t => ((ψ n t).val.val : Wf N D)
    let A := fun n t => nxU Vee ρ ρ' ρ'' T t (z n t)
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ t ∈ Icc 0 τ,
      normL2Sq (nxV Vee ρ ρ'' t (z n t) - V t) < ε ∧
      normL2Sq (divCurrent (z n t) - divCurrent (Φ t)) < ε ∧ normL2Sq (A n t - W t) < ε := by
  let Φ (t : ℝ) : Wf N D := (x t).val
  have sub : Icc 0 τ ⊆ Icc 0 T := Icc_subset_Icc le_rfl hτ.2
  have h₀ := d.limit_h12 0 ⟨le_rfl,hτ.1.le⟩
  obtain ⟨K,hK,hk⟩ := differences hD hv data ((normH12Sq_nonneg' h₀.1).trans h₀.2)
  dsimp only
  intro ε hε
  filter_upwards [d.uniform_h11 (ε/K) (div_pos hε hK)] with n hn
  intro t ht
  have hz₂ := ((spectral_current_control b E hf (L n) he hD hv).choose_spec.2 (ψ n t)).1
  have h := hk t (sub ht) _ _ (d.approx_h12 n t ht).1 (d.limit_h12 t ht).1
    hz₂ (d.limit_h2 t ht).1 (d.approx_h12 n t ht).2 (d.limit_h12 t ht).2
  have small := (lt_div_iff₀ hK).1 (hn t ht)
  rw [mul_comm] at small
  refine ⟨h.1.trans_lt small,h.2.1.trans_lt small,?_⟩
  change normL2Sq (nxU _ _ _ _ _ _ _ - nlsPot _ _ Φ t) < ε
  have eq : nlsPot (fun s => nxV Vee ρ ρ'' s (Φ s)) ρ' Φ t =
      nxU Vee ρ ρ' ρ'' T t (Φ t) := by
    simp only [nlsPot, nxU,nx_clamp_of_mem (sub ht)]
  rw [eq]
  exact h.2.2.trans_lt small

omit [NeZero N] in
private theorem continuous_composition {τ : ℝ} {a : ℝ → Wf N D}
    (F : ℝ → Wf N D → Fn D) (K : ℝ)
    (hstate : ∀ t ∈ Icc 0 τ, Tendsto (fun s => normH11Sq (a s - a t)) (𝓝[Icc 0 τ] t) (𝓝 0))
    (hm : ∀ s ∈ Icc 0 τ, ∀ t ∈ Icc 0 τ, MemL2 (F s (a t)))
    (hfixed : ∀ t ∈ Icc 0 τ, Tendsto (fun s => normL2Sq (F s (a t) - F t (a t)))
      (𝓝[Icc 0 τ] t) (𝓝 0))
    (hdiff : ∀ s ∈ Icc 0 τ, ∀ t ∈ Icc 0 τ,
      normL2Sq (F s (a s) - F s (a t)) ≤ K * normH11Sq (a s - a t)) :
    ContHs 0 (fun t => F t (a t)) τ := by
  refine ⟨fun t ht => (qb_memHs_zero (hm t ht t ht)).1,fun t ht => ?_⟩
  have h := (((hstate t ht).const_mul K).const_mul 2).add ((hfixed t ht).const_mul 2)
  simp only [mul_zero,add_zero] at h
  have hl : Tendsto (fun s => normL2Sq (F s (a s) - F t (a t))) (𝓝[Icc 0 τ] t) (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => nx_normL2Sq_nonneg _) ?_ h
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (nx_normL2Sq_sub_le (qb_memL2_sub (hm s hs s hs) (hm s hs t ht))
      (qb_memL2_sub (hm s hs t ht) (hm t ht t ht))).trans
      (add_le_add (mul_le_mul_of_nonneg_left (hdiff s hs t ht) zero_le_two) le_rfl)
  simpa only [vc_normHsSq_zero,mul_zero] using hl.const_mul 2

private theorem continuous_along {ρ ρ' ρ'' : ℝ → Fn D} {T τ c B : ℝ} {x₀ : S}
    (hD : D ≤ 3) (hv : VeeAssumption Vee) (data : DensityData N fermionic x₀.val ρ ρ' ρ'' T c)
    (hτ : τ ∈ Ioc 0 T) (a : ℝ → Wf N D)
    (ha : ∀ t ∈ Icc 0 τ, MemH12 (a t) ∧ normH12Sq (a t) ≤ B ∧ MemHsN 2 (a t))
    (hc : ∀ t ∈ Icc 0 τ, Tendsto (fun s => normH11Sq (a s - a t)) (𝓝[Icc 0 τ] t) (𝓝 0)) :
    ContHs 0 (fun t => nxV Vee ρ ρ'' t (a t)) τ ∧ ContHs 0 (fun t => divCurrent (a t)) τ ∧
      ContHs 0 (fun t => nxU Vee ρ ρ' ρ'' T t (a t)) τ := by
  have sub : Icc 0 τ ⊆ Icc 0 T := Icc_subset_Icc le_rfl hτ.2
  have h0 := ha 0 ⟨le_rfl,hτ.1.le⟩
  obtain ⟨K,_,hk⟩ := differences hD hv data ((normH12Sq_nonneg' h0.1).trans h0.2.1)
  have hb s (hs : s ∈ Icc 0 τ) t (ht : t ∈ Icc 0 τ) := hk s (sub hs) (a s) (a t)
    (ha s hs).1 (ha t ht).1 (ha s hs).2.2 (ha t ht).2.2 (ha s hs).2.1 (ha t ht).2.1
  obtain ⟨_,_,hq⟩ := nx_qPsi_bound (N := N) hD hv
  obtain ⟨_,_,hj⟩ := du_divCurrent_bound (N := N) hD
  have hJ t (ht : t ∈ Icc 0 τ) := (hj _ (ha t ht).1).1.memL2
  have hV t (ht : t ∈ Icc 0 τ) := data.nx_V_cont (Vee := Vee) hD (ha t ht).1
    (hq _ (ha t ht).1).1 (paper_aux_isReal_qPsi hD hv (ha t ht).1)
  refine ⟨continuous_composition (nxV Vee ρ ρ'') K hc
    (fun s hs t ht => ((hV t ht).1 s (sub hs)).memL2)
    (fun t ht => ?_) (fun s hs t ht => (hb s hs t ht).1),
    continuous_composition (fun _ u => divCurrent u) K hc (fun _ _ t ht => hJ t ht)
      (fun t _ => by simpa [normL2Sq] using (tendsto_const_nhds (x := (0 : ℝ))))
      (fun s hs t ht => (hb s hs t ht).2.1),
    continuous_composition (nxU Vee ρ ρ' ρ'' T) K hc (fun s hs t ht => ?_) (fun t ht => ?_)
      (fun s hs t ht => (hb s hs t ht).2.2)⟩
  · apply squeeze_zero' (Eventually.of_forall fun _ => nx_normL2Sq_nonneg _) _
      (((hV t ht).2 t (sub ht)).mono_left (nhdsWithin_mono t sub))
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact nx_normL2Sq_le_H2 (((hV t ht).1 s (sub hs)).sub ((hV t ht).1 t (sub ht)))
  · simp only [nxU,nx_clamp_of_mem (sub hs)]
    exact (nx_normL2Sq_three ((hV t ht).1 s (sub hs)).memL2 (hJ t ht)
      (data.mem_D.2.2.1.1 s (sub hs)).memL2).1
  · exact (data.nx_U_time hD (ha t ht).1 (hq _ (ha t ht).1).1
      (paper_aux_isReal_qPsi hD hv (ha t ht).1) (sub ht)).mono_left (nhdsWithin_mono t sub)

/-- Each finite and limiting field is L²-continuous on the closed interval.
The limiting divergence of the current has a uniform H¹ bound. -/
theorem SpectralLimitData.continuous_fields
    (he : ∀ i, MemHsN 2 (b i).val ∧ hamAct Vee 0 (b i).val = (E i : ℂ) • (b i).val)
    (hD : D ≤ 3) (hv : VeeAssumption Vee) {ρ ρ' ρ'' : ℝ → Fn D} {T τ B c : ℝ}
    (hτ : τ ∈ Ioc 0 T) {x₀ : S} (data : DensityData N fermionic x₀.val ρ ρ' ρ'' T c)
    {L : ℕ → ℝ} {ψ : (n : ℕ) → ℝ → (b.energyProjection E hf (L n)).range} {x : ℝ → S}
    (d : SpectralLimitData b E hf Vee ρ ρ' ρ'' T τ B x₀ L ψ x) :
    let Φ := fun t => ((x t).val : Wf N D)
    let V := fun t => nxV Vee ρ ρ'' t (Φ t)
    let W := nlsPot V ρ' Φ
    let z := fun n t => ((ψ n t).val.val : Wf N D)
    let A := fun n t => nxU Vee ρ ρ' ρ'' T t (z n t)
    (∀ n, ContHs 0 (fun t => nxV Vee ρ ρ'' t (z n t)) τ ∧
      ContHs 0 (fun t => divCurrent (z n t)) τ ∧ ContHs 0 (A n) τ) ∧
      ContHs 0 V τ ∧ ContHs 0 (fun t => divCurrent (Φ t)) τ ∧ ContHs 0 W τ ∧
      BddHs 1 (fun t => divCurrent (Φ t)) τ := by
  have sub : Icc 0 τ ⊆ Icc 0 T := Icc_subset_Icc le_rfl hτ.2
  let Φ (t : ℝ) : Wf N D := (x t).val
  have hm (t : ℝ) (ht : t ∈ Icc 0 τ) := d.limit_h12 t ht
  have hc := continuous_along hD hv data hτ Φ (fun t ht =>
    ⟨(hm t ht).1,(hm t ht).2,(d.limit_h2 t ht).1⟩) d.continuous_h11
  have eq (t : ℝ) (ht : t ∈ Icc 0 τ) :
      nlsPot (fun s => nxV Vee ρ ρ'' s (Φ s)) ρ' Φ t = nxU Vee ρ ρ' ρ'' T t (Φ t) := by
    simp only [nxU,nlsPot,nx_clamp_of_mem (sub ht)]
  obtain ⟨J,hJ,hj⟩ := du_divCurrent_bound (N := N) hD
  dsimp only
  refine ⟨fun n => ?_,hc.1,hc.2.1,⟨fun t ht => eq t ht ▸ hc.2.2.1 t ht,fun t ht => ?_⟩,
    J*B^2,fun t ht => ⟨(hj _ (hm t ht).1).1,(hj _ (hm t ht).1).2.trans
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (normH12Sq_nonneg' (hm t ht).1) (hm t ht).2 2) hJ)⟩⟩
  · apply continuous_along hD hv data hτ (fun t => (ψ n t).val.val) (B := B)
      (fun t ht => ⟨(d.approx_h12 n t ht).1,(d.approx_h12 n t ht).2,(d.approx_h2 n t ht).1⟩)
    intro t ht
    obtain ⟨C,hC,hb⟩ := spectral_current_control b E hf (L n) he hD hv
    have hz := ((d.ode n t (sub ht)).mono sub).continuousWithinAt
    have hl := ((tendsto_iff_norm_sub_tendsto_zero.mp hz).pow 2).const_mul (2*C)
    simp only [zero_pow two_ne_zero,mul_zero] at hl
    apply squeeze_zero (fun _ => normH11Sq_nonneg' _) _ hl
    intro s
    obtain ⟨_,h1,h2,_⟩ := hb (ψ n s - ψ n t)
    exact (nx_H11_le_H12 h1).2.trans (by linarith)
  · apply (hc.2.2.2 t ht).congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    dsimp only [Φ] at eq ⊢
    rw [eq s hs,eq t ht]

end DFT.Continuum.Torus.TimeDependent.Density
