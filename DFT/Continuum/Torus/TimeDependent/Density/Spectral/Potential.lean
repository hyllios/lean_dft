/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Literal.Section3
import DFT.Continuum.Torus.TimeDependent.Density.Spectral.Cutoff

/-!
# The self-consistent potential on a spectral subspace

## Main results

* `DensityData.spectralPotential_spec` identifies the elliptic solution on the cutoff space.
* `DensityData.spectralPotential_props` gives the state and time estimates for Lemma 3.6.

The constants may depend on the cutoff energy. Statements are (statement pending approval).
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Complex Filter Set Topology
open scoped lp

variable {D N : ℕ} [NeZero N] {Vee : Fn D} {fermionic : Bool}
variable {Ψ₀ : Wf N D} {ρ ρ' ρ'' : ℝ → Fn D} {T c : ℝ}
variable {ι : Type} (b : HilbertBasis ι ℂ (exchangeSector N D fermionic)) (E : ι → ℝ)
variable (hf : ∀ L : ℝ, {i | E i ≤ L}.Finite)
variable (he : ∀ i, MemHsN 2 (b i).val ∧ hamAct Vee 0 (b i).val = (E i : ℂ) • (b i).val)

omit [NeZero N] in
private theorem spectral_weight_norm (a : Wf N D) (p : Fin N → Mom D) :
    ‖rgMul (fun q => 1 + kSq q) a p‖ ^ 2 =
      (1 + kSq (totalMom p)) ^ 2 * ‖a p‖ ^ 2 := by
  rw [rgMul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (bracket_pos _).le,
    mul_pow]

omit [NeZero N] in
private theorem spectral_weight_control {a : Wf N D}
    (ha : MemHsN 2 (rgMul (fun q => 1 + kSq q) a)) :
    MemH12 a ∧ normH12Sq a ≤ 2 * normHsSqN 2 (rgMul (fun q => 1 + kSq q) a) := by
  let v := rgMul (fun q => 1 + kSq q) a
  have h1 := ne_memHsN_one ha
  have hle (p : Fin N → Mom D) :
      (1 + kSq (totalMom p) ^ 2) * (1 + kSqN p) * ‖a p‖ ^ 2 ≤
        (1 + kSqN p ^ 1) * ‖v p‖ ^ 2 := by
    rw [spectral_weight_norm, pow_one]
    have h : 1 + kSq (totalMom p) ^ 2 ≤ (1 + kSq (totalMom p)) ^ 2 := by
      nlinarith [kSq_nonneg (totalMom p)]
    rw [mul_comm (1 + kSq (totalMom p) ^ 2), mul_assoc]
    have := kSqN_nonneg p
    gcongr
  have hm : MemH12 a := Summable.of_nonneg_of_le
    (fun p => by have := kSqN_nonneg p; positivity) hle h1.1
  exact ⟨hm, (hm.tsum_le_tsum hle h1.1).trans h1.2⟩

private theorem spectral_divCurrent (hD : D ≤ 3) {a : Wf N D}
    (ha : MemHsN 2 (rgMul (fun q => 1 + kSq q) a)) : MemHs 2 (divCurrent a) := by
  have hs := summable_totWeight_two (spectral_weight_control ha).1
  have hlap : Summable fun p => totWeight 2 p * ‖lapOne a p‖ ^ 2 := by
    refine Summable.of_nonneg_of_le (fun p => mul_nonneg
      ((zero_le_one.trans (ne_one_le_totWeight (by norm_num : (0 : ℝ) ≤ 2) p))) (sq_nonneg _))
      (fun p => ?_) ha
    rw [spectral_weight_norm, totWeight, Real.rpow_two, lapOne, norm_mul, norm_neg,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (kSq_nonneg _), mul_pow]
    rw [← mul_assoc, mul_comm ((1 + kSq (totalMom p)) ^ 2), mul_assoc]
    have h : kSq (p 0) ^ 2 ≤ 1 + kSqN p ^ 2 := by
      linarith [pow_le_pow_left₀ (kSq_nonneg (p 0)) (kSq_le_kSqN p 0) 2]
    gcongr
  have hDr : (D : ℝ) ≤ 3 := by exact_mod_cast hD
  obtain ⟨_, _, hb⟩ := rhoBil_bound (N := N) (D := D) (s := 2) (s₁ := 2) (s₂ := 2)
    (by norm_num) (by norm_num) (by push_cast; linarith)
  have h := ((hb a (lapOne a) hs hlap).1).sub (hb (lapOne a) a hlap hs).1
  exact h.congr fun m => by
    simp [divCurrent]

include he in
private theorem spectral_controls (hVee : VeeAssumption Vee) (L : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : (b.energyProjection E hf L).range,
      MemHsN 2 (rgMul (fun q => 1 + kSq q) x.val.val) ∧
      MemH12 x.val.val ∧ normH12Sq x.val.val ≤ C * ‖x‖ ^ 2 := by
  obtain ⟨A, hA, h⟩ := spectralCutoff_weighted_range b E hf he hVee L 2 (by norm_num)
  refine ⟨2 * A, by positivity, fun x => ?_⟩
  have hx := h x.val x.property
  norm_num at hx
  have h12 := spectral_weight_control hx.1
  have hb : normHsSqN 2 (rgMul (fun q => 1 + kSq q) x.val.val) ≤ A * ‖x‖ ^ 2 := hx.2
  exact ⟨hx.1, h12.1, h12.2.trans (by linarith)⟩

include he in
/-- The elliptic equation for the chosen potential of a projected state. -/
theorem DensityData.spectralPotential_spec (hD : D ≤ 3) (hVee : VeeAssumption Vee)
    (hdata : DensityData N fermionic Ψ₀ ρ ρ' ρ'' T c) (L : ℝ) :
    ∀ t ∈ Icc 0 T, ∀ x : (b.energyProjection E hf L).range,
      IsVPsi Vee ρ ρ'' t x.val.val (nxV Vee ρ ρ'' t x.val.val) := by
  obtain ⟨_, _, hctrl⟩ := spectral_controls b E hf he hVee L
  obtain ⟨_, _, hQ⟩ := nx_qPsi_bound (N := N) hD hVee
  obtain ⟨_, _, hV⟩ := hdata.nx_V_spec (Vee := Vee) hD
  intro t ht x
  have hx := (hctrl x).2.1
  exact (hV t ht _ hx (hQ _ hx).1 (paper_aux_isReal_qPsi hD hVee hx)).2.1

include he in
/-- The real potential is locally Lipschitz in the cutoff state and continuous in time.
The estimates use the squared coefficient norm in one-body L². -/
theorem DensityData.spectralPotential_props (hD : D ≤ 3) (hVee : VeeAssumption Vee)
    (hdata : DensityData N fermionic Ψ₀ ρ ρ' ρ'' T c) (L : ℝ) :
    let X := (b.energyProjection E hf L).range
    let W := fun t (x : X) => nxU Vee ρ ρ' ρ'' T t x.val.val
    (∀ t (x : X), MemHs 2 (W t x)) ∧ (∀ t (x : X), IsReal (W t x)) ∧
    (∀ R : ℝ, ∃ K ≥ 0, ∀ t (x y : X), ‖x‖ ≤ R → ‖y‖ ≤ R →
      normL2Sq (W t x - W t y) ≤ K * ‖x - y‖ ^ 2) ∧
    (∀ R : ℝ, ∃ M ≥ 0, ∀ t (x : X), ‖x‖ ≤ R → normL2Sq (W t x) ≤ M) ∧
    (∀ (x : X) t₀, Tendsto (fun t => normL2Sq (W t x - W t₀ x)) (𝓝 t₀) (𝓝 0)) := by
  let X := (b.energyProjection E hf L).range
  let W := fun t (x : X) => nxU Vee ρ ρ' ρ'' T t x.val.val
  have hcl := nx_clamp_mem hdata.T_pos.le
  have hclamp (t : ℝ) (x : X) : W (nxClamp T t) x = W t x := by
    simp only [W, nxU, nx_clamp_of_mem (hcl t)]
  obtain ⟨C, hC, hc⟩ := spectral_controls b E hf he hVee L
  obtain ⟨_, _, hQ⟩ := nx_qPsi_bound (N := N) hD hVee
  obtain ⟨_, _, hV⟩ := hdata.nx_V_spec (Vee := Vee) hD
  have hdataQ (x : X) := (hQ _ (hc x).2.1).1
  have hrQ (x : X) := paper_aux_isReal_qPsi hD hVee (hc x).2.1
  have hVx t (x : X) := hV (nxClamp T t) (hcl t) _ (hc x).2.1 (hdataQ x) (hrQ x)
  obtain ⟨_, _, hρ', _, _⟩ := hdata.mem_D
  have hm t (x : X) : MemHs 2 (W t x) :=
    ((hVx t x).2.1.1.sub (spectral_divCurrent hD (hc x).1)).sub (hρ'.1 _ (hcl t))
  have hr t (x : X) : IsReal (W t x) := ((hVx t x).1.sub (isReal_divCurrent _)).sub
    (InD.isReal_deriv hdata.T_pos hdata.mem_D hdata.real _ (hcl t)).1
  have h2 (x : X) : MemHsN 2 x.val.val := by
    obtain ⟨y, hy⟩ := x.property
    rw [← hy]
    exact (spectralCutoff_graph b E hf he hVee L).1 y
  obtain ⟨A, hA, hU⟩ := hdata.nx_U_lip hD hVee
  have hlip (R : ℝ) : ∃ K ≥ 0, ∀ t (x y : X), ‖x‖ ≤ R → ‖y‖ ≤ R →
      normL2Sq (W t x - W t y) ≤ K * ‖x - y‖ ^ 2 := by
    refine ⟨A * (2 * C) * (2 * C * R ^ 2), by positivity, fun t x y hx hy => ?_⟩
    have hu := hU _ (hcl t) _ _ (hc x).2.1 (hc y).2.1 (h2 x) (h2 y)
      (hdataQ x) (hdataQ y) (hrQ x) (hrQ y)
    change normL2Sq (W (nxClamp T t) x - W (nxClamp T t) y) ≤ _ at hu
    rw [hclamp, hclamp] at hu
    have hd : normH11Sq (x.val.val - y.val.val : Wf N D) ≤ 2 * C * ‖x - y‖ ^ 2 := by
      have h := nx_H11_le_H12 (hc (x - y)).2.1
      change normH11Sq ((x - y : X).val.val) ≤ _
      linarith [(hc (x - y)).2.2, h.2]
    have hb (z : X) (hz : ‖z‖ ≤ R) : normH12Sq z.val.val ≤ C * R ^ 2 :=
      (hc z).2.2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz 2) hC)
    have hsum : normH12Sq x.val.val + normH12Sq y.val.val ≤ 2 * C * R ^ 2 := by
      linarith [hb x hx, hb y hy]
    apply hu.trans
    calc
      _ ≤ A * (2 * C * ‖x - y‖ ^ 2) * (2 * C * R ^ 2) := by
        have := add_nonneg (du_normH12Sq_nonneg x.val.val) (du_normH12Sq_nonneg y.val.val)
        have := normH11Sq_nonneg' (x.val.val - y.val.val : Wf N D)
        gcongr
      _ = _ := by ring
  have htime (x : X) t₀ : Tendsto (fun t => normL2Sq (W t x - W t₀ x)) (𝓝 t₀) (𝓝 0) := by
    have hlim := hdata.nx_U_time hD (hc x).2.1 (hdataQ x) (hrQ x) (hcl t₀)
    have hct : Tendsto (nxClamp T) (𝓝 t₀) (𝓝[Icc 0 T] (nxClamp T t₀)) :=
      tendsto_nhdsWithin_iff.2 ⟨(nx_continuous_clamp T).tendsto t₀, Eventually.of_forall hcl⟩
    have ht := hlim.comp hct
    change Tendsto (fun t => normL2Sq (W (nxClamp T t) x - W (nxClamp T t₀) x)) _ _ at ht
    simpa only [hclamp] using ht
  refine ⟨hm, hr, hlip, ?_, htime⟩
  intro R
  obtain ⟨B, hB⟩ := bdd_of_tendsto_weighted (ι := Mom D) (w := fun _ => 1)
    (f := fun t => W t 0) (T := T) (fun _ => zero_le_one)
    (fun t _ => by simpa only [one_mul, MemL2] using (hm t 0).memL2)
    (fun t _ => by simpa only [one_mul, normL2Sq] using (htime 0 t).mono_left nhdsWithin_le_nhds)
  obtain ⟨K, hK, hLip⟩ := hlip R
  refine ⟨2 * K * R ^ 2 + 2 * max B 0, by positivity, fun t x hx => ?_⟩
  have h0 : normL2Sq (W t 0) ≤ max B 0 := by
    rw [← hclamp t 0]
    simpa only [one_mul, normL2Sq] using (hB _ (hcl t)).trans (le_max_left B 0)
  have hRx : 0 ≤ R := (norm_nonneg x).trans hx
  have hdiff := hLip t x 0 hx (by simpa)
  rw [sub_zero] at hdiff
  have hdiff' := hdiff.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx 2) hK)
  have htri := nx_normL2Sq_sub_le (a := W t x) (b := W t 0) (c := 0)
    ((hm t x).sub (hm t 0)).memL2 (by simpa only [sub_zero] using (hm t 0).memL2)
  simp only [sub_zero] at htri
  linarith

end DFT.Continuum.Torus.TimeDependent.Density
