/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis, Codex
-/
import DFT.Continuum.Torus.TDDFT.SpectralWeakDuhamel
import DFT.Continuum.Torus.TDDFT.SpectralWeakPassage
import DFT.Continuum.Torus.TDDFT.SpectralStrongLimit

/-!
# Weak and strong limits with a prescribed spectral feedback

The feedback enters only through its finite equations and spatial/time convergence.
Testing the finite Schrödinger equations precedes the Duhamel and strong conclusions.
-/

namespace DFT.Continuum.Torus.TDDFT

open Complex Set Filter MeasureTheory Topology
open scoped lp

variable {N D : ℕ} [NeZero N] {fermionic : Bool} {Vee : Fn D}
variable {ι : Type} {b : HilbertBasis ι ℂ (exchangeSector N D fermionic)} {E : ι → ℝ}
variable {hf : ∀ L : ℝ, {i | E i ≤ L}.Finite}
local notation3 "S" => ↥(exchangeSector N D fermionic)

/-- Compactness and projected dynamics for separately specified multipliers at each cutoff. -/
structure SpectralIndexedFlowLimitData (b : HilbertBasis ι ℂ S) (E : ι → ℝ)
    (hf : ∀ L : ℝ, {i | E i ≤ L}.Finite) (Vee : Fn D) (G : ℕ → ℝ → Fn D) (T τ B : ℝ) (x₀ : S)
    (L : ℕ → ℝ) (ψ : (n : ℕ) → ℝ → (b.energyProjection E hf (L n)).range) (x : ℝ → S) :
    Prop where
  cofinal : Tendsto L atTop atTop
  unit : ∀ n, ∀ t ∈ Icc 0 T, ‖ψ n t‖ = 1
  ode : ∀ n, ∀ t ∈ Icc 0 T, HasDerivWithinAt (ψ n)
    (spectralLin b E hf (L n) Vee (G n t) (ψ n t)) (Icc 0 T) t
  rhs_continuous : ∀ n, ContinuousOn
    (fun t => spectralLin b E hf (L n) Vee (G n t) (ψ n t)) (Icc 0 T)
  initial_limit : x 0 = x₀
  strong : ∀ t ∈ Icc 0 τ, Tendsto (fun n => (ψ n t).val) atTop (𝓝 (x t))
  uniform_h11 : ∀ ε > 0, ∀ᶠ n in atTop, ∀ t ∈ Icc 0 τ,
    normH11Sq ((ψ n t).val.val - (x t).val) < ε
  continuous_h11 : ∀ t ∈ Icc 0 τ,
    Tendsto (fun s => normH11Sq ((x s).val - (x t).val)) (𝓝[Icc 0 τ] t) (𝓝 0)
  approx_h2 : ∀ n, ∀ t ∈ Icc 0 τ, MemHsN 2 (ψ n t).val.val ∧ normHsSqN 2 (ψ n t).val.val ≤ B
  approx_h12 : ∀ n, ∀ t ∈ Icc 0 τ, MemH12 (ψ n t).val.val ∧ normH12Sq (ψ n t).val.val ≤ B
  limit_h2 : ∀ t ∈ Icc 0 τ, MemHsN 2 (x t).val ∧ normHsSqN 2 (x t).val ≤ B
  limit_h12 : ∀ t ∈ Icc 0 τ, MemH12 (x t).val ∧ normH12Sq (x t).val ≤ B


omit [NeZero N] in
/-- A common wavefunction feedback is a particular family of cutoff-dependent potentials. -/
theorem SpectralFlowLimitData.toIndexed {T τ B : ℝ} {x₀ : S} {G : ℝ → Wf N D → Fn D}
    {L : ℕ → ℝ} {ψ : (n : ℕ) → ℝ → (b.energyProjection E hf (L n)).range} {x : ℝ → S}
    (d : SpectralFlowLimitData b E hf Vee G T τ B x₀ L ψ x) :
    SpectralIndexedFlowLimitData b E hf Vee (fun n t => G t (ψ n t).val.val) T τ B x₀ L ψ x :=
  ⟨d.cofinal, d.unit, d.ode, d.rhs_continuous, d.initial_limit, d.strong,
    d.uniform_h11, d.continuous_h11, d.approx_h2, d.approx_h12, d.limit_h2, d.limit_h12⟩

omit [NeZero N] in
private theorem sector_pair (z w : S) : inner ℂ z w = innerN z.val w.val := by
  change inner ℂ z.val w.val = _
  simp only [lp.inner_eq_tsum, RCLike.inner_apply', innerN]

private theorem flow_projected (hD : D ≤ 3) {τ T B : ℝ} {x₀ : S}
    {G : ℕ → ℝ → Fn D}
    {L : ℕ → ℝ} {ψ : (n : ℕ) → ℝ → (b.energyProjection E hf (L n)).range} {x : ℝ → S}
    (d : SpectralIndexedFlowLimitData b E hf Vee G T τ B x₀ L ψ x) (W : ℝ → Fn D)
    (hm : ∀ n, ∀ t ∈ Icc 0 τ, MemL2 (G n t))
    (hb : ∃ M ≥ 0, ∀ n, ∀ t ∈ Icc 0 τ, normL2Sq (G n t) ≤ M)
    (hW : ∀ t ∈ Icc 0 τ, MemL2 (W t))
    (hl : ∀ t ∈ Icc 0 τ, Tendsto (fun n => normL2Sq (G n t - W t)) atTop (𝓝 0)) :
    let F := fun t => sectorPotentialAction (W t) (x t)
    let Z := fun n t => sectorPotentialAction (G n t) (ψ n t).val
    let P := fun n => b.energyProjection E hf (L n)
    ∃ M, (∀ n, ∀ t ∈ Icc 0 τ, ‖P n (Z n t)‖ ≤ M) ∧
      ∀ t ∈ Icc 0 τ, Tendsto (fun n => P n (Z n t)) atTop (𝓝 (F t)) := by
  let F := fun t => sectorPotentialAction (W t) (x t)
  let A (n : ℕ) (t : ℝ) := G n t
  let Z (n : ℕ) (t : ℝ) := sectorPotentialAction (A n t) (ψ n t).val
  let P (n : ℕ) := b.energyProjection E hf (L n)
  obtain ⟨M, hM, hMb⟩ := hb
  obtain ⟨C, hC, hb⟩ := nx_potAct_L2 (N := N) hD
  have hnorm (n : ℕ) (v : S) : ‖P n v‖ ≤ ‖v‖ := by
    let := b.finiteDimensional_energySubspace E (L n) (hf _)
    exact (b.energySubspace E (L n)).norm_starProjection_apply_le v
  have hconv (s : ℝ) (hs : s ∈ Icc 0 τ) : Tendsto (fun n => Z n s) atTop (𝓝 (F s)) := by
    apply spectral_potAct_tendsto (B := B) hD (fun n => A n s) (fun n => (ψ n s).val)
      (W s) (x s) (hW s hs) (d.limit_h2 s hs).1
      (nx_H11_le_H12 (d.limit_h12 s hs).1).1
    · exact Eventually.of_forall fun n => ⟨hm n s hs, (d.approx_h2 n s hs).1,
        (nx_H11_le_H12 (d.approx_h12 n s hs).1).1, (d.approx_h2 n s hs).2⟩
    · exact hl s hs
    · rw [tendsto_order]
      exact ⟨fun _ ha => Eventually.of_forall fun _ => ha.trans_le (normH11Sq_nonneg' _),
        fun ε hε => (d.uniform_h11 ε hε).mono fun k hk => hk s hs⟩
  have hproj (s : ℝ) (hs : s ∈ Icc 0 τ) : Tendsto (fun n => P n (Z n s)) atTop (𝓝 (F s)) := by
    have hp0 := ((spectralCutoff_projection b E hf).2 (F s)).comp d.cofinal
    have hd : Tendsto (fun n => P n (Z n s - F s)) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.2
      exact squeeze_zero (fun n => norm_nonneg _) (fun n => hnorm n _)
        (tendsto_iff_norm_sub_tendsto_zero.1 (hconv s hs))
    simpa only [map_sub, sub_add_cancel, zero_add, Function.comp_apply, P] using hd.add hp0
  have hbound (n : ℕ) (s : ℝ) (hs : s ∈ Icc 0 τ) : ‖P n (Z n s)‖ ≤ √(C*M*B) := by
    apply (hnorm n _).trans
    have hn : ‖Z n s‖ ^ 2 = normL2SqN (Z n s).val := by
      simpa [normL2SqN] using lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (Z n s).val
    have heq := sectorPotentialAction_apply hD (A n s) (ψ n s).val (hm n s hs) (d.approx_h2 n s hs).1
    change ‖Z n s‖ ^ 2 = normL2SqN (sectorPotentialAction (A n s) (ψ n s).val).val at hn
    rw [heq] at hn
    have h := (hb (A n s) _ (hm n s hs) (d.approx_h2 n s hs).1).2
    have h' : ‖Z n s‖ ^ 2 ≤ C*M*B := by
      rw [hn]
      exact h.trans (mul_le_mul (mul_le_mul_of_nonneg_left (hMb n s hs) hC)
        (d.approx_h2 n s hs).2 (ne_normHsSqN_nonneg ..) (mul_nonneg hC hM))
    simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt h'
  exact ⟨_, hbound, hproj⟩

omit [NeZero N] in
private theorem approximate_project (b : HilbertBasis ι ℂ S) (E : ι → ℝ)
    (hf : ∀ L : ℝ, {i | E i ≤ L}.Finite) (L : ℝ) (y : S) :
    (spectralProject b E hf L y.val).val = b.energyProjection E hf L y := by
  have hm : Memℓp (⇑y.val) 2 := y.val.property
  simp only [spectralProject, dite_eq_left hm]
  exact congrArg (b.energyProjection E hf L)
    ((exchangeSector N D fermionic).toSubmodule.orthogonalProjectionOnto_mem_subspace_eq_self y)

private theorem approximate_fixed (b : HilbertBasis ι ℂ S) (E : ι → ℝ)
    (hf : ∀ L : ℝ, {i | E i ≤ L}.Finite) (L : ℝ) (y : (b.energyProjection E hf L).range) :
    b.energyProjection E hf L y.val = y.val := by
  obtain ⟨v, hv⟩ := y.prop
  rw [← hv]
  exact LinearMap.congr_fun ((spectralCutoff_projection b E hf).1 L).1.isIdempotentElem v

set_option maxHeartbeats 1200000 in -- The projected ODE is tested with a dependent spectral-subspace coercion.
private theorem flow_approx
    (he : ∀ i, MemHsN 2 (b i).val ∧ hamAct Vee 0 (b i).val = (E i : ℂ) • (b i).val)
    (hD : D ≤ 3) (hv : VeeAssumption Vee) {τ T B : ℝ} (hτ : τ ∈ Ioc 0 T) {x₀ : S}
    {G : ℕ → ℝ → Fn D}
    {L : ℕ → ℝ} {ψ : (n : ℕ) → ℝ → (b.energyProjection E hf (L n)).range} {x : ℝ → S}
    (d : SpectralIndexedFlowLimitData b E hf Vee G T τ B x₀ L ψ x)
    (hm : ∀ n, ∀ t ∈ Icc 0 τ, MemL2 (G n t)) (n : ℕ) :
    let F := fun t => sectorPotentialAction
      (G n t) (ψ n t).val
    let P := b.energyProjection E hf (L n)
    let H := fun t => (spectralGraphOperator b E hf (L n) he hv 0 (ψ n t)).val
    ContinuousOn (fun t => P (F t)) (Icc 0 τ) ∧ ContinuousOn H (Icc 0 τ) ∧
      (∀ t, hamAct Vee 0 (ψ n t).val.val = ⇑(H t).val) ∧
      ∀ t ∈ Icc 0 τ, HasDerivWithinAt (fun s => (ψ n s).val)
        (-I • (H t + P (F t))) (Icc 0 τ) t := by
  classical
  let P := b.energyProjection E hf (L n)
  let W (t : ℝ) := G n t
  let F (t : ℝ) := sectorPotentialAction (W t) (ψ n t).val
  let A := spectralGraphOperator b E hf (L n) he hv 0
  let H (t : ℝ) := (A (ψ n t)).val
  have hsub : Icc 0 τ ⊆ Icc 0 T := Icc_subset_Icc le_rfl hτ.2
  have hc : ContinuousOn (ψ n) (Icc 0 τ) := fun t ht =>
    ((d.ode n t (hsub ht)).mono hsub).continuousWithinAt
  have hH (t : ℝ) : ⇑(H t).val = hamAct Vee 0 (ψ n t).val.val := by
    simpa [H, A, hamK] using spectralGraphOperator_apply b E hf (L n) he hv 0 (ψ n t)
  have hcH : ContinuousOn H (Icc 0 τ) :=
    (P.range.subtypeL.continuous.comp A.continuous).comp_continuousOn hc
  let f (t : ℝ) : S := (spectralLin b E hf (L n) Vee (W t) (ψ n t)).val
  have hf' : ContinuousOn f (Icc 0 τ) :=
    P.range.subtypeL.continuous.comp_continuousOn ((d.rhs_continuous n).mono hsub)
  have hfield (t : ℝ) (ht : t ∈ Icc 0 τ) : f t = -I • (H t + P (F t)) := by
    have hsum : hamAct Vee (W t) (ψ n t).val.val = ((H t + F t).val : Wf N D) := by
      rw [rg_hamAct_eq _ _ 0]
      change hamK Vee 0 _ - _ + _ = ⇑(H t).val + ⇑(F t).val
      rw [hH t, show ⇑(F t).val = potAct (W t) (ψ n t).val.val from
        sectorPotentialAction_apply hD _ _ (hm n t ht) (d.approx_h2 n t ht).1]
      simp [hamK]
    change -I • (spectralProject b E hf (L n) _).val = _
    rw [hsum, approximate_project b E hf, map_add, approximate_fixed b E hf (L n) (A (ψ n t))]
  have hp : ContinuousOn (fun t => P (F t)) (Icc 0 τ) := by
    apply ((hf'.const_smul I).sub hcH).congr
    intro t ht
    change P (F t) = I • f t - H t
    rw [hfield t ht, smul_smul, mul_neg, I_mul_I, neg_neg, one_smul]
    abel
  refine ⟨hp, hcH, fun t => (hH t).symm, fun t ht => ?_⟩
  rw [← hfield t ht]
  exact ((P.range.subtypeL.restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt t
    ((d.ode n t (hsub ht)).mono hsub))

set_option maxHeartbeats 850000 in -- The weak limit combines several Bochner integral and projection identities.
/-- Cutoff-dependent scalar potentials pass to the weak many-body equation. -/
theorem spectral_indexed_weak_equation
    (he : ∀ i, MemHsN 2 (b i).val ∧ hamAct Vee 0 (b i).val = (E i : ℂ) • (b i).val)
    (hD : D ≤ 3) (hv : VeeAssumption Vee) {τ T B : ℝ} (hτ : τ ∈ Ioc 0 T) {x₀ : S}
    {G : ℕ → ℝ → Fn D}
    {L : ℕ → ℝ} {ψ : (n : ℕ) → ℝ → (b.energyProjection E hf (L n)).range} {x : ℝ → S}
    (d : SpectralIndexedFlowLimitData b E hf Vee G T τ B x₀ L ψ x) (W : ℝ → Fn D)
    (hm : ∀ n, ∀ t ∈ Icc 0 τ, MemL2 (G n t))
    (hb : ∃ M ≥ 0, ∀ n, ∀ t ∈ Icc 0 τ, normL2Sq (G n t) ≤ M)
    (hW : ∀ t ∈ Icc 0 τ, MemL2 (W t))
    (hl : ∀ t ∈ Icc 0 τ, Tendsto (fun n => normL2Sq (G n t - W t)) atTop (𝓝 0)) :
    SpectralWeakEquation Vee τ x₀ x (fun t => sectorPotentialAction (W t) (x t)) := by
  let F (s : ℝ) := sectorPotentialAction (W s) (x s)
  let z (n : ℕ) (s : ℝ) : S := (ψ n s).val
  let p (n : ℕ) (s : ℝ) : S := b.energyProjection E hf (L n) (sectorPotentialAction
    (G n s) (z n s))
  let H (n : ℕ) (s : ℝ) := (spectralGraphOperator b E hf (L n) he hv 0 (ψ n s)).val
  obtain ⟨M, hpbound, hpconv⟩ := flow_projected hD d W hm hb hW hl
  have hode := flow_approx he hD hv hτ d hm
  change SpectralWeakEquation Vee τ x₀ x F
  intro t ht y v A test
  have hsub : Icc 0 t ⊆ Icc 0 τ := Icc_subset_Icc le_rfl ht.2
  have hs (s : ℝ) (h : s ∈ Ioc 0 t) : s ∈ Icc 0 τ := hsub ⟨h.1.le, h.2⟩
  let P (n : ℕ) := b.energyProjection E hf (L n)
  have pn (n : ℕ) (z : S) : ‖P n z‖ ≤ ‖z‖ := by
    let := b.finiteDimensional_energySubspace E (L n) (hf _)
    exact (b.energySubspace E (L n)).norm_starProjection_apply_le z
  let G (s : ℝ) (a f w : S) := inner ℂ (v s) a - I * (inner ℂ (A s) a + inner ℂ w f)
  have hfin n : inner ℂ (y t) (z n t) - inner ℂ (y 0) (z n 0) =
      ∫ s in (0 : ℝ)..t, G s (z n s) (p n s) (P n (y s)) := by
    obtain ⟨hp, hH, hid, hd⟩ := hode n
    let g (s : ℝ) := -I • (H n s + p n s)
    have hc : ContinuousOn g (Icc 0 t) := ((hH.add hp).const_smul (-I)).mono hsub
    have hh := ForMathlib.intervalIntegral_inner_primitive_parts ht.1 y v (z n) g
      test.velocity_integrable test.primitive hc
      (fun r hr => (hd r (hsub hr)).mono hsub)
    rw [hh, intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
    apply integral_congr_ae
    filter_upwards [test.graph, ae_restrict_mem measurableSet_Ioc] with s hys hst
    have hsym : inner ℂ (y s) (H n s) = inner ℂ (A s) (z n s) := by
      rw [sector_pair, sector_pair, ← hid s, ← hys.2]
      exact ne_ham0_sym hv hys.1 (d.approx_h2 n s (hs s hst)).1
    have hproj := ((spectralCutoff_projection b E hf).1 (L n)).1
    have hfix : P n (p n s) = p n s := LinearMap.congr_fun hproj.isIdempotentElem _
    have heq : inner ℂ (P n (y s)) (p n s) = inner ℂ (y s) (p n s) := by
      exact (hproj.isSymmetric (y s) (p n s)).trans (congrArg (inner ℂ (y s)) hfix)
    simp only [g, G, inner_smul_right, inner_add_right, hsym, heq]
    ring
  have hcZ n : ContinuousOn (z n) (Icc 0 τ) :=
    fun s h => ((hode n).2.2.2 s h).continuousWithinAt
  have hcP n : ContinuousOn (p n) (Icc 0 τ) := (hode n).1
  let μ := volume.restrict (Ioc 0 t)
  have hvI : Integrable v μ := test.velocity_integrable.1
  have haI : Integrable A μ := test.image_integrable.1
  have hyI : Integrable y μ := test.value_integrable.1
  have hlim : Tendsto (fun n => ∫ s in (0 : ℝ)..t, G s (z n s) (p n s) (P n (y s))) atTop
      (𝓝 (∫ s in (0 : ℝ)..t, G s (x s) (F s) (y s))) := by
    simp only [intervalIntegral.integral_of_le ht.1]
    apply tendsto_integral_of_dominated_convergence (fun s => ‖v s‖ + (‖A s‖ + ‖y s‖ * M))
    · intro n
      have hI : Ioc 0 t ⊆ Icc 0 τ := fun _ h => hs _ h
      have hz := ((hcZ n).mono hI).aestronglyMeasurable (μ := volume) measurableSet_Ioc
      have hpf := ((hcP n).mono hI).aestronglyMeasurable (μ := volume) measurableSet_Ioc
      have hpY := (P n).continuous.comp_aestronglyMeasurable hyI.aestronglyMeasurable
      exact (hvI.aestronglyMeasurable.inner hz).sub (aestronglyMeasurable_const.mul
        ((haI.aestronglyMeasurable.inner hz).add (hpY.inner hpf)))
    · exact hvI.norm.add (haI.norm.add (hyI.norm.mul_const M))
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hst
      have hu : ‖z n s‖ = 1 := d.unit n s ⟨(hs s hst).1, (hs s hst).2.trans hτ.2⟩
      have h₁ (w : S) : ‖inner ℂ w (z n s)‖ ≤ ‖w‖ := by
        simpa only [hu, mul_one] using norm_inner_le_norm w (z n s) (𝕜 := ℂ)
      have h₂ := (norm_inner_le_norm (𝕜 := ℂ) (P n (y s)) (p n s)).trans
        (mul_le_mul (pn n _) (hpbound n s (hs s hst)) (norm_nonneg _) (norm_nonneg _))
      apply (norm_sub_le ..).trans
      rw [norm_mul, Complex.norm_I, one_mul]
      exact add_le_add (h₁ _) ((norm_add_le ..).trans (add_le_add (h₁ _) h₂))
    · filter_upwards [ae_restrict_mem measurableSet_Ioc,
        test.cutoff_converges b E hf he hv d.cofinal] with s hst hproj
      have hz : Tendsto (fun n => z n s) atTop (𝓝 (x s)) := d.strong s (hs s hst)
      exact (tendsto_const_nhds.inner hz).sub (tendsto_const_nhds.mul
        ((tendsto_const_nhds.inner hz).add (hproj.2.inner (hpconv s (hs s hst)))))
  have h0 := d.strong 0 ⟨le_rfl, hτ.1.le⟩
  rw [d.initial_limit] at h0
  have hleft := (tendsto_const_nhds (x := y t) |>.inner (d.strong t ht) (𝕜 := ℂ)).sub
    (tendsto_const_nhds (x := y 0) |>.inner h0 (𝕜 := ℂ))
  exact tendsto_nhds_unique hleft (hlim.congr fun n => (hfin n).symm)

private theorem flow_forcing
    (he : ∀ i, MemHsN 2 (b i).val ∧ hamAct Vee 0 (b i).val = (E i : ℂ) • (b i).val)
    (hD : D ≤ 3) (hv : VeeAssumption Vee) {τ T B : ℝ} (hτ : τ ∈ Ioc 0 T) {x₀ : S}
    {G : ℕ → ℝ → Fn D}
    {L : ℕ → ℝ} {ψ : (n : ℕ) → ℝ → (b.energyProjection E hf (L n)).range} {x : ℝ → S}
    (d : SpectralIndexedFlowLimitData b E hf Vee G T τ B x₀ L ψ x) (W : ℝ → Fn D)
    (hW : ∀ t ∈ Icc 0 τ, MemL2 (W t))
    (hcW : ∀ t ∈ Icc 0 τ, Tendsto (fun s => normL2Sq (W s - W t)) (𝓝[Icc 0 τ] t) (𝓝 0))
    (hae : ∀ᵐ t ∂volume.restrict (Icc 0 τ), MemHs 2 (W t))
    (hI : IntervalIntegrable (fun t => normHsSq 2 (W t)) volume 0 τ) :
    let F := fun t => sectorPotentialAction (W t) (x t)
    ContinuousOn F (Icc 0 τ) ∧ ∃ H : ℝ → S, IntervalIntegrable H volume 0 τ ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 τ), MemHsN 2 (F t).val ∧
        hamAct Vee 0 (F t).val = (H t).val := by
  let Φ := fun t => ((x t).val : Wf N D)
  let F := fun t => sectorPotentialAction (W t) (x t)
  have hc : ContinuousOn F (Icc 0 τ) := by
    intro t ht
    apply spectral_potAct_tendsto (B := B) hD W x (W t) (x t) (hW t ht)
      (d.limit_h2 t ht).1 (nx_H11_le_H12 (d.limit_h12 t ht).1).1
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact ⟨hW s hs, (d.limit_h2 s hs).1, (nx_H11_le_H12 (d.limit_h12 s hs).1).1,
        (d.limit_h2 s hs).2⟩
    · exact hcW t ht
    · exact d.continuous_h11 t ht
  obtain ⟨C, hC, hb⟩ := spectral_potAct_h2 (N := N) hD
  let M (t : ℝ) := 1 + (C * B) * normHsSq 2 (W t)
  have hm : IntervalIntegrable M volume 0 τ := intervalIntegrable_const.add
    (hI.const_mul (C * B))
  refine ⟨hc, spectral_forcing_graph_integrable b E he hv hτ.1.le F hc M hm ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc, hae] with t ht htW
  have heq : ⇑(F t).val = potAct (W t) (Φ t) :=
    sectorPotentialAction_apply hD _ _ (hW t ht) (d.limit_h2 t ht).1
  rw [heq]
  obtain ⟨hm', hh⟩ := hb _ _ htW (d.limit_h2 t ht).1
  refine ⟨hm', ?_⟩
  have hbd := hh.trans (mul_le_mul_of_nonneg_left (d.limit_h2 t ht).2
    (mul_nonneg hC (nx_normHsSq_nonneg 2 _)))
  have hu := Real.sq_sqrt (ne_normHsSqN_nonneg 2 (potAct (W t) (Φ t)))
  dsimp only [M]
  nlinarith [sq_nonneg (√(normHsSqN 2 (potAct (W t) (Φ t))) - 1)]

omit [NeZero N] in
private theorem strong_continuity {τ : ℝ} (x a z : ℝ → S)
    (ha : ContHsN 2 (fun t => (a t).val) τ) (hz : ContHsN 2 (fun t => (z t).val) τ)
    (hx : ∀ t ∈ Icc 0 τ, MemHsN 2 (x t).val)
    (heq : ∀ t ∈ Icc 0 τ, x t = a t - I • z t) :
    ContHsN 2 (fun t => (x t).val) τ := by
  refine ⟨hx, fun t ht => ?_⟩
  have hlim := ((ha.2 t ht).const_mul 2).add ((hz.2 t ht).const_mul 2)
  simp only [mul_zero, add_zero] at hlim
  refine squeeze_zero' (Eventually.of_forall fun _ => ne_normHsSqN_nonneg _ _) ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with r hr
  let p : Wf N D := (a r).val - (a t).val
  let q : Wf N D := (z r).val - (z t).val
  have hp : MemHsN 2 p := ne_memHsN_sub (ha.1 r hr) (ha.1 t ht)
  have hq : MemHsN 2 q := ne_memHsN_sub (hz.1 r hr) (hz.1 t ht)
  have hI : MemHsN 2 (I • q) := by simpa [MemHsN, norm_smul] using hq
  have hnorm : normHsSqN 2 (I • q) = normHsSqN 2 q := by simp [normHsSqN]
  have hdiff : (x r).val - (x t).val = (a r - a t - I • (z r - z t)).val := by
    rw [heq r hr, heq t ht, smul_sub]
    change (a r - I • z r - (a t - I • z t)).val = _
    congr 1
    abel
  change normHsSqN 2 ((x r).val - (x t).val) ≤ _
  rw [hdiff]
  change normHsSqN 2 (p - I • q) ≤ 2 * normHsSqN 2 p + 2 * normHsSqN 2 q
  simpa only [hnorm] using ne_normHsSqN_sub_le hp hI

omit [NeZero N] in
private theorem strong_derivative {τ : ℝ} (x g : ℝ → S)
    (hd : ∀ t ∈ Icc 0 τ, HasDerivWithinAt x (g t) (Icc 0 τ) t)
    (hc : ContinuousOn g (Icc 0 τ)) :
    HasDerivL2N (fun t => (x t).val) (fun t => (g t).val) τ ∧
      ContL2N (fun t => (g t).val) τ := by
  have hm (z : S) : MemL2N z.val := by
    simpa [MemL2N] using (memℓp_gen_iff (by norm_num) |>.mp z.val.prop)
  have hn (z : S) : normL2SqN z.val = ‖z‖ ^ 2 := by
    simpa [normL2SqN] using (lp.norm_rpow_eq_tsum (p := 2) (by norm_num) z.val).symm
  refine ⟨⟨fun t _ => hm (g t), fun t ht => ?_⟩, ⟨fun t _ => hm (g t), fun t ht => ?_⟩⟩
  · have h := (tendsto_iff_norm_sub_tendsto_zero.mp
      (hasDerivWithinAt_iff_tendsto_slope.mp (hd t ht))).pow 2
    simp only [zero_pow (by decide : 2 ≠ 0)] at h
    exact h.congr fun r => (hn (slope x t r - g t)).symm
  · have h := (tendsto_iff_norm_sub_tendsto_zero.mp (hc t ht)).pow 2
    simp only [zero_pow (by decide : 2 ≠ 0)] at h
    exact h.congr fun r => (hn (g r - g t)).symm

set_option maxHeartbeats 1000000 in -- Projection, graph-domain and generator identities elaborate on nested subspaces.
/-- The projected equation yields a weak solution, its Duhamel formula, and full strong regularity. -/
theorem spectral_indexed_flow_weak_solution
    (he : ∀ i, MemHsN 2 (b i).val ∧ hamAct Vee 0 (b i).val = (E i : ℂ) • (b i).val)
    (hD : D ≤ 3) (hv : VeeAssumption Vee) {τ T B : ℝ} (hτ : τ ∈ Ioc 0 T) {x₀ : S}
    (h₀ : MemHsN 2 x₀.val) {G : ℕ → ℝ → Fn D}
    {L : ℕ → ℝ} {ψ : (n : ℕ) → ℝ → (b.energyProjection E hf (L n)).range} {x : ℝ → S}
    (d : SpectralIndexedFlowLimitData b E hf Vee G T τ B x₀ L ψ x) (W : ℝ → Fn D)
    (hm : ∀ n, ∀ t ∈ Icc 0 τ, MemL2 (G n t))
    (hb : ∃ M ≥ 0, ∀ n, ∀ t ∈ Icc 0 τ, normL2Sq (G n t) ≤ M)
    (hW : ∀ t ∈ Icc 0 τ, MemL2 (W t))
    (hc : ∀ t ∈ Icc 0 τ, Tendsto (fun s => normL2Sq (W s - W t)) (𝓝[Icc 0 τ] t) (𝓝 0))
    (hl : ∀ t ∈ Icc 0 τ, Tendsto (fun n => normL2Sq (G n t - W t)) atTop (𝓝 0))
    (hae : ∀ᵐ t ∂volume.restrict (Icc 0 τ), MemHs 2 (W t))
    (hI : IntervalIntegrable (fun t => normHsSq 2 (W t)) volume 0 τ) :
    let Φ := fun t => ((x t).val : Wf N D)
    let F := fun t => sectorPotentialAction (W t) (x t)
    SpectralWeakEquation Vee τ x₀ x F ∧
      (∀ t ∈ Icc 0 τ, x t = b.spectralEvolution E t x₀ -
        I • ∫ s in (0 : ℝ)..t, b.spectralEvolution E (t - s) (F s)) ∧
      InClass Φ τ ∧ IsSolution Vee W x₀.val τ Φ := by
  classical
  let F (t : ℝ) := sectorPotentialAction (W t) (x t)
  have heq := spectral_indexed_weak_equation he hD hv hτ d W hm hb hW hl
  obtain ⟨hcF, H, hiH, hgraph⟩ := flow_forcing he hD hv hτ d W hW hc hae hI
  have hmild := spectral_mild_of_weak_equation b E he hv x₀ x F hcF heq
  let z (t : ℝ) := ∫ s in (0 : ℝ)..t, b.spectralEvolution E (t - s) (F s)
  have hc : ContinuousOn F (Icc 0 τ) := hcF
  have hiF : IntervalIntegrable F volume 0 τ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hτ.1.le).2
      (hc.integrableOn_compact isCompact_Icc)
  have hz := (spectral_duhamel_contHs b E he hv hτ.1.le F H hiF hiH hgraph).1
  have ha := spectralEvolution_contHs b E he hv x₀ h₀ τ
  have hΨ := strong_continuity x (fun t => b.spectralEvolution E t x₀) z ha hz
    (fun t ht => (d.limit_h2 t ht).1) hmild
  let A (t : ℝ) : S := if h : MemHsN 2 (x t).val then
    (spectral_hamiltonian_image hv (x t) h).choose else 0
  have hA t (ht : t ∈ Icc 0 τ) : hamAct Vee 0 (x t).val = (A t).val := by
    simpa only [A, dite_eq_left (hΨ.1 t ht)] using
      (spectral_hamiltonian_image hv (x t) (hΨ.1 t ht)).choose_spec
  let g (t : ℝ) := -I • (A t + F t)
  obtain ⟨h0, hd, hgc⟩ := (spectral_strong_duhamel_iff b E he hv hτ.1.le x₀ x A F hc hΨ hA).2
    hmild
  obtain ⟨hder, hcont⟩ := strong_derivative x g hd hgc
  refine ⟨heq, hmild, ⟨hΨ, ⟨B, d.limit_h12⟩, (fun t => (g t).val), hder, hcont⟩,
    hΨ, congrArg (fun z : S => (z.val : Wf N D)) h0, (fun t => (g t).val), hder, hcont, ?_⟩
  intro t ht
  have hF := sectorPotentialAction_apply hD (W t) (x t) (hW t ht) (hΨ.1 t ht)
  change I • (-I • (((A t).val : Wf N D) + ((F t).val : Wf N D))) = hamAct Vee (W t) (x t).val
  rw [smul_smul, mul_neg, I_mul_I, neg_neg, one_smul, ← hA t ht, show ⇑(F t).val = _ from hF]
  simp only [rg_hamAct_eq Vee (W t) 0, hamK, ofReal_zero, zero_smul, add_zero, sub_zero]


set_option maxHeartbeats 1000000 in -- Projection, graph-domain and generator identities elaborate on nested subspaces.
/-- The projected equation yields a weak solution, its Duhamel formula, and full strong regularity. -/
theorem spectral_flow_weak_solution
    (he : ∀ i, MemHsN 2 (b i).val ∧ hamAct Vee 0 (b i).val = (E i : ℂ) • (b i).val)
    (hD : D ≤ 3) (hv : VeeAssumption Vee) {τ T B : ℝ} (hτ : τ ∈ Ioc 0 T) {x₀ : S}
    (h₀ : MemHsN 2 x₀.val) {G : ℝ → Wf N D → Fn D}
    {L : ℕ → ℝ} {ψ : (n : ℕ) → ℝ → (b.energyProjection E hf (L n)).range} {x : ℝ → S}
    (d : SpectralFlowLimitData b E hf Vee G T τ B x₀ L ψ x) (W : ℝ → Fn D)
    (hm : ∀ n, ∀ t ∈ Icc 0 τ, MemL2 (G t (ψ n t).val.val))
    (hb : ∃ M ≥ 0, ∀ n, ∀ t ∈ Icc 0 τ, normL2Sq (G t (ψ n t).val.val) ≤ M)
    (hW : ∀ t ∈ Icc 0 τ, MemL2 (W t))
    (hc : ∀ t ∈ Icc 0 τ, Tendsto (fun s => normL2Sq (W s - W t)) (𝓝[Icc 0 τ] t) (𝓝 0))
    (hl : ∀ t ∈ Icc 0 τ, Tendsto (fun n => normL2Sq (G t (ψ n t).val.val - W t)) atTop (𝓝 0))
    (hae : ∀ᵐ t ∂volume.restrict (Icc 0 τ), MemHs 2 (W t))
    (hI : IntervalIntegrable (fun t => normHsSq 2 (W t)) volume 0 τ) :
    let Φ := fun t => ((x t).val : Wf N D)
    let F := fun t => sectorPotentialAction (W t) (x t)
    SpectralWeakEquation Vee τ x₀ x F ∧
      (∀ t ∈ Icc 0 τ, x t = b.spectralEvolution E t x₀ -
        I • ∫ s in (0 : ℝ)..t, b.spectralEvolution E (t - s) (F s)) ∧
      InClass Φ τ ∧ IsSolution Vee W x₀.val τ Φ :=
  spectral_indexed_flow_weak_solution he hD hv hτ h₀ d.toIndexed W hm hb hW hc hl hae hI

end DFT.Continuum.Torus.TDDFT
