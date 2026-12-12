/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.Dispersion.Channels.ExchangeMoments

/-!
# Uniform exchange moments for the graph trial

Atomic polynomial moments bound the product and its interatomic image.
The compact response test, its independent action, and its interaction
image are supported in the same fixed ball.
-/

namespace QM.Dispersion
open QM.Schrodinger QM.Schrodinger.HVZ QM.Schrodinger.Kato QuantumMechanics
open QuantumMechanics.SpaceDQuantumSystem MeasureTheory SpaceDHilbertSpace SchwartzMap Filter Topology
open scoped InnerProductSpace Laplacian
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "S" => Space (2*3)
local notation "H" => SpaceDHilbertSpace (2*3)
local notation "vol₂" => (Measure.prod (volume : Measure E) volume)

private lemma density (p : E × E) :
    orbitalWeight (hydrogenConfiguration 0 p)^16*(neutralProductOrbital 0 (hydrogenConfiguration 0 p))^2 = pairWeight 16 p := by
  obtain ⟨hl,hr⟩ := hydrogenConfiguration_positions 0 p
  have sq (x : E) : (Real.exp (-‖x‖)/Real.sqrt Real.pi)^2 = slaterMoment 0 x := by
    rw [div_pow, Real.sq_sqrt Real.pi_pos.le, ← Real.exp_nat_mul]; simp [slaterMoment]
  simp only [orbitalWeight,neutralProductOrbital,hl,hr,add_zero,sub_zero,mul_pow,sq,pairWeight,atomicWeight]
  ring

private lemma moment_change (u : H) (g : E × E → ℝ) (hg : Integrable g vol₂)
    (h : ∀ᵐ p : E × E, orbitalWeight (hydrogenConfiguration 0 p)^16*‖u (hydrogenConfiguration 0 p)‖^2 = g p) :
    HasExchangeMoment u (∫ p, g p ∂vol₂) := by
  let C := hydrogenConfiguration (0:E)
  have mp := hydrogenConfiguration_measurePreserving (0:E)
  have em := hydrogenConfiguration_measurableEmbedding (0:E)
  let F (x : S) := orbitalWeight x^16 * ‖u x‖^2
  have ae : F ∘ C =ᵐ[volume] g := h
  exact ⟨(mp.integrable_comp_emb em).mp (hg.congr ae.symm),
    ((mp.integral_comp em F).symm.trans (integral_congr_ae ae)).le⟩

theorem continuumGround_exchange_moment : HasExchangeMoment continuumGround (∫ p, pairWeight 16 p ∂vol₂) := by
  apply moment_change _ _ (pairWeight_integrable 16)
  filter_upwards [(hydrogenConfiguration_measurePreserving 0).quasiMeasurePreserving.ae_eq_comp continuumGround_ae] with p hp
  change continuumGround (hydrogenConfiguration 0 p) = (neutralProductOrbital 0 (hydrogenConfiguration 0 p):ℂ) at hp
  rw [hp,Complex.norm_real,Real.norm_eq_abs,sq_abs,density]

theorem groundInteraction_exchange_moment (n : E) :
    ∃ B : ℝ, ∀ {R : ℝ}, 1 ≤ R → HasExchangeMoment (interactionImage R n continuumGround) B := by
  obtain ⟨B,hB,h⟩ := interatomicCoulomb_weighted_sq 16
  refine ⟨B,fun hr => ?_⟩
  rename_i R
  rw [interactionImage_ground hr]
  let C := hydrogenConfiguration (0:E)
  have mp := (hydrogenConfiguration_measurePreserving 0).quasiMeasurePreserving
  have v := h R hr n
  have hm : HasExchangeMoment (groundInteraction hr n) _ := moment_change _ _ v.1 (by
    filter_upwards [mp.ae_eq_comp (groundInteraction_ae hr n),mp.ae_eq_comp continuumGround_ae] with p hg hw
    change groundInteraction hr n (C p) = (interactionMultiplier R n (C p):ℂ)*continuumGround (C p) at hg
    change continuumGround (C p) = (neutralProductOrbital 0 (C p):ℂ) at hw
    obtain ⟨hl,hh⟩ := hydrogenConfiguration_positions 0 p
    have e : interactionMultiplier R n (C p) = interatomicCoulomb R n p := by simp [C,interactionMultiplier,hl,hh]
    change orbitalWeight (C p)^16 * ‖groundInteraction hr n (C p)‖^2 = _
    rw [hg,hw,← Complex.ofReal_mul,Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_pow,e,← density]
    ring)
  exact ⟨hm.1,hm.2.trans v.2⟩

private lemma bounded_moment {u : H} {a : ℝ} (ha : 0 ≤ a)
    (hs : ∀ᵐ x, a < ‖x‖ → u x = 0) : HasExchangeMoment u (((1+a)^2)^16*‖u‖^2) := by
  let K := ((1+a)^2)^16
  have hi := ((Lp.memLp u).integrable_norm_pow (by decide : (2:ℕ) ≠ 0)).const_mul K
  have bd : ∀ᵐ x, orbitalWeight x^16 * ‖u x‖^2 ≤ K * ‖u x‖^2 := by
    filter_upwards [hs] with x hx
    by_cases h : a < ‖x‖
    · simp [hx h]
    · have h₀ := (norm_pos_le (0:Fin 2) x).trans (le_of_not_gt h)
      have h₁ := (norm_pos_le (1:Fin 2) x).trans (le_of_not_gt h)
      have e : orbitalWeight x ≤ (1+a)^2 := by
        rw [sq]; exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zero_le_one.trans (orbitalWeight_one x)) e 16) (sq_nonneg _)
  have meas := (measurable_orbitalWeight.pow_const 16).aestronglyMeasurable.mul ((Lp.aestronglyMeasurable u).norm.pow 2)
  have integ : Integrable (fun x => orbitalWeight x^16*‖u x‖^2) := hi.mono' meas (bd.mono fun x hx => by
    change ‖orbitalWeight x^16*‖u x‖^2‖ ≤ _
    rw [Real.norm_of_nonneg (by positivity)]; exact hx)
  refine ⟨integ,?_⟩
  rw [norm_sq_eq_integral,← integral_const_mul]
  exact integral_mono_ae integ hi bd

theorem responseAction_support (f : 𝓢(S,ℂ)) : ∀ᵐ x, x ∉ tsupport (⇑f) → responseAction f x = 0 := by
  let y := independentHydrogenPair.schwartzDom _ independent_potential_eq f
  filter_upwards [Lp.coeFn_add (independentHydrogenPair.hamiltonianOperator y) (schwartzIncl volume f),
    independentHydrogenPair.hamiltonian_schwartz_ae _ rfl independent_potential_eq f,schwartzIncl_coe_ae f] with x ha hv hf
  intro hx
  have der (g : 𝓢(S,ℂ)) (j : Fin (2*3)) : tsupport (⇑(dB j g)) ⊆ tsupport (⇑g) := tsupport_fderiv_apply_subset ℝ _
  have hz (j : Fin (2*3)) : dB j (dB j f) x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (der f j (der (dB j f) j h)))
  change (independentHydrogenPair.hamiltonianOperator y + schwartzIncl volume f) x = _
  rw [ha,Pi.add_apply,hv,hf,image_eq_zero_of_notMem_tsupport hx,laplacian_schwartz_eq_sum]
  simp only [hz,Finset.sum_const_zero,mul_zero,add_zero]

theorem responseTrial_moments (f : 𝓢(S,ℂ)) (hc : HasCompactSupport (⇑f)) {n : E} (hn : ‖n‖=1) :
    ∃ A B : ℝ, ∀ᶠ R : ℝ in atTop, HasExchangeMoment (responseTrial R f) A ∧
      HasExchangeMoment (responseTrialAction R n f) B := by
  obtain ⟨b,hb⟩ := hc.isCompact.isBounded.subset_closedBall (0:S)
  let a := max 0 b
  have ha : 0 ≤ a := le_max_left ..
  have far (x : S) (hx : a < ‖x‖) : x ∉ tsupport (⇑f) := by
    intro inS
    have d : ‖x‖ ≤ b := by simpa using hb inS
    exact (not_lt_of_ge (d.trans (le_max_right ..))) hx
  have fm := bounded_moment (u := schwartzIncl volume f) ha ((schwartzIncl_coe_ae f).mono fun x he h =>
    he.trans (image_eq_zero_of_notMem_tsupport (far x h)))
  have am := bounded_moment ha ((responseAction_support f).mono fun x hx h => hx (far x h))
  obtain ⟨M,hM⟩ := groundInteraction_exchange_moment n
  let K := ((1+a)^2)^16
  let B₀ := K*‖responseAction f‖^2
  refine ⟨2*((∫ p, pairWeight 16 p ∂vol₂) + K*‖schwartzIncl volume f‖^2),2*(M+2*(B₀+K)),?_⟩
  have tend := (tendsto_interactionImage_trial f hc hn).norm
  rw [norm_zero] at tend
  filter_upwards [eventually_interactionImage_trial f hc hn,eventually_ge_atTop (1:ℝ),
    tend.eventually_lt_const zero_lt_one] with R hit hr hv
  let v := interactionImage R n (schwartzIncl volume f)
  have hm := bounded_moment (u := v) ha (by
    filter_upwards [hit,schwartzIncl_coe_ae f] with x hx hf
    intro h
    change v x = _ at hx ⊢
    rw [hx,hf,image_eq_zero_of_notMem_tsupport (far x h),mul_zero])
  have hm' : HasExchangeMoment v K := ⟨hm.1,hm.2.trans (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) hv.le))⟩
  let c : ℂ := ((1/R^3:ℝ):ℂ)
  have hnorm : ‖c‖ ≤ 1 := by
    rw [show ‖c‖ = |1/R^3| from Complex.norm_real _,abs_of_nonneg (by positivity),one_div]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hr)
  refine ⟨continuumGround_exchange_moment.sub (fm.smul hnorm),?_⟩
  have neg := hm'.smul (c := (-1:ℂ)) (by simp)
  have sum := am.sub neg
  simp only [neg_one_smul,sub_neg_eq_add] at sum
  exact (hM hr).sub (sum.smul hnorm)

/-- Even after London scaling, exchange between the two assignments vanishes. -/
theorem tendsto_scaled_exchange {u v : ℝ → H} {A B : ℝ}
    (hm : ∀ᶠ R in atTop, HasExchangeMoment (u R) A ∧ HasExchangeMoment (v R) B)
    {n : E} (hn : ‖n‖=1) :
    Tendsto (fun R : ℝ => R^6*‖inner ℂ (translateState (posAdj 1 (R • n)) (u R))
      (exchange swapElectrons (translateState (posAdj 1 (R • n)) (v R)))‖) atTop (𝓝 0) := by
  apply squeeze_zero' _ _ ((tendsto_pow_atTop (by decide : 2 ≠ 0)).const_div_atTop (2^8*(A+B)))
  · exact .of_forall fun R => mul_nonneg (by positivity) (norm_nonneg _)
  filter_upwards [hm,eventually_gt_atTop (0:ℝ)] with R h hR
  apply (le_div_iff₀ (by positivity : 0 < R^2)).mpr
  have b := exchange_moment_bound (R • n) h.1 h.2
  rw [show ‖R • n‖ = R by simp [norm_smul,hn,abs_of_pos hR]] at b
  linarith only [b]

end QM.Dispersion
