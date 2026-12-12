/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.Dispersion.Channels.ContinuumUpper
import QM.Dispersion.Channels.ResponseResidual

/-!
# Quantitative energy error for compact response trials
-/

namespace QM.Dispersion
open QM.Schrodinger QM.Schrodinger.HVZ QM.Schrodinger.Kato QuantumMechanics
open MeasureTheory SpaceDHilbertSpace SchwartzMap Filter Topology
open scoped InnerProductSpace
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "S" => Space (2*3)
local notation "H" => SpaceDHilbertSpace (2*3)

/-- Constants in the direct and dipole errors are independent of the test
and of the axis. The remaining term is its interaction image. -/
theorem responseTrial_scaled_error :
    ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧ ∀ {R : ℝ}, 1 ≤ R → ∀ {n : E} (hn : ‖n‖=1) (f : 𝓢(S,ℂ)),
      let F := schwartzIncl volume f
      let V := interactionImage R n F
      (⇑V =ᵐ[volume] fun x => (interactionMultiplier R n x : ℂ)*F x) →
      R*|R^6*(inner ℂ (responseTrial R f) (responseTrialAction R n f)).re-responseTrialCoefficient hn f|
        ≤ B + ‖F‖*(C + R*‖V‖) := by
  obtain ⟨B,hB,bd⟩ := continuum_direct_estimate
  obtain ⟨D,hD,dd⟩ := continuum_dipole_residual
  refine ⟨B,2*Real.sqrt D,hB,by positivity,?_⟩
  intro R hr n hn f F V hit
  let G := interactionImage R n continuumGround
  let W := ((R^3:ℝ):ℂ) • G - continuumSource hn
  have hp := zero_lt_one.trans_le hr
  have g : R^8*‖inner ℂ continuumGround G‖ ≤ B := by simpa only [G,interactionImage_ground hr] using bd hr hn
  have w : R*‖W‖ ≤ Real.sqrt D := by
    apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    rw [mul_pow,Real.sq_sqrt hD]
    simpa only [W,G,interactionImage_ground hr] using dd hr hn
  have cs (a b : H) : |(inner ℂ a b).re| ≤ ‖a‖*‖b‖ := (Complex.abs_re_le_norm _).trans (norm_inner_le_norm ..)
  have a : R*(R^6*|(inner ℂ continuumGround G).re|) ≤ B := by
    have hh := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hr (by decide : 7 ≤ 8))
      (abs_nonneg (inner ℂ continuumGround G).re)
    have h := mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm (inner ℂ continuumGround G)) (pow_nonneg hp.le 8)
    linarith only [hh,h,g]
  have eq := responseTrial_energy_identity R n f hr hit
  have dif : R^6*(inner ℂ (responseTrial R f) (responseTrialAction R n f)).re-responseTrialCoefficient hn f =
      R^6*(inner ℂ continuumGround G).re - 2*(inner ℂ F W).re + (inner ℂ F V).re := by
    rw [eq,responseTrialCoefficient]
    simp only [W,inner_sub_right,Complex.sub_re,G,F,V]
    ring
  rw [dif]
  have tri := abs_add_le (R^6*(inner ℂ continuumGround G).re-2*(inner ℂ F W).re) (inner ℂ F V).re
  have sub := abs_sub (R^6*(inner ℂ continuumGround G).re) (2*(inner ℂ F W).re)
  rw [abs_mul,abs_of_nonneg (pow_nonneg hp.le 6),abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at sub
  have sum := tri.trans (add_le_add sub le_rfl)
  have bound := mul_le_mul_of_nonneg_left sum hp.le
  linarith only [bound,a,mul_le_mul_of_nonneg_left (cs F W) hp.le,
    mul_le_mul_of_nonneg_left (cs F V) hp.le,mul_le_mul_of_nonneg_left w (norm_nonneg F)]

/-- Finite-separation numerator estimate about the true coefficient.
The error from the independent response equation is quadratic, and
the trial may be chosen separately at each separation. -/
theorem responseTrial_continuum_error :
    ∃ B C δ : ℝ, 0 ≤ B ∧ 0 ≤ C ∧ 0 < δ ∧
      ∀ {R : ℝ}, 1 ≤ R → ∀ {n : E} (hn : ‖n‖=1) (f : 𝓢(S,ℂ)),
      let F := schwartzIncl volume f
      let V := interactionImage R n F
      (⇑V =ᵐ[volume] fun x => (interactionMultiplier R n x : ℂ)*F x) →
      R*|R^6*(inner ℂ (responseTrial R f) (responseTrialAction R n f)).re + continuumLondonCoefficient hn| ≤
        B + ‖F‖*(C + R*‖V‖) + R*(‖responseAction f-continuumSource hn‖^2/δ) := by
  obtain ⟨B,C,hB,hC,est⟩ := responseTrial_scaled_error
  obtain ⟨δ,hδ,loss⟩ := continuumLondon_residual_bound
  refine ⟨B,C,δ,hB,hC,hδ,?_⟩
  intro R hR n hn f F V hit
  have b := loss hn (responseCoreVector f)
  dsimp only at b
  unfold independentExcitation at b
  rw [responseCoreVector_action] at b
  change 0 ≤ continuumLondonCoefficient hn -
      (2*(inner ℂ (continuumSource hn) F).re - (inner ℂ F (responseAction f)).re) ∧ _ at b
  have sym : (inner ℂ (continuumSource hn) F).re = (inner ℂ F (continuumSource hn)).re := by
    rw [← inner_conj_symm F (continuumSource hn),Complex.conj_re]
  have eq : continuumLondonCoefficient hn -
      (2*(inner ℂ (continuumSource hn) F).re - (inner ℂ F (responseAction f)).re) =
      responseTrialCoefficient hn f + continuumLondonCoefficient hn := by
    rw [sym]; unfold responseTrialCoefficient; change _ = (inner ℂ F _).re - 2*(inner ℂ F _).re + _; ring
  change 0 ≤ _ ∧ δ*(continuumLondonCoefficient hn -
      (2*(inner ℂ (continuumSource hn) F).re - (inner ℂ F (responseAction f)).re)) ≤
      ‖responseAction f-continuumSource hn‖^2 at b
  rw [eq] at b
  have hb := (le_div_iff₀ hδ).2 ((mul_comm _ δ).trans_le b.2)
  let A := R^6*(inner ℂ (responseTrial R f) (responseTrialAction R n f)).re
  let L := responseTrialCoefficient hn f
  let c := continuumLondonCoefficient hn
  have tri : |A+c| ≤ |A-L| + (L+c) := by
    calc |A+c| = |(A-L)+(L+c)| := by ring_nf
         _ ≤ |A-L|+|L+c| := abs_add_le ..
         _ = _ := by rw [abs_of_nonneg b.1]
  have hp : 0 ≤ R := le_trans zero_le_one hR
  change R*|A+c| ≤ _
  exact (mul_le_mul_of_nonneg_left tri hp).trans ((mul_add ..).trans_le
    (add_le_add (est hR hn f hit) (mul_le_mul_of_nonneg_left hb hp)))

private theorem localized_image_rate {R M : ℝ} (hr : 1 ≤ R) (hM : 0 ≤ M)
    {n : E} (hn : ‖n‖=1) (f : 𝓢(S,ℂ)) (hs : ∀ x, f x ≠ 0 → ‖x‖ ≤ R/4)
    (hf : ‖schwartzIncl volume f‖ ≤ M) :
    let F := schwartzIncl volume f
    let V := interactionImage R n F
    (⇑V =ᵐ[volume] fun x => (interactionMultiplier R n x:ℂ)*F x) ∧ R*‖V‖ ≤ 2*M := by
  let F := schwartzIncl volume f
  obtain ⟨v,hv,bv⟩ := localized_interaction_bound hr (by linarith : 4*(R/4) ≤ R) hn f hs
  have rep : ⇑v =ᵐ[volume] fun x => (interactionMultiplier R n x:ℂ)*F x :=
    hv.trans ((schwartzIncl_coe_ae f).mono fun x hx => congrArg (fun z => (interactionMultiplier R n x:ℂ)*z) hx.symm)
  have he := interactionImage_eq rep
  have vbound : R*‖v‖ ≤ 2*M := by
    apply le_of_mul_le_mul_right (a := R^2) _ (pow_pos (zero_lt_one.trans_le hr) _)
    change ‖F‖ ≤ M at hf
    change R^3*‖v‖ ≤ (20*(R/4)^2)*‖F‖ at bv
    nlinarith only [bv,mul_le_mul_of_nonneg_right hf (sq_nonneg R),
      mul_nonneg hM (sq_nonneg R)]
  exact ⟨he.symm ▸ rep,he.symm ▸ vbound⟩

/-- A trial with support in the ball of radius R/4 and bounded L² norm
has a seventh-order numerator error about the true coefficient whenever
R times its squared response residual stays bounded. -/
theorem localized_responseTrial_continuum_rate {M D : ℝ} (hM : 0 ≤ M) (hD : 0 ≤ D) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {R : ℝ}, 1 ≤ R → ∀ {n : E} (hn : ‖n‖=1) (f : 𝓢(S,ℂ)),
      (∀ x, f x ≠ 0 → ‖x‖ ≤ R/4) → ‖schwartzIncl volume f‖ ≤ M →
      R*‖responseAction f-continuumSource hn‖^2 ≤ D →
      R*|R^6*(inner ℂ (responseTrial R f) (responseTrialAction R n f)).re + continuumLondonCoefficient hn| ≤ K := by
  obtain ⟨B,C,δ,hB,hC,hδ,est⟩ := responseTrial_continuum_error
  refine ⟨B+M*(C+2*M)+D/δ,by positivity,?_⟩
  intro R hr n hn f hs hf hd
  obtain ⟨rep,vbound⟩ := localized_image_rate hr hM hn f hs hf
  have h := est hr hn f rep
  have q := div_le_div_of_nonneg_right hd hδ.le
  rw [mul_div_assoc] at q
  exact h.trans (add_le_add (add_le_add_right (mul_le_mul hf
    (add_le_add_right vbound C) (by positivity) hM) B) q)

/-- The shifted molecular action has squared norm of order at most
$R^{-7}$ under the same localization and response-residual hypotheses.
This is the error entering the lower spectral comparison. -/
theorem localized_responseTrial_action_rate {M D : ℝ} (hM : 0 ≤ M) (hD : 0 ≤ D) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {R : ℝ}, 1 ≤ R → ∀ {n : E} (hn : ‖n‖=1) (f : 𝓢(S,ℂ)),
      (∀ x, f x ≠ 0 → ‖x‖ ≤ R/4) → ‖schwartzIncl volume f‖ ≤ M →
      R*‖responseAction f-continuumSource hn‖^2 ≤ D →
      R^7*‖responseTrialAction R n f‖^2 ≤ K := by
  obtain ⟨B,hB,bd⟩ := continuum_dipole_residual
  refine ⟨3*(B+D+(2*M)^2),by positivity,?_⟩
  intro R hr n hn f hs hf hd
  let V := interactionImage R n (schwartzIncl volume f)
  let W := ((R^3:ℝ):ℂ) • interactionImage R n continuumGround - continuumSource hn
  let T := continuumSource hn - responseAction f
  have hR : 0 < R := zero_lt_one.trans_le hr
  have act : ((R^3:ℝ):ℂ) • responseTrialAction R n f = W+T-V := by
    simp only [responseTrialAction,smul_sub,smul_smul]
    rw [← Complex.ofReal_mul,show R^3*(1/R^3)=1 by field_simp,Complex.ofReal_one,one_smul]
    dsimp only [W,T,V]
    abel
  have w : R^2*‖W‖^2 ≤ B := by simpa only [W,interactionImage_ground hr] using bd hr hn
  have t : R*‖T‖^2 ≤ D := by simpa only [T,norm_sub_rev (continuumSource hn)] using hd
  have v : R*‖V‖ ≤ 2*M := (localized_image_rate hr hM hn f hs hf).2
  have w' : R*‖W‖^2 ≤ B := (mul_le_mul_of_nonneg_right (by nlinarith : R ≤ R^2) (sq_nonneg _)).trans w
  have v' : R*‖V‖^2 ≤ (2*M)^2 := by
    have q := pow_le_pow_left₀ (mul_nonneg hR.le (norm_nonneg V)) v 2
    rw [mul_pow] at q
    exact (mul_le_mul_of_nonneg_right (by nlinarith : R ≤ R^2) (sq_nonneg _)).trans q
  have tri := (norm_sub_le (W+T) V).trans (add_le_add (norm_add_le W T) (le_refl ‖V‖))
  rw [← act,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hR.le _)] at tri
  have q := pow_le_pow_left₀ (by positivity : 0 ≤ R^3*‖responseTrialAction R n f‖) tri 2
  have cs : (‖W‖+‖T‖+‖V‖)^2 ≤ 3*(‖W‖^2+‖T‖^2+‖V‖^2) := by
    nlinarith only [sq_nonneg (‖W‖-‖T‖),sq_nonneg (‖T‖-‖V‖),sq_nonneg (‖V‖-‖W‖)]
  nlinarith only [mul_le_mul_of_nonneg_left (q.trans cs) hR.le,w',t,v']

/-- Each fixed compact response correction has a seventh-order energy
remainder about its own variational coefficient. -/
theorem compact_responseTrial_energy_rate {n : E} (hn : ‖n‖=1)
    (f : 𝓢(S,ℂ)) (hc : HasCompactSupport (⇑f)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ R : ℝ in atTop,
      R*|R^6*(inner ℂ (responseTrial R f) (responseTrialAction R n f)).re-responseTrialCoefficient hn f| ≤ K := by
  obtain ⟨B,C,hB,hC,est⟩ := responseTrial_scaled_error
  obtain ⟨M,hM,im⟩ := compact_interaction_bound f hc
  let F := schwartzIncl volume f
  refine ⟨B+‖F‖*(C+M),by positivity,?_⟩
  filter_upwards [im,eventually_interactionImage_trial f hc hn,eventually_ge_atTop (1:ℝ)] with R hv hit hr
  obtain ⟨v,he,hm⟩ := hv hn
  have eq : interactionImage R n F = v := interactionImage_eq
    (he.trans ((schwartzIncl_coe_ae f).mono fun x hx => congrArg (fun z => (interactionMultiplier R n x:ℂ)*z) hx.symm))
  have b := est hr hn f hit
  rw [show interactionImage R n (schwartzIncl volume f) = v from eq] at b
  have le : R ≤ R^3 := by simpa only [pow_one] using pow_le_pow_right₀ hr (by decide : 1 ≤ 3)
  exact b.trans (add_le_add_right (mul_le_mul_of_nonneg_left
    (add_le_add_right ((mul_le_mul_of_nonneg_right le (norm_nonneg _)).trans hm) C) (norm_nonneg F)) B)

end QM.Dispersion
