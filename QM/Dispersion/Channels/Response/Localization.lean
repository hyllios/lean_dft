/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.Dispersion.Channels.PairFactorization
import QM.Dispersion.Channels.ResponseTrialRate
import QM.Schrodinger.HVZ.FormRellich

/-!
# Finite-radius localization of the hydrogen response

The squared dipole source has second spatial moment 90 in atomic units.
This controls the error from cutting off the source on the molecular scale.
-/

namespace QM.Dispersion
open QM.Schrodinger QM.Schrodinger.HVZ QM.Schrodinger.Kato QuantumMechanics
open MeasureTheory SpaceDHilbertSpace SchwartzMap Filter Metric
open scoped Laplacian
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "S" => Space (2*3)
local notation "H" => SpaceDHilbertSpace (2*3)
local notation "μ" => (Measure.prod (volume : Measure E) volume)

/-- Second moment of the squared dipole source in laboratory coordinates. -/
theorem continuumSource_second_moment {n : E} (hn : ‖n‖=1) :
    (∫ x : S, ‖x‖^2 * ‖continuumSource hn x‖^2) = 90 := by
  let F (i j : ℕ) (p : E × E) := slaterMoment i p.1 * slaterMoment j p.2 * hydrogenDipole n p.1 p.2 ^ 2
  have intF (i j) : Integrable (F i j) μ := by
    apply Integrable.of_integral_ne_zero
    rw [show (∫ p, F i j p ∂μ) = _ from dipole_moment_pair hn i j]
    positivity
  let C := hydrogenConfiguration (0:E)
  have mp := hydrogenConfiguration_measurePreserving (0:E)
  rw [← mp.integral_comp (hydrogenConfiguration_measurableEmbedding 0)]
  have eq : (fun p => ‖C p‖^2 * ‖continuumSource hn (C p)‖^2) =ᵐ[μ]
      fun p => (1/4:ℝ)*(F 2 0 p + F 0 2 p) := by
    filter_upwards [mp.quasiMeasurePreserving.ae_eq_comp (continuumSource_ae hn)] with p h
    change continuumSource hn (C p) = (continuumDipoleSource n (C p) : ℂ) at h
    obtain ⟨hl,hr⟩ := hydrogenConfiguration_positions 0 p
    have m (x : E) : slaterMoment 2 x = 4*‖x‖^2*slaterMoment 0 x := by unfold slaterMoment; ring
    rw [h,Complex.norm_real,Real.norm_eq_abs,sq_abs,continuumDipoleSource,mul_pow,
      norm_sq_eq_sum_pos (N := 2),Fin.sum_univ_two]
    simp only [C,hl,hr,add_zero,neutralProductOrbital_density,F,m]
    ring
  change (∫ p, ‖C p‖^2 * ‖continuumSource hn (C p)‖^2 ∂μ) = 90
  rw [integral_congr_ae eq,integral_const_mul,integral_add (intF 2 0) (intF 0 2)]
  dsimp only [F]
  rw [dipole_moment_pair hn,dipole_moment_pair hn]
  norm_num [Nat.factorial]

private noncomputable def responseBump : ContDiffBump (0:S) := ⟨1/8,1/4,by norm_num,by norm_num⟩

/-- Smooth cutoff equal to one on the ball of radius R/8 and supported
in the closed ball of radius R/4 for positive R. -/
noncomputable def responseCutoff (R : ℝ) (x : S) : ℝ := responseBump (R⁻¹ • x)

private lemma cutoff_range (R : ℝ) (x : S) : 0 ≤ responseCutoff R x ∧ responseCutoff R x ≤ 1 :=
  ⟨responseBump.nonneg,responseBump.le_one⟩

theorem responseCutoff_one {R : ℝ} (hR : 0 < R) {x : S} (hx : ‖x‖ ≤ R/8) : responseCutoff R x = 1 := by
  apply responseBump.one_of_mem_closedBall
  rw [mem_closedBall_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hR)]
  change R⁻¹*‖x‖ ≤ 1/8
  rw [← div_eq_inv_mul,div_le_iff₀ hR]
  linarith

theorem responseCutoff_radius {R : ℝ} (hR : 0 < R) {x : S} (hx : responseCutoff R x ≠ 0) : ‖x‖ ≤ R/4 := by
  have h : R⁻¹ • x ∈ Function.support (responseBump : S → ℝ) := hx
  rw [responseBump.support_eq,mem_ball_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hR)] at h
  change R⁻¹*‖x‖ < 1/4 at h
  rw [← div_eq_inv_mul,div_lt_iff₀ hR] at h
  linarith

private lemma cutoff_smooth (R : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (responseCutoff R) :=
  responseBump.contDiff.comp (contDiff_const_smul _)

private lemma cutoff_mem (R : ℝ) : MemLp (fun x => (responseCutoff R x : ℂ)) ⊤ volume := by
  apply memLp_top_of_bound (Complex.continuous_ofReal.comp (cutoff_smooth R).continuous).aestronglyMeasurable 1
  filter_upwards with x
  change ‖(responseCutoff R x : ℂ)‖ ≤ 1
  simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (cutoff_range R x).1] using (cutoff_range R x).2

/-- Multiplication by the molecular-scale cutoff on the physical Hilbert space. -/
noncomputable def responseCutoffOperator (R : ℝ) : H →L[ℂ] H := boundedMultiplier (cutoff_mem R)

private lemma norm_from_weight (u v : H) (R : ℝ)
    (moment : (∫ x : S, ‖x‖^2 * ‖v x‖^2) = 90)
    (major : ∀ᵐ x, R^2*‖u x‖^2 ≤ 64*(‖x‖^2*‖v x‖^2)) :
    R^2*‖u‖^2 ≤ 5760 := by
  have hm : Integrable (fun x : S => ‖x‖^2*‖v x‖^2) := Integrable.of_integral_ne_zero (moment.trans_ne (by norm_num))
  have hi : Integrable (fun x : S => ‖u x‖^2) := (Lp.memLp u).integrable_norm_pow (by decide : (2:ℕ) ≠ 0)
  rw [norm_sq_eq_integral,← integral_const_mul]
  have est := integral_mono_ae (hi.const_mul (R^2)) (hm.const_mul 64) major
  rw [integral_const_mul (64:ℝ),moment] at est
  exact est.trans_eq (by norm_num)

/-- Uniform squared error of the cutoff on the physical source. -/
theorem responseCutoff_source_error {R : ℝ} (hR : 0 < R) {n : E} (hn : ‖n‖=1) :
    R^2*‖responseCutoffOperator R (continuumSource hn)-continuumSource hn‖^2 ≤ 5760 := by
  let b := continuumSource hn
  let e := responseCutoffOperator R b - b
  apply norm_from_weight e b R (continuumSource_second_moment hn)
  filter_upwards [Lp.coeFn_sub (responseCutoffOperator R b) b,boundedMultiplier_ae (cutoff_mem R) b] with x hs hc
  change (responseCutoffOperator R b) x = _ at hc
  change (e x) = _ at hs
  rw [hs,Pi.sub_apply,hc,← sub_one_mul]
  by_cases small : ‖x‖ ≤ R/8
  · simp [responseCutoff_one hR small]; positivity
  · have h : ‖(responseCutoff R x : ℂ)-1‖ ≤ 1 := by
      rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_le]
      constructor <;> linarith [(cutoff_range R x).1,(cutoff_range R x).2]
    have r : R^2 ≤ 64*‖x‖^2 := by
      have hle : R ≤ 8*‖x‖ := by linarith [lt_of_not_ge small]
      nlinarith only [pow_le_pow_left₀ hR.le hle 2]
    rw [norm_mul,mul_pow]
    nlinarith only [mul_le_mul_of_nonneg_right
      (mul_le_mul r (pow_le_pow_left₀ (norm_nonneg _) h 2) (sq_nonneg _) (by positivity)) (sq_nonneg ‖b x‖)]

private noncomputable def dir (j : Fin (2*3)) (J : 𝓢(S,ℝ)) : 𝓢(S,ℝ) :=
  LineDeriv.lineDerivOp (Space.basis j) J

private lemma dir_apply (j : Fin (2*3)) (J : 𝓢(S,ℝ)) (x : S) :
    dir j J x = fderiv ℝ (⇑J) x (Space.basis j) := lineDerivOp_apply_eq_fderiv _ _ _

private lemma diff_product (j : Fin (2*3)) (J : 𝓢(S,ℝ)) (f : 𝓢(S,ℂ)) :
    dB j (cutMul J f) = cutMul J (dB j f) + cutMul (dir j J) f := by
  ext x
  rw [dB_cutMul J.hasTemperateGrowth,add_apply,cutMul_apply' J.hasTemperateGrowth,
    cutMul_apply' (dir j J).hasTemperateGrowth,dir_apply]

private lemma diff2_product (j : Fin (2*3)) (J : 𝓢(S,ℝ)) (f : 𝓢(S,ℂ)) (x : S) :
    dB j (dB j (cutMul J f)) x = (J x:ℂ)*dB j (dB j f) x +
      2*((dir j J x:ℂ)*dB j f x) + (dir j (dir j J) x:ℂ)*f x := by
  rw [diff_product]
  rw [show ∀ g h : 𝓢(S,ℂ), dB j (g+h) = dB j g + dB j h from
    fun _ _ => LineDeriv.lineDerivOp_add ..,diff_product,diff_product]
  simp only [add_apply,cutMul_apply J.hasTemperateGrowth,cutMul_apply (dir j J).hasTemperateGrowth,
    cutMul_apply (dir j (dir j J)).hasTemperateGrowth]
  ring

private noncomputable def commTerm (J : 𝓢(S,ℝ)) (f : 𝓢(S,ℂ)) (j : Fin (2*3)) : 𝓢(S,ℂ) :=
  cutMul (dir j J) (dB j f) + (1/2:ℂ) • cutMul (dir j (dir j J)) f

private lemma action_ae (f : 𝓢(S,ℂ)) : ⇑(responseAction f) =ᵐ[volume] fun x =>
    -(1/2:ℂ)*(∑ j, dB j (dB j f) x) + (independentHydrogenPair.potential x : ℂ)*f x + f x := by
  let y := independentHydrogenPair.schwartzDom _ independent_potential_eq f
  filter_upwards [Lp.coeFn_add (independentHydrogenPair.hamiltonianOperator y) (schwartzIncl volume f),
    independentHydrogenPair.hamiltonian_schwartz_ae _ rfl independent_potential_eq f,schwartzIncl_coe_ae f] with x ha hv hf
  change (independentHydrogenPair.hamiltonianOperator y + schwartzIncl volume f) x = _
  rw [ha,Pi.add_apply,hv,hf,laplacian_schwartz_eq_sum]

private lemma cutoff_commutator {R : ℝ} (J : 𝓢(S,ℝ)) (hJ : (⇑J) = responseCutoff R) (f : 𝓢(S,ℂ)) :
    responseAction (cutMul J f) = responseCutoffOperator R (responseAction f) -
      ∑ j, schwartzIncl volume (commTerm J f j) := by
  apply Lp.ext
  filter_upwards [action_ae (cutMul J f),action_ae f,boundedMultiplier_ae (cutoff_mem R) (responseAction f),
    Lp.coeFn_sub (responseCutoffOperator R (responseAction f)) (∑ j, schwartzIncl volume (commTerm J f j)),
    Lp.coeFn_finsetSum Finset.univ (fun j => schwartzIncl volume (commTerm J f j)),
    ae_all_iff.2 (fun j => schwartzIncl_coe_ae (commTerm J f j))] with x hl hf hc hd hs ht
  change responseCutoffOperator R (responseAction f) x = _ at hc
  rw [hl,hd,Pi.sub_apply,hc,hf,hs,← hJ]
  simp only [Finset.sum_apply,ht]
  simp only [commTerm,add_apply,smul_apply,smul_eq_mul,cutMul_apply J.hasTemperateGrowth,
    fun j => cutMul_apply (dir j J).hasTemperateGrowth,
    fun j => cutMul_apply (dir j (dir j J)).hasTemperateGrowth,diff2_product,
    Finset.sum_add_distrib,← Finset.mul_sum]
  ring

private noncomputable def base : 𝓢(S,ℝ) :=
  responseBump.hasCompactSupport.toSchwartzMap responseBump.contDiff

private noncomputable def scale {R : ℝ} (hr : 0 < R) : S ≃L[ℝ] S :=
  (LinearEquiv.smulOfNeZero ℝ S R⁻¹ (inv_ne_zero hr.ne')).toContinuousLinearEquiv

private noncomputable def dilate {R : ℝ} (hr : 0 < R) (J : 𝓢(S,ℝ)) : 𝓢(S,ℝ) :=
  compCLMOfContinuousLinearEquiv ℝ (scale hr) J

private lemma dir_dilate {R : ℝ} (hr : 0 < R) (J : 𝓢(S,ℝ)) (j : Fin (2*3)) :
    dir j (dilate hr J) = R⁻¹ • dilate hr (dir j J) := by
  unfold dir dilate
  rw [lineDerivOp_compCLMOfContinuousLinearEquiv]
  change compCLMOfContinuousLinearEquiv ℝ _ (LineDeriv.lineDerivOp (R⁻¹ • Space.basis j) J) = _
  rw [LineDeriv.lineDerivOp_left_smul,map_smul]

private lemma dir2_dilate {R : ℝ} (hr : 0 < R) (J : 𝓢(S,ℝ)) (j : Fin (2*3)) :
    dir j (dir j (dilate hr J)) = (R⁻¹*R⁻¹) • dilate hr (dir j (dir j J)) := by
  rw [dir_dilate,show ∀ (c : ℝ) (g : 𝓢(S,ℝ)), dir j (c • g) = c • dir j g from
    fun _ _ => LineDeriv.lineDerivOp_smul ..,dir_dilate,smul_smul]

private lemma norm_cutMul_le (J : 𝓢(S,ℝ)) (f : 𝓢(S,ℂ)) {B : ℝ} (hb : ∀ x, ‖J x‖ ≤ B) :
    ‖schwartzIncl volume (cutMul J f)‖ ≤ B*‖schwartzIncl volume f‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [schwartzIncl_coe_ae (cutMul J f),schwartzIncl_coe_ae f] with x hg hf
  rw [hg,hf,cutMul_apply' J.hasTemperateGrowth,norm_smul]
  exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)

private lemma cutoff_contraction (R : ℝ) (u : H) : ‖responseCutoffOperator R u‖ ≤ ‖u‖ := by
  apply (Lp.norm_le_mul_norm_of_ae_le_mul (c := 1) ?_).trans_eq (one_mul _)
  filter_upwards [boundedMultiplier_ae (cutoff_mem R) u] with x hx
  change responseCutoffOperator R u x = _ at hx
  rw [hx,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (cutoff_range R x).1]
  exact mul_le_mul_of_nonneg_right (cutoff_range R x).2 (norm_nonneg _)

private noncomputable def derivativeCost (j : Fin (2*3)) : ℝ :=
  SchwartzMap.seminorm ℝ 0 0 (dir j base) + SchwartzMap.seminorm ℝ 0 0 (dir j (dir j base))

private lemma scaled_commTerm {R M : ℝ} (hr : 1 ≤ R) (f : 𝓢(S,ℂ)) (j : Fin (2*3))
    (hf : ‖schwartzIncl volume f‖ ≤ M) (hd : ‖schwartzIncl volume (dB j f)‖ ≤ M) :
    let hr' := zero_lt_one.trans_le hr
    R*‖schwartzIncl volume (commTerm (dilate hr' base) f j)‖ ≤ derivativeCost j*M := by
  intro hr'
  let a := SchwartzMap.seminorm ℝ 0 0 (dir j base)
  let b := SchwartzMap.seminorm ℝ 0 0 (dir j (dir j base))
  let J := dilate hr' base
  have inv : 0 ≤ R⁻¹ := inv_nonneg.mpr hr'.le
  have inv1 : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr
  have da (x : S) : ‖dir j J x‖ ≤ R⁻¹*a := by
    rw [show J = dilate hr' base from rfl,dir_dilate,smul_apply,norm_smul,Real.norm_eq_abs,abs_of_nonneg inv]
    exact mul_le_mul_of_nonneg_left (norm_le_seminorm ℝ (dir j base) (R⁻¹ • x)) inv
  have db (x : S) : ‖dir j (dir j J) x‖ ≤ R⁻¹*b := by
    rw [show J = dilate hr' base from rfl,dir2_dilate,smul_apply,norm_smul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg inv inv)]
    exact mul_le_mul (mul_le_of_le_one_right inv inv1)
      (norm_le_seminorm ℝ (dir j (dir j base)) (R⁻¹ • x)) (norm_nonneg _) inv
  have h1 := (norm_cutMul_le _ (dB j f) da).trans (mul_le_mul_of_nonneg_left hd (mul_nonneg inv (apply_nonneg _ _)))
  have h2 := (norm_cutMul_le _ f db).trans (mul_le_mul_of_nonneg_left hf (mul_nonneg inv (apply_nonneg _ _)))
  change R*‖schwartzIncl volume (commTerm J f j)‖ ≤ _
  rw [commTerm,map_add,map_smul]
  have h := norm_add_le (schwartzIncl volume (cutMul (dir j J) (dB j f)))
    ((1/2:ℂ) • schwartzIncl volume (cutMul (dir j (dir j J)) f))
  rw [norm_smul, norm_div] at h
  norm_num at h
  have bound : ‖schwartzIncl volume (cutMul (dir j J) (dB j f)) +
      (1/2:ℂ) • schwartzIncl volume (cutMul (dir j (dir j J)) f)‖ ≤ R⁻¹*((a+b)*M) := by
    linarith only [h,h1,h2,norm_nonneg (schwartzIncl volume (cutMul (dir j (dir j J)) f))]
  exact (mul_le_mul_of_nonneg_left bound hr'.le).trans_eq (by
    rw [← mul_assoc,mul_inv_cancel₀ hr'.ne',one_mul]; rfl)

/-- For every separation at least one, a smooth response trial fits in the
R/4 ball, has bounded L² norm, and solves the independent response equation
with L² residual at most a constant times 1/R. -/
theorem exists_localized_response_trial {n : E} (hn : ‖n‖=1) :
    ∃ M D : ℝ, 0 ≤ M ∧ 0 ≤ D ∧ ∀ {R : ℝ}, 1 ≤ R → ∃ f : 𝓢(S,ℂ),
      (∀ x, f x ≠ 0 → ‖x‖ ≤ R/4) ∧ ‖schwartzIncl volume f‖ ≤ M ∧
      R*‖responseAction f-continuumSource hn‖ ≤ D := by
  obtain ⟨M,hM,approx⟩ := exists_response_approx_bounded_gradient hn
  let K := ∑ j : Fin (2*3), derivativeCost j*M
  have hK : 0 ≤ K := Finset.sum_nonneg fun j _ =>
    mul_nonneg (add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)) hM
  refine ⟨M,1+K+76,hM,by positivity,?_⟩
  intro R hr
  have hp := zero_lt_one.trans_le hr
  obtain ⟨g,_,hg,hm,hd⟩ := approx (inv_pos.mpr hp)
  let J := dilate hp base
  have eqJ : ⇑J = responseCutoff R := rfl
  let f := cutMul J g
  have small : ‖schwartzIncl volume f‖ ≤ M := by
    refine (norm_cutMul_le J g (B := 1) (fun x => ?_)).trans ((one_mul _).trans_le hm)
    change ‖responseCutoff R x‖ ≤ 1
    rw [Real.norm_eq_abs,abs_of_nonneg (cutoff_range R x).1]
    exact (cutoff_range R x).2
  refine ⟨f,fun x hx => responseCutoff_radius hp (fun hz => hx (by
    change cutMul J g x = 0
    rw [cutMul_apply J.hasTemperateGrowth,show J x = 0 from hz]; simp)),small,?_⟩
  let C := ∑ j, schwartzIncl volume (commTerm J g j)
  have hc : R*‖C‖ ≤ K := by
    apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hp.le).trans
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    obtain ⟨⟨k,l⟩,rfl⟩ := (finProdFinEquiv : Fin 2 × Fin 3 ≃ Fin (2*3)).surjective j
    exact scaled_commTerm hr g _ hm (hd k l)
  let b := continuumSource hn
  let T := responseCutoffOperator R
  have hb : R*‖T b-b‖ ≤ 76 := by
    have q := responseCutoff_source_error hp hn
    change R^2*‖T b-b‖^2 ≤ 5760 at q
    apply (sq_le_sq₀ (mul_nonneg hp.le (norm_nonneg _)) (by norm_num : (0:ℝ) ≤ 76)).mp
    rw [mul_pow]; linarith only [q]
  have he : responseAction f-b = (T (responseAction g-b)-C)+(T b-b) := by
    rw [show responseAction f = T (responseAction g)-C from cutoff_commutator J eqJ g,map_sub]
    abel
  have contract := (cutoff_contraction R (responseAction g-b)).trans hg.le
  have e1 := mul_le_mul_of_nonneg_left contract hp.le
  rw [mul_inv_cancel₀ hp.ne'] at e1
  change R*‖responseAction f-b‖ ≤ _
  rw [he]
  have tri := (norm_add_le (T (responseAction g-b)-C) (T b-b)).trans
    (add_le_add (norm_sub_le _ _) le_rfl)
  have h := mul_le_mul_of_nonneg_left tri hp.le
  change R*‖T (responseAction g-b)‖ ≤ 1 at e1
  linarith only [h,e1,hb,hc]

/-- The localized trials simultaneously achieve seventh-order energy
numerator and squared molecular residual estimates about the true coefficient. -/
theorem exists_seventh_order_response_trial {n : E} (hn : ‖n‖=1) :
    ∃ M K : ℝ, 0 ≤ M ∧ 0 ≤ K ∧ ∀ {R : ℝ}, 1 ≤ R → ∃ f : 𝓢(S,ℂ),
      (∀ x, f x ≠ 0 → ‖x‖ ≤ R/4) ∧ ‖schwartzIncl volume f‖ ≤ M ∧
      R*|R^6*(inner ℂ (responseTrial R f) (responseTrialAction R n f)).re + continuumLondonCoefficient hn| ≤ K ∧
      R^7*‖responseTrialAction R n f‖^2 ≤ K := by
  obtain ⟨M,D,hM,_,trials⟩ := exists_localized_response_trial hn
  obtain ⟨B,hB,energy⟩ := localized_responseTrial_continuum_rate hM (sq_nonneg D)
  obtain ⟨A,_,action⟩ := localized_responseTrial_action_rate hM (sq_nonneg D)
  refine ⟨M,max B A,hM,hB.trans (le_max_left ..),?_⟩
  intro R hr
  obtain ⟨f,hs,hf,hd⟩ := trials hr
  have hp := zero_lt_one.trans_le hr
  have q := pow_le_pow_left₀ (mul_nonneg hp.le (norm_nonneg _)) hd 2
  rw [mul_pow] at q
  have h := (mul_le_mul_of_nonneg_right (by nlinarith : R ≤ R^2) (sq_nonneg _)).trans q
  exact ⟨f,hs,hf,(energy hr hn f hs hf h).trans (le_max_left ..),
    (action hr hn f hs hf h).trans (le_max_right ..)⟩

end QM.Dispersion
