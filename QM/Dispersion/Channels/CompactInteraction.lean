/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.Dispersion.Channels.InteractionVector
import QM.Dispersion.Channels.ResponseCore

/-!
# The interatomic multiplier on a fixed compact trial

At sufficiently large separation the entire support lies in the multipole
region and the interaction is uniformly O(R⁻³) there.
-/

namespace QM.Dispersion
open QM.Schrodinger QM.Schrodinger.HVZ QM.Schrodinger.Kato QuantumMechanics MeasureTheory SchwartzMap Filter Topology
open SpaceDHilbertSpace
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "S" => Space (2*3)
local notation "H" => SpaceDHilbertSpace (2*3)

private lemma local_mult {R : ℝ} (hr : 1 ≤ R) {n : E} (hn : ‖n‖=1) (x : S)
    {A : ℝ} (ha : ‖x‖ ≤ A) (hl : 4*A ≤ R) :
    R^3 * |interactionMultiplier R n x| ≤ 20*A^2 := by
  let a := pos 0 x
  let b := pos 1 x
  have ba : ‖a‖ ≤ A := (norm_pos_le ..).trans ha
  have bb : ‖b‖ ≤ A := (norm_pos_le ..).trans ha
  have hp := zero_lt_one.trans_le hr
  have err := neutralCoulomb_dipole_error hp hn a b (by linarith)
  change |interatomicCoulomb R n (a,b) - hydrogenDipole n a b / R^3| ≤ 8*(‖a‖+‖b‖)^3 / R^4 at err
  have d := (hydrogenDipole_bound hn a b).trans (mul_le_mul_of_nonneg_left (mul_le_mul ba bb (norm_nonneg _) ((norm_nonneg _).trans ba)) (by norm_num : (0:ℝ) ≤ 4))
  have delta := abs_sub_abs_le_abs_sub (interatomicCoulomb R n (a,b)) (hydrogenDipole n a b/R^3)
  rw [abs_div,abs_of_pos (pow_pos hp _)] at delta
  have cube := pow_le_pow_left₀ (add_nonneg (norm_nonneg a) (norm_nonneg b)) (add_le_add ba bb) 3
  have e := (mul_le_mul_of_nonneg_right err (pow_nonneg hp.le 3))
  have r : 8*(‖a‖+‖b‖)^3/R^4 * R^3 = 8*(‖a‖+‖b‖)^3/R := by field_simp
  rw [r] at e
  have sm : 8*(‖a‖+‖b‖)^3/R ≤ 16*A^2 := by
    apply (div_le_iff₀ hp).2
    nlinarith only [cube,mul_le_mul_of_nonneg_right hl (sq_nonneg A)]
  have t := mul_le_mul_of_nonneg_right delta (pow_nonneg hp.le 3)
  rw [sub_mul,div_mul_cancel₀ _ (pow_ne_zero _ hp.ne')] at t
  change _ * |interatomicCoulomb R n (a,b)| ≤ _
  nlinarith only [d,t,e,sm]

/-- The interaction is controlled by the squared support radius, also for
trials whose support grows with the separation. -/
theorem localized_interaction_bound {R A : ℝ} (hr : 1 ≤ R) (hR : 4*A ≤ R)
    {n : E} (hn : ‖n‖=1) (f : 𝓢(S,ℂ)) (supp : ∀ x, f x ≠ 0 → ‖x‖ ≤ A) :
    ∃ v : H, (⇑v =ᵐ[volume] fun x => (interactionMultiplier R n x : ℂ)*f x) ∧
      R^3*‖v‖ ≤ (20*A^2)*‖schwartzIncl volume f‖ := by
  let K := 20*A^2
  have hk : 0 ≤ K := by dsimp [K]; positivity
  have hp := zero_lt_one.trans_le hr
  let F (x : S) := (interactionMultiplier R n x : ℂ)*f x
  have bd (x : S) : ‖F x‖ ≤ (K/R^3)*‖f x‖ := by
    by_cases h : f x = 0
    · simp [F,h]
    have low := local_mult hr hn x (supp x h) hR
    have w : |interactionMultiplier R n x| ≤ K/R^3 := (le_div_iff₀ (pow_pos hp _)).2 (by linarith only [low])
    simpa only [F,norm_mul,Complex.norm_real,Real.norm_eq_abs] using mul_le_mul_of_nonneg_right w (norm_nonneg _)
  have ms : Measurable (interactionMultiplier R n) := by
    have p (i : Fin 2) : Measurable (pos i : S → E) := (posCLM i).continuous.measurable
    unfold interactionMultiplier interatomicCoulomb
    fun_prop
  have hf : MemLp F 2 volume := (f.memLp 2).of_le_mul (by exact (Complex.measurable_ofReal.comp ms).aestronglyMeasurable.mul f.continuous.aestronglyMeasurable)
    (Eventually.of_forall bd)
  let v := hf.toLp F
  refine ⟨v,hf.coeFn_toLp,?_⟩
  have hi := (integrable_norm_sq_schwartz f).const_mul ((K/R^3)^2)
  have sq : ‖v‖^2 ≤ (K/R^3)^2*‖schwartzIncl volume f‖^2 := by
    rw [norm_sq_eq_integral, norm_schwartzIncl_sq,← integral_const_mul]
    apply integral_mono_ae ((Lp.memLp v).integrable_norm_pow (by decide : (2:ℕ) ≠ 0)) hi
    filter_upwards [hf.coeFn_toLp] with x hx
    change ‖v x‖^2 ≤ _
    rw [show v x = F x from hx,← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (bd x) 2
  rw [← mul_pow] at sq
  have b := (sq_le_sq₀ (norm_nonneg v) (mul_nonneg (div_nonneg hk (pow_nonneg hp.le _)) (norm_nonneg _))).mp sq
  have e : R^3*((K/R^3)*‖schwartzIncl volume f‖) = K*‖schwartzIncl volume f‖ := by field_simp
  exact (mul_le_mul_of_nonneg_left b (pow_nonneg hp.le _)).trans_eq e

/-- Every fixed compact response trial has an L² interaction image whose
norm is O(R⁻³), uniformly over unit axes. -/
theorem compact_interaction_bound (f : 𝓢(S,ℂ)) (hc : HasCompactSupport (⇑f)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ R : ℝ in atTop, ∀ {n : E}, ‖n‖=1 →
      ∃ v : H, (⇑v =ᵐ[volume] fun x => (interactionMultiplier R n x : ℂ)*f x) ∧ R^3*‖v‖ ≤ B := by
  obtain ⟨A,hA⟩ := hc.isCompact.isBounded.subset_closedBall (0:S)
  let a := max 1 A
  let K := 20*a^2
  have hk : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨K*‖schwartzIncl volume f‖,mul_nonneg hk (norm_nonneg _),?_⟩
  filter_upwards [eventually_ge_atTop (max 1 (4*a))] with R hR
  intro n hn
  have hr := (le_max_left ..).trans hR
  apply localized_interaction_bound hr ((le_max_right ..).trans hR) hn f
  intro x hx
  exact (show ‖x‖ ≤ A by simpa using hA (subset_tsupport _ hx)).trans (le_max_right ..)

end QM.Dispersion
