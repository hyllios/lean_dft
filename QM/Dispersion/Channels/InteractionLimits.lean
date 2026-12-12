/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.Dispersion.Channels.CompactInteraction

/-!
# Strong and diagonal limits of the physical interaction

The squared estimates give strong convergence on the ground vector and
vanishing on compactly supported response trials. These limits can be
combined with the quadratic expansion of the molecular energy.
-/

namespace QM.Dispersion
open QM.Schrodinger QM.Schrodinger.HVZ QuantumMechanics MeasureTheory SpaceDHilbertSpace SchwartzMap Filter Topology
open scoped InnerProductSpace
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "S" => Space (2*3)
local notation "H" => SpaceDHilbertSpace (2*3)

/-- The L² realization of multiplication whenever its image is square integrable. -/
noncomputable def interactionImage (R : ℝ) (n : E) (u : H) : H := by
  classical
  exact if h : ∃ v : H, ⇑v =ᵐ[volume] fun x => (interactionMultiplier R n x : ℂ)*u x then h.choose else 0

theorem interactionImage_eq {R : ℝ} {n : E} {u v : H}
    (h : ⇑v =ᵐ[volume] fun x => (interactionMultiplier R n x : ℂ)*u x) :
    interactionImage R n u = v := by
  have ex : ∃ t : H, ⇑t =ᵐ[volume] fun x => (interactionMultiplier R n x : ℂ)*u x := ⟨v,h⟩
  rw [interactionImage,dite_eq_left ex]
  exact Lp.ext (ex.choose_spec.trans h.symm)

theorem interactionImage_ground {R : ℝ} (hr : 1 ≤ R) (n : E) :
    interactionImage R n continuumGround = groundInteraction hr n := interactionImage_eq (groundInteraction_ae hr n)

private lemma trial_images (f : 𝓢(S,ℂ)) (hc : HasCompactSupport (⇑f)) (n : E) (hn : ‖n‖=1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ R : ℝ in atTop,
      let v := interactionImage R n (schwartzIncl volume f)
      (⇑v =ᵐ[volume] fun x => (interactionMultiplier R n x : ℂ)*schwartzIncl volume f x) ∧ R^3*‖v‖ ≤ B := by
  obtain ⟨B,hB,h⟩ := compact_interaction_bound f hc
  refine ⟨B,hB,?_⟩
  filter_upwards [h] with R hr
  obtain ⟨v,hv,b⟩ := hr hn
  have eq : ⇑v =ᵐ[volume] fun x => (interactionMultiplier R n x : ℂ)*schwartzIncl volume f x :=
    hv.trans ((schwartzIncl_coe_ae f).mono fun x hx => congrArg (fun t => (interactionMultiplier R n x:ℂ)*t) hx.symm)
  simp only [interactionImage_eq eq]
  exact ⟨eq,b⟩

theorem eventually_interactionImage_trial (f : 𝓢(S,ℂ)) (hc : HasCompactSupport (⇑f)) {n : E} (hn : ‖n‖=1) :
    ∀ᶠ R : ℝ in atTop, ⇑(interactionImage R n (schwartzIncl volume f)) =ᵐ[volume]
      fun x => (interactionMultiplier R n x : ℂ)*schwartzIncl volume f x := by
  obtain ⟨_,_,h⟩ := trial_images f hc n hn
  exact h.mono fun _ hi => hi.1

theorem tendsto_interactionImage_trial (f : 𝓢(S,ℂ)) (hc : HasCompactSupport (⇑f)) {n : E} (hn : ‖n‖=1) :
    Tendsto (fun R : ℝ => interactionImage R n (schwartzIncl volume f)) atTop (𝓝 0) := by
  obtain ⟨B,_,h⟩ := trial_images f hc n hn
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    _ ((tendsto_pow_atTop (by decide : 3 ≠ 0)).const_div_atTop B)
  filter_upwards [h,eventually_gt_atTop (0:ℝ)] with R hr hR
  exact (le_div_iff₀ (pow_pos hR _)).2 ((mul_comm ..).le.trans hr.2)

theorem tendsto_scaled_groundInteraction {n : E} (hn : ‖n‖=1) :
    Tendsto (fun R : ℝ => ((R^3:ℝ):ℂ) • interactionImage R n continuumGround) atTop (𝓝 (continuumSource hn)) := by
  obtain ⟨C,hC,h⟩ := continuum_dipole_residual
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ (tendsto_id.const_div_atTop (Real.sqrt C))
  filter_upwards [eventually_ge_atTop (1:ℝ)] with R hr
  rw [interactionImage_ground hr]
  have b := h hr hn
  have pos := zero_lt_one.trans_le hr
  apply (le_div_iff₀ pos).mpr
  apply (sq_le_sq₀ (mul_nonneg (norm_nonneg _) pos.le) (Real.sqrt_nonneg C)).mp
  rw [Real.sq_sqrt hC,mul_pow,mul_comm]
  exact b

theorem tendsto_scaled_direct {n : E} (hn : ‖n‖=1) :
    Tendsto (fun R : ℝ => (R^6:ℝ)*(inner ℂ continuumGround (interactionImage R n continuumGround)).re) atTop (𝓝 0) := by
  obtain ⟨C,_,h⟩ := continuum_direct_estimate
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ ((tendsto_pow_atTop (by decide : 2 ≠ 0)).const_div_atTop C)
  filter_upwards [eventually_ge_atTop (1:ℝ)] with R hr
  have pos := zero_lt_one.trans_le hr
  rw [interactionImage_ground hr,norm_mul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg pos.le _)]
  apply (le_div_iff₀ (pow_pos pos _)).mpr
  let t := inner ℂ continuumGround (groundInteraction hr n)
  change R^6*‖t.re‖*R^2 ≤ C
  have he : R^6*‖t.re‖*R^2 = R^8*|t.re| := by rw [Real.norm_eq_abs]; ring
  rw [he]
  exact (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm t) (pow_nonneg pos.le _)).trans (h hr hn)

end QM.Dispersion
