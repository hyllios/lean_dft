/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.Dispersion.Channels.ResponseTrial
import QM.Dispersion.Channels.MolecularChannelGap

/-!
# The localized neutral product in atomic coordinates

The molecular IMS factor for the assignment of the second electron to the
second nucleus tends strongly to the identity on the translated product.
-/

namespace QM.Dispersion
open QM.Schrodinger QM.Schrodinger.Kato QM.Schrodinger.HVZ QuantumMechanics
open MeasureTheory SpaceDHilbertSpace Filter Topology
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "S" => Space (2*3)
local notation "H" => SpaceDHilbertSpace (2*3)

noncomputable def neutralWindow (z : E) (x : S) : ℝ :=
  partJ (‖z‖/4) {1} (x + posAdj 1 z)

lemma neutralWindow_abs (z : E) (x : S) : |neutralWindow z x| ≤ 1 := by
  simp only [neutralWindow,partJ,Fin.prod_univ_two,partFactor,Finset.mem_singleton,
    Fin.zero_ne_one,ite_false,ite_true,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (abs_profA_le_one _)).trans (abs_profB_le_one _)

lemma neutralWindow_continuous (z : E) : Continuous (neutralWindow z) :=
  (hasTemperateGrowth_partJ _ _).1.continuous.comp (continuous_id.add continuous_const)

lemma neutralWindow_eventually {n : E} (hn : ‖n‖=1) (x : S) :
    ∀ᶠ R : ℝ in atTop, neutralWindow (R • n) x = 1 := by
  filter_upwards [eventually_gt_atTop (4*(‖pos (0 : Fin 2) x‖+‖pos (1 : Fin 2) x‖+1))] with R hR
  have hp := norm_nonneg (pos (0 : Fin 2) x)
  have hq := norm_nonneg (pos (1 : Fin 2) x)
  have hr : 0 < R := by linarith
  have hz : ‖R • n‖ = R := by simp [norm_smul,hn,abs_of_pos hr]
  have sep : R ≤ ‖pos (1 : Fin 2) x + R • n‖ + ‖pos (1 : Fin 2) x‖ := by
    simpa [hz] using norm_sub_le (pos (1 : Fin 2) x + R • n) (pos (1 : Fin 2) x)
  let L := R/4
  have hL : 0 < L := by dsimp [L]; positivity
  have l : ‖pos (0 : Fin 2) x‖/L ≤ 1 := (div_le_one hL).mpr (by dsimp [L]; linarith)
  have r : 2 ≤ ‖pos (1 : Fin 2) x + R • n‖/L := (le_div_iff₀ hL).mpr (by dsimp [L]; linarith)
  have l' : L⁻¹^2*‖pos (0 : Fin 2) x‖^2 ≤ 1 := by
    simpa [div_eq_inv_mul,mul_pow] using pow_le_pow_left₀ (by positivity : 0 ≤ ‖pos (0 : Fin 2) x‖/L) l 2
  have r' : 2 ≤ L⁻¹^2*‖pos (1 : Fin 2) x + R • n‖^2 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) r 2
    rw [div_eq_inv_mul,mul_pow] at hh
    linarith
  simp only [neutralWindow,hz,partJ,Fin.prod_univ_two,partFactor,Finset.mem_singleton,
    Fin.zero_ne_one,ite_false,ite_true,radSq,pos_add,pos_posAdj,add_zero]
  rw [profA,angle,Real.smoothTransition.zero_of_nonpos (by linarith only [l'] : L⁻¹^2*‖pos 0 x‖^2-1 ≤ 0),
    mul_zero,Real.cos_zero,one_mul,profB,angle,Real.smoothTransition.one_of_one_le (by linarith only [r'] : 1 ≤ L⁻¹^2*‖pos 1 x + R • n‖^2-1),mul_one,Real.sin_pi_div_two]

private lemma window_mem (z : E) : MemLp (fun x => (neutralWindow z x : ℂ)) ⊤ volume := by
  apply memLp_top_of_bound (Complex.continuous_ofReal.comp (neutralWindow_continuous z)).aestronglyMeasurable 1
  exact ae_of_all _ fun x => by simpa using neutralWindow_abs z x

/-- Localized neutral product in coordinates relative to the assigned nuclei. -/
noncomputable def localizedGround (z : E) : H := boundedMultiplier (window_mem z) continuumGround

lemma localizedGround_ae (z : E) :
    ⇑(localizedGround z) =ᵐ[volume] fun x => (neutralWindow z x : ℂ)*continuumGround x :=
  boundedMultiplier_ae _ _

-- Dominated convergence combines six-dimensional L² representatives with a moving IMS factor.
set_option maxHeartbeats 600000 in
theorem tendsto_localizedGround {n : E} (hn : ‖n‖=1) :
    Tendsto (fun R : ℝ => localizedGround (R • n)) atTop (𝓝 continuumGround) := by
  let F (R : ℝ) (x : S) := (neutralWindow (R • n) x - 1)^2 * ‖continuumGround x‖^2
  have eq (R : ℝ) : ‖localizedGround (R • n)-continuumGround‖^2 = ∫ x, F R x := by
    rw [norm_sq_eq_integral]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (localizedGround (R • n)) continuumGround,localizedGround_ae (R • n)] with x he hw
    rw [he,Pi.sub_apply,hw,← sub_one_mul,norm_mul,mul_pow]
    rw [show (↑(neutralWindow (R • n) x) - 1 : ℂ) = ((neutralWindow (R • n) x-1 : ℝ):ℂ) by push_cast; rfl,
      Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have hm (R : ℝ) : AEStronglyMeasurable (F R) volume :=
    (((neutralWindow_continuous (R • n)).sub (continuous_const (y := (1:ℝ)))).pow 2).aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable continuumGround).norm.pow 2)
  have bd (R : ℝ) (x : S) : ‖F R x‖ ≤ 4*‖continuumGround x‖^2 := by
    dsimp only [F]
    rw [Real.norm_of_nonneg (by positivity)]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    obtain ⟨hl,hu⟩ := abs_le.mp (neutralWindow_abs (R • n) x)
    nlinarith only [mul_nonneg (by linarith : 0 ≤ 1+neutralWindow (R • n) x) (by linarith : 0 ≤ 3-neutralWindow (R • n) x)]
  have bi : Integrable (fun x => 4*‖continuumGround x‖^2) :=
    ((Lp.memLp continuumGround).integrable_norm_pow (by decide : (2:ℕ) ≠ 0)).const_mul 4
  have lim (x : S) : Tendsto (fun R => F R x) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' ((neutralWindow_eventually hn x).mono fun R hr => by simp [F,hr])
  have h := tendsto_integral_filter_of_dominated_convergence (μ := (volume : Measure S)) (l := (atTop : Filter ℝ))
    (F := F) (f := fun _ => (0:ℝ)) (fun x => 4*‖continuumGround x‖^2)
    (.of_forall hm) (.of_forall fun R => ae_of_all _ (bd R)) bi (ae_of_all _ lim)
  simp only [integral_zero,← eq] at h
  have root := (Real.continuous_sqrt.tendsto 0).comp h
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Function.comp_def,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using root

end QM.Dispersion
