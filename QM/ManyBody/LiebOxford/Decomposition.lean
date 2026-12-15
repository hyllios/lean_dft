/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.LiebOxford.Local

/-!
# Positive integral decompositions for the Lieb–Oxford inequality

Tonelli's theorem keeps the comparison valid for infinite pair energy.
-/

open Filter Set MeasureTheory Finset
open scoped Real ENNReal

namespace QM.ManyBody.LiebOxford
noncomputable section

variable {N : ℕ} {ρ : X → ℝ} {t : ℝ} {P : Measure (Fin N → X)} [IsProbabilityMeasure P]

theorem positive_scale : ∀ᵐ u ∂probes, 0 < u.1 :=
  Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)

theorem kernel_nonneg {u : Param} (ht : 0 < u.1) (x y : X) : 0 ≤ kernel u x y :=
  mul_nonneg (by positivity) (mul_nonneg (g_pos _ _ _).le (g_pos _ _ _).le)

private theorem convert_positive {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} (hn : 0 ≤ᵐ[μ] f) (hp : 0 < ∫ a, f a ∂μ) :
    ∫⁻ a, ENNReal.ofReal (f a) ∂μ = ENNReal.ofReal (∫ a, f a ∂μ) := by
  refine (ofReal_integral_eq_lintegral_ofReal ?_ hn).symm
  by_contra hi
  exact hp.ne' (integral_undef hi)

theorem resolve {x y : X} (h : x ≠ y) :
    ∫⁻ u, ENNReal.ofReal (kernel u x y) ∂probes = ENNReal.ofReal ‖x - y‖⁻¹ := by
  rw [probes, lintegral_prod _ (by unfold kernel g; fun_prop), ← coulomb h,
    ← convert_positive]
  · refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    refine convert_positive (.of_forall fun z => kernel_nonneg (u := (t, z)) ht _ _) ?_
    rw [overlap ht]
    positivity
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact integral_nonneg fun z => kernel_nonneg (u := (t, z)) ht _ _
  · rw [coulomb h]
    exact inv_pos.mpr (norm_sub_pos_iff.mpr h)

/-- The classical direct energy, counting ordered pairs. -/
def direct (ρ : X → ℝ) :=
  ∫⁻ p : X × X, ENNReal.ofReal (ρ p.1 * ρ p.2 * ‖p.1 - p.2‖⁻¹)
    ∂(volume.prod volume)

/-- The expected ordered pair cost. -/
def repulsion (P : Measure (Fin N → X)) :=
  ∫⁻ a, ∑ i, ∑ j ∈ univ.erase i, ENNReal.ofReal ‖a i - a j‖⁻¹ ∂P

private theorem off_diagonal : ∀ᵐ p : X × X ∂volume.prod volume, p.1 ≠ p.2 := by
  rw [Measure.ae_prod_iff_ae_ae (p := fun p : X × X => p.1 ≠ p.2)
      ((measurableSet_eq_fun measurable_fst measurable_snd).compl)]
  exact .of_forall fun x => by
    simp [ae_iff, eq_comm (a := x)]

theorem direct_decomposition (hn : ∀ x, 0 ≤ ρ x) (hi : Integrable ρ) (hm : Measurable ρ) :
    direct ρ = ∫⁻ u, ENNReal.ofReal (4 * u.1 ^ 3 * mean ρ u ^ 2) ∂probes := by
  let F (p : X × X) (u : Param) := ENNReal.ofReal (ρ p.1 * ρ p.2 * kernel u p.1 p.2)
  calc
    direct ρ = ∫⁻ p, ∫⁻ u, F p u ∂probes ∂volume.prod volume := by
      refine lintegral_congr_ae ?_
      filter_upwards [off_diagonal] with p hp
      dsimp only [F]
      simp_rw [ENNReal.ofReal_mul (mul_nonneg (hn _) (hn _))]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, resolve hp]
    _ = ∫⁻ u, ∫⁻ p, F p u ∂volume.prod volume ∂probes :=
      lintegral_lintegral_swap (f := F) (by unfold Function.uncurry F kernel g; fun_prop)
    _ = _ := by
      refine lintegral_congr_ae ?_
      filter_upwards [positive_scale] with u hu
      let f := fun x => g u.1 u.2 x * ρ x
      have hf : Integrable f := integrable_mean hi u
      have h₀ (x) : 0 ≤ f x := mul_nonneg (g_pos _ _ _).le (hn _)
      have he (p : X × X) : F p u = ENNReal.ofReal (4 * u.1 ^ 3 * (f p.1 * f p.2)) := by
        unfold F f kernel
        apply congrArg ENNReal.ofReal
        ring
      simp_rw [he]
      rw [← ofReal_integral_eq_lintegral_ofReal ((hf.mul_prod hf).const_mul _) <|
          .of_forall fun p => mul_nonneg (by positivity) (mul_nonneg (h₀ _) (h₀ _)),
        integral_const_mul, integral_prod_mul, sq]
      rfl

private theorem config {a : Fin N → X} (ha : Function.Injective a) :
    ∫⁻ u, ENNReal.ofReal (4 * u.1 ^ 3 * pairs u a) ∂probes =
      ∑ i, ∑ j ∈ univ.erase i, ENNReal.ofReal ‖a i - a j‖⁻¹ := by
  let F (i j : Fin N) (u : Param) := ENNReal.ofReal (kernel u (a i) (a j))
  have hm (i j) : Measurable (F i j) := by unfold F kernel g; fun_prop
  calc
    _ = ∫⁻ u, ∑ i, ∑ j ∈ univ.erase i, F i j u ∂probes := by
      refine lintegral_congr_ae ?_
      filter_upwards [positive_scale] with u hu
      simp only [pairs, mul_sum]
      change ENNReal.ofReal (∑ i, ∑ j ∈ univ.erase i, kernel u (a i) (a j)) = _
      rw [ENNReal.ofReal_sum_of_nonneg fun i _ =>
        sum_nonneg fun j _ => kernel_nonneg hu (a i) (a j)]
      refine sum_congr rfl fun i _ => ?_
      exact ENNReal.ofReal_sum_of_nonneg fun j _ => kernel_nonneg hu (a i) (a j)
    _ = _ := by
      rw [lintegral_finsetSum _ (fun i _ => by fun_prop)]
      refine sum_congr rfl fun i _ => ?_
      rw [lintegral_finsetSum _ (fun j _ => hm i j)]
      refine sum_congr rfl fun j hj => ?_
      exact resolve (ha.ne (mem_erase.mp hj).1.symm)

theorem repulsion_decomposition (hc : ∀ᵐ a ∂P, Function.Injective a) :
    repulsion P =
      ∫⁻ u, ENNReal.ofReal (4 * u.1 ^ 3 * ∫ a, pairs u a ∂P) ∂probes := by
  let F (a : Fin N → X) (u : Param) := ENNReal.ofReal (4 * u.1 ^ 3 * pairs u a)
  calc
    repulsion P = ∫⁻ a, ∫⁻ u, F a u ∂probes ∂P := by
      refine lintegral_congr_ae ?_
      filter_upwards [hc] with a ha using (config ha).symm
    _ = ∫⁻ u, ∫⁻ a, F a u ∂P ∂probes :=
      lintegral_lintegral_swap (f := F) (by unfold Function.uncurry F pairs g; fun_prop)
    _ = _ := by
      refine lintegral_congr_ae ?_
      filter_upwards [positive_scale] with u hu
      unfold F
      rw [← ofReal_integral_eq_lintegral_ofReal ((integrable_pairs P u).const_mul _) <|
          .of_forall fun a => mul_nonneg (by positivity) (pairs_nonneg _ _),
        integral_const_mul]

private theorem loss_at_point (x : X) {a : ℝ} (ha : 0 ≤ a) :
    ∫⁻ u, ENNReal.ofReal (4 * u.1 ^ 3 * (g u.1 u.2 x * bound u.1 a)) ∂probes =
      ENNReal.ofReal (9 * a ^ (4 / 3 : ℝ)) := by
  have hm : Measurable fun u : Param => bound u.1 a :=
    measurable_bound measurable_fst measurable_const
  rw [probes, lintegral_prod _ (by unfold g; fun_prop)]
  have he : 9 * a ^ (4 / 3 : ℝ) = ∫ t : ℝ in Ioi 0, 4 * bound t a := by
    rw [integral_const_mul, (scales ha).2]
    ring
  rw [he, ofReal_integral_eq_lintegral_ofReal ((scales ha).1.const_mul 4)]
  · refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hu : 0 < t := ht
    have hi : Integrable fun z => g t z x := by
      by_contra hn
      have hh := mass hu x
      rw [integral_undef hn] at hh
      exact (by positivity : 0 < 1 / t ^ 3).ne hh
    rw [← ofReal_integral_eq_lintegral_ofReal ((hi.mul_const _).const_mul _) <|
          .of_forall fun z => mul_nonneg (by positivity)
            (mul_nonneg (g_pos _ _ _).le (bound_nonneg hu ha)),
        integral_const_mul, integral_mul_const, mass hu]
    apply congrArg ENNReal.ofReal
    field_simp
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (by norm_num) (bound_nonneg ht ha)

theorem loss_decomposition (hn : ∀ x, 0 ≤ ρ x) (hi : Integrable ρ) (hm : Measurable ρ)
    (hr : Integrable fun x => ρ x ^ (4 / 3 : ℝ)) :
    ∫⁻ u, ENNReal.ofReal (4 * u.1 ^ 3 * loss ρ u) ∂probes =
      ENNReal.ofReal (9 * ∫ x, ρ x ^ (4 / 3 : ℝ)) := by
  let F (u : Param) (x : X) := ENNReal.ofReal (4 * u.1 ^ 3 * (g u.1 u.2 x * bound u.1 (ρ x)))
  have hb : Measurable fun p : Param × X => bound p.1.1 (ρ p.2) :=
    measurable_bound (by fun_prop) (by fun_prop)
  calc
    _ = ∫⁻ u, ∫⁻ x, F u x ∂volume ∂probes := by
      refine lintegral_congr_ae ?_
      filter_upwards [positive_scale] with u hu
      unfold F loss
      rw [← ofReal_integral_eq_lintegral_ofReal ((integrable_loss hu hn hi hm u.2).const_mul _)
        (.of_forall fun x => mul_nonneg (by positivity)
          (mul_nonneg (g_pos _ _ _).le (bound_nonneg hu (hn _)))), integral_const_mul]
    _ = ∫⁻ x, ∫⁻ u, F u x ∂probes :=
      lintegral_lintegral_swap (f := F) (by unfold Function.uncurry F g; fun_prop)
    _ = _ := by
      rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hr.const_mul 9) <|
        .of_forall fun x => mul_nonneg (by norm_num) (Real.rpow_nonneg (hn _) _)]
      exact lintegral_congr_ae (.of_forall fun x => loss_at_point x (hn x))

end
end QM.ManyBody.LiebOxford
