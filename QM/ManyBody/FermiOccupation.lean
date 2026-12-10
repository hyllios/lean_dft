/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
module

public import QM.ManyBody.YukawaShell
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Integrability of the static Fermi occupation quotient

## Main results

* `integral_fermiOccupationQuotient_cylindrical` retains the transverse angle in the
  occupation integral for arbitrary bounded continuous tests in an axial frame.
* `integral_fermiOccupationQuotient_axial_shells` identifies the axial marginal.
* `integral_fermiOccupationQuotient_eq` gives the total mass.
* `integrable_yukawaVertex` and `integral_yukawaVertex_le` give absolute convergence
  and a uniform bound below the Fermi diameter.
-/

@[expose] public section

open MeasureTheory Set Real Metric
open scoped ENNReal

namespace QM.ManyBody

private abbrev axial := Space.slice (0 : Fin 3)

private noncomputable def disk (u : ℝ) : Set (Space 2) := {y | u^2 + ‖y‖^2 < 1}

private theorem disk_measurable (u : ℝ) : MeasurableSet (disk u) :=
  measurableSet_lt (by fun_prop) measurable_const

private noncomputable def area (u : ℝ) := max (π * (1-u^2)) 0

private theorem disk_area (u : ℝ) : volume.real (disk u) = area u := by
  have h := Sphere3.slab_section_volume 1 u
  simp only [one_pow] at h
  exact (congrArg ENNReal.toReal h).trans ENNReal.toReal_ofReal'

private theorem disk_integrable (u : ℝ) : Integrable ((disk u).indicator (fun _ => (1 : ℝ))) := by
  apply (integrable_indicator_iff (disk_measurable u)).2
  refine integrableOn_const ?_
  change volume {y : Space 2 | u^2 + ‖y‖^2 < 1} ≠ ⊤
  rw [← one_pow 2, Sphere3.slab_section_volume]
  exact ENNReal.ofReal_ne_top

private noncomputable def sliceWeight (q z : ℝ) (y : Space 2) : ℝ :=
  ((disk (z-q/2)).indicator (fun _ => 1) y -
    (disk (z+q/2)).indicator (fun _ => 1) y) / (2*z*q)

private theorem slice_integrable (q z : ℝ) : Integrable (sliceWeight q z) :=
  ((disk_integrable _).sub (disk_integrable _)).div_const _

private theorem slice_integral (q z : ℝ) :
    ∫ y, sliceWeight q z y = (area (z-q/2) - area (z+q/2)) / (2*z*q) := by
  unfold sliceWeight
  rw [integral_div, integral_sub (disk_integrable _) (disk_integrable _)]
  simp [integral_indicator_const, disk_measurable, disk_area]

private theorem occupation_slice (q z : ℝ) (y : Space 2) :
    fermiOccupationQuotient (q • Space.basis (0 : Fin 3)) (axial.symm (z,y)) =
      sliceWeight q z y := by
  let k := axial.symm (z,y)
  let e := Space.basis (0 : Fin 3)
  have he : ‖e‖ = 1 := Space.basis.norm_eq_one _
  have hk : ‖k‖^2 = z^2 + ‖y‖^2 := by
    simp [k, axial, Space.norm_slice_symm_eq, Real.sq_sqrt (by positivity : 0 ≤ z^2+‖y‖^2)]
  have hi : inner ℝ k e = z := by rw [real_inner_comm]; simp [e,k,axial, Space.basis_inner]
  have hnorm (c : ℝ) : ‖k + c • e‖^2 = (z+c)^2+‖y‖^2 := by
    rw [norm_add_sq_real, norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs,
      real_inner_smul_right, hi, hk]
    ring
  have hm (c : ℝ) : ‖k + c • e‖ < 1 ↔ y ∈ disk (z+c) := by
    change _ ↔ (z+c)^2+‖y‖^2 < 1
    rw [← hnorm]; constructor <;> intro h <;> nlinarith [norm_nonneg (k+c • e)]
  change ((if ‖k - (1/2 : ℝ) • (q • e)‖ < 1 then 1 else 0) -
    (if ‖k + (1/2 : ℝ) • (q • e)‖ < 1 then 1 else 0)) / (2 * inner ℝ k (q • e)) = _
  rw [smul_smul, sub_eq_add_neg k, ← neg_smul, show (1 / 2 : ℝ)*q = q/2 by ring,
    real_inner_smul_right, hi]
  classical
  have h₁ := hm (-(q/2))
  have h₂ := hm (q/2)
  by_cases m : y ∈ disk (z + -(q/2)) <;> by_cases n : y ∈ disk (z + q/2)
  all_goals
    simp only [sliceWeight, sub_eq_add_neg z, Set.indicator, mul_assoc,
      mul_comm q z, h₁, h₂, m, n]

/-- Measurability of the occupation quotient, with its zero-plane convention. -/
theorem measurable_fermiOccupationQuotient (Q : Space 3) :
    Measurable (fermiOccupationQuotient Q) := by
  unfold fermiOccupationQuotient
  apply Measurable.div
  · apply Measurable.sub <;> apply Measurable.ite (measurableSet_lt (by fun_prop) measurable_const)
      measurable_const measurable_const
  · fun_prop

private theorem area_quotient_integrable (q : ℝ) :
    Integrable (fun z : ℝ => (area (z-q/2)-area (z+q/2))/(2*z*q)) := by
  let L := 1 + |q/2|
  have h : IntegrableOn (fun _ : ℝ => π) (Icc (-L) L) := continuous_const.integrableOn_Icc
  apply (h.integrable_indicator measurableSet_Icc).mono'
  · apply Measurable.aestronglyMeasurable
    unfold area; fun_prop
  filter_upwards with z
  have hb : |area (z-q/2)-area (z+q/2)| ≤ π*|2*z*q| := by
    calc
      _ ≤ |π*(1-(z-q/2)^2) - π*(1-(z+q/2)^2)| := abs_max_sub_max_le_abs _ _ _
      _ = _ := by rw [show π*(1-(z-q/2)^2) - π*(1-(z+q/2)^2) = π*(2*z*q) by ring,
                    abs_mul, abs_of_pos pi_pos]
  rw [Real.norm_eq_abs, abs_div]
  by_cases hz : z ∈ Icc (-L) L
  · rw [indicator_of_mem hz]
    exact div_le_of_le_mul₀ (abs_nonneg _) pi_pos.le hb
  · rw [indicator_of_notMem hz]
    have hq := abs_le.mp (le_refl |q/2|)
    have hout : z < -L ∨ L < z := by contrapose! hz; exact hz
    have hu (x : ℝ) (hx : x ≤ -1 ∨ 1 ≤ x) : area x = 0 := by
      unfold area
      apply max_eq_right
      apply mul_nonpos_of_nonneg_of_nonpos pi_pos.le
      rcases hx with hx | hx <;> nlinarith [sq_nonneg (x+1), sq_nonneg (x-1)]
    have hm : z-q/2 ≤ -1 ∨ 1 ≤ z-q/2 := by
      rcases hout with h | h <;> dsimp [L] at h
      · left; linarith [hq.1]
      · right; linarith [hq.2]
    have hp : z+q/2 ≤ -1 ∨ 1 ≤ z+q/2 := by
      rcases hout with h | h <;> dsimp [L] at h
      · left; linarith [hq.2]
      · right; linarith [hq.1]
    simp [hu _ hm, hu _ hp]

private theorem axial_integrable (q : ℝ) :
    Integrable (fermiOccupationQuotient (q • Space.basis (0 : Fin 3))) := by
  let Q := q • Space.basis (0 : Fin 3)
  let f (p : ℝ × Space 2) := fermiOccupationQuotient Q (axial.symm p)
  have he (z : ℝ) (y : Space 2) : f (z,y) = sliceWeight q z y := occupation_slice q z y
  have hm := (measurable_fermiOccupationQuotient Q).comp axial.symm.continuous.measurable
  have hf : Integrable f (volume.prod volume) := by
    apply (integrable_prod_iff (f := f) hm.aestronglyMeasurable).2
    constructor
    · exact ae_of_all _ fun z => by simp_rw [he]; exact slice_integrable _ _
    · have hnorm (z : ℝ) (y : Space 2) : ‖f (z,y)‖ = sliceWeight q z y :=
        (abs_of_nonneg (fermiOccupationQuotient_nonneg _ _)).trans (he z y)
      simp_rw [hnorm, slice_integral]
      exact area_quotient_integrable q
  rw [← Measure.volume_eq_prod] at hf
  exact ((Sphere3.slice_measurePreserving (0 : Fin 3)).symm
    axial.toHomeomorph.toMeasurableEquiv).integrable_comp_emb
      (Space.slice_symm_measurableEmbedding _) |>.mp hf

/-- The static occupation quotient is integrable over three-dimensional momentum space. -/
theorem integrable_fermiOccupationQuotient (Q : Space 3) :
    Integrable (fermiOccupationQuotient Q) := by
  let w := ‖Q‖ • Space.basis (0 : Fin 3)
  let U := Submodule.reflection (ℝ ∙ (Q - w))ᗮ
  have he : U Q = w := Submodule.reflection_sub (by simp [w, norm_smul])
  have hf : Integrable ((fermiOccupationQuotient w) ∘ U) :=
    U.measurePreserving.integrable_comp_of_integrable (axial_integrable _)
  convert hf using 1
  funext k
  unfold Function.comp fermiOccupationQuotient
  rw [← he, ← U.map_smul, ← U.map_sub, ← U.map_add, U.norm_map, U.norm_map, U.inner_map_map]

/-- The axial marginal of the occupation measure, tested against a bounded
continuous function of the coordinate along the momentum axis. -/
theorem integral_fermiOccupationQuotient_axial {Q : Space 3} (hQ : Q ≠ 0)
    (g : BoundedContinuousFunction ℝ ℝ) :
    (∫ k, fermiOccupationQuotient Q k * g (inner ℝ k Q / ‖Q‖)) =
      ∫ z : ℝ, ((max (π*(1-(z-‖Q‖/2)^2)) 0 - max (π*(1-(z+‖Q‖/2)^2)) 0) /
        (2*z*‖Q‖)) * g z := by
  let q := ‖Q‖
  let w := q • Space.basis (0 : Fin 3)
  let U := Submodule.reflection (ℝ ∙ (Q - w))ᗮ
  have he : U Q = w := Submodule.reflection_sub (by simp [w, q, norm_smul])
  let f (k : Space 3) := fermiOccupationQuotient w k * g (k 0)
  have hc (k : Space 3) : f (U k) = fermiOccupationQuotient Q k * g (inner ℝ k Q / ‖Q‖) := by
    have hu : fermiOccupationQuotient w (U k) = fermiOccupationQuotient Q k := by
      unfold fermiOccupationQuotient
      rw [← he, ← U.map_smul, ← U.map_sub, ← U.map_add, U.norm_map, U.norm_map, U.inner_map_map]
    have hi := U.inner_map_map k Q
    rw [he, real_inner_comm w (U k)] at hi
    simp only [w, real_inner_smul_left, Space.basis_inner] at hi
    unfold f
    rw [hu, ← hi]
    congr 2
    field_simp [q, norm_ne_zero_iff.mpr hQ]
    rfl
  have hi : Integrable f := by
    refine (integrable_fermiOccupationQuotient w).mul_bdd ?_ (c := ‖g‖) ?_
    · exact (g.continuous.comp (by fun_prop)).aestronglyMeasurable
    · exact ae_of_all _ fun k => g.norm_coe_le_norm _
  have hp := (Sphere3.slice_measurePreserving (0 : Fin 3)).symm axial.toHomeomorph.toMeasurableEquiv
  have hprod := hp.integrable_comp_of_integrable hi
  rw [Measure.volume_eq_prod] at hprod
  simp_rw [← hc]
  rw [U.measurePreserving.integral_comp U.toMeasurableEquiv.measurableEmbedding,
    ← hp.integral_comp (Space.slice_symm_measurableEmbedding _) f, Measure.volume_eq_prod]
  change (∫ p, (f ∘ axial.symm) p ∂volume.prod volume) = _
  rw [integral_prod (f ∘ axial.symm) hprod]
  apply integral_congr_ae
  filter_upwards with z
  change (∫ y : Space 2, fermiOccupationQuotient w (axial.symm (z,y)) *
    g (axial.symm (z,y) 0)) = _
  simp only [axial, Space.slice_symm_apply_self]
  simp_rw [show ∀ y : Space 2, fermiOccupationQuotient w ((Space.slice 0).symm (z,y)) =
    sliceWeight q z y from occupation_slice q z]
  rw [integral_mul_const, slice_integral]
  rfl

private theorem halfLine_sub {b a : ℝ} (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ v in Ioo 0 b, f v) - (∫ v in Ioo 0 a, f v) =
      ∫ v in a..b, (Ioi 0).indicator f v := by
  let G := (Ioi (0 : ℝ)).indicator f
  have hi (x y : ℝ) : IntervalIntegrable G volume x y :=
    ⟨((hf.intervalIntegrable x y).1.indicator measurableSet_Ioi),
      ((hf.intervalIntegrable x y).2.indicator measurableSet_Ioi)⟩
  have h (x : ℝ) : (∫ v in (0:ℝ)..x, G v) = ∫ v in Ioo 0 x, f v := by
    rcases le_total 0 x with hx | hx
    · rw [intervalIntegral.integral_of_le hx, ← integral_Ioc_eq_integral_Ioo]
      unfold G
      rw [setIntegral_indicator measurableSet_Ioi, Ioc_inter_Ioi, sup_idem]
    · rw [Ioo_eq_empty_of_le hx, setIntegral_empty, intervalIntegral.integral_of_ge hx]
      unfold G
      rw [setIntegral_indicator measurableSet_Ioi, Ioc_inter_Ioi, sup_eq_right.mpr hx,
        Ioc_self, setIntegral_empty, neg_zero]
  rw [← h, ← h]
  linarith [intervalIntegral.integral_add_adjacent_intervals (hi 0 a) (hi a b)]

private theorem polar_disk_ray (u : ℝ) (n : sphere (0 : Space 2) 1) (g : Space 2 → ℝ) :
    (∫ r in Ioi (0:ℝ), r * ((disk u).indicator g (r • n.val))) =
      (1/2 : ℝ) * ∫ v in Ioo 0 (1-u^2), g (sqrt v • n.val) := by
  let f (v : ℝ) := (Iio (1-u^2)).indicator (fun v => g (sqrt v • n.val)) v
  have h := integral_comp_rpow_Ioi_of_pos (g := f) (by norm_num : (0:ℝ) < 2)
  simp only [show (2:ℝ)-1 = 1 by norm_num, Real.rpow_one, Real.rpow_two, smul_eq_mul] at h
  have he (r : ℝ) (hr : r ∈ Ioi (0:ℝ)) :
      (2*r) * f (r^2) = 2 * (r * (disk u).indicator g (r • n.val)) := by
    have hr' : 0 < r := hr
    have hm : r • n.val ∈ disk u ↔ r^2 ∈ Iio (1-u^2) := by
      change u^2 + ‖r • n.val‖^2 < 1 ↔ r^2 < 1-u^2
      simp only [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs, sq_abs]
      constructor <;> intro H <;> linarith
    by_cases H : r^2 ∈ Iio (1-u^2)
    · simp [f, H, hm.mpr H, Real.sqrt_sq hr'.le, mul_assoc]
    · simp [f, H, hm.not.mpr H]
  rw [setIntegral_congr_fun measurableSet_Ioi he, integral_const_mul] at h
  unfold f at h
  rw [setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio] at h
  linarith

private theorem weighted_slice {q z : ℝ} (hz : q * z ≠ 0) (g : Space 2 → ℝ)
    (hg : Continuous g) (M : ℝ) (hb : ∀ y, ‖g y‖ ≤ M) :
    (∫ y, sliceWeight q z y * g y) = (1/2 : ℝ) *
      ∫ n : sphere (0 : Space 2) 1, (∫ t in (0:ℝ)..1,
        (Ioi 0).indicator (fun v => g (sqrt v • n.val))
          (1-t*(1-t)*q^2-(z-(t-1/2)*q)^2)) ∂(volume : Measure (Space 2)).toSphere := by
  have hi := (slice_integrable q z).mul_bdd hg.aestronglyMeasurable (ae_of_all _ hb)
  rw [Space.integral_volume_eq_spherical_integral _ hi, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with n
  let A (u r : ℝ) := r * (disk u).indicator g (r • n.val)
  have hA (u : ℝ) : IntegrableOn (A u) (Ioi 0) := by
    have hc : Continuous (fun r : ℝ => r*g (r • n.val)) :=
      continuous_id.mul (hg.comp (continuous_id.smul continuous_const))
    let S := {r : ℝ | r • n.val ∈ disk u}
    have hm : MeasurableSet S := (disk_measurable u).preimage (continuous_id.smul
      (continuous_const (y := n.val))).measurable
    have hsub : S ⊆ Icc (-1) 1 := by
      intro r hr
      change u^2+‖r • n.val‖^2 < 1 at hr
      simp only [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs, sq_abs] at hr
      constructor <;> nlinarith [sq_nonneg u, sq_nonneg (r-1), sq_nonneg (r+1)]
    have hi' := (hc.integrableOn_Icc (μ := volume).mono_set hsub).integrable_indicator hm
    convert hi'.integrableOn (s := Ioi 0) using 1
    funext r
    by_cases h : r ∈ S
    · simp [A, indicator_of_mem h, indicator_of_mem (show r • n.val ∈ disk u from h)]
    · simp [A, indicator_of_notMem h, indicator_of_notMem (show r • n.val ∉ disk u from h)]
  have he (r : ℝ) : r * (sliceWeight q z (r • n.val) * g (r • n.val)) =
      (A (z-q/2) r - A (z+q/2) r)/(2*q*z) := by
    classical
    unfold A sliceWeight
    by_cases hm : r • n.val ∈ disk (z-q/2) <;> by_cases hp : r • n.val ∈ disk (z+q/2) <;>
      simp only [Set.indicator, hm, hp, ite_true, ite_false] <;> ring
  simp only [Nat.reduceSub, pow_one, smul_eq_mul]
  rw [integral_subtype_comap measurableSet_Ioi
    (fun r : ℝ => r * (sliceWeight q z (r • n.val) * g (r • n.val)))]
  simp_rw [he]
  rw [integral_div, integral_sub (hA _) (hA _)]
  unfold A
  rw [polar_disk_ray, polar_disk_ray, ← mul_sub, halfLine_sub (fun v => g (sqrt v • n.val))
    (hg.comp (Real.continuous_sqrt.smul continuous_const)), mul_div_assoc, yukawa_axial_slice _ hz]

/-- With momentum along the first coordinate, arbitrary bounded continuous
tests admit a cylindrical shell average retaining the transverse angle. -/
theorem integral_fermiOccupationQuotient_cylindrical {q : ℝ} (hq : q ≠ 0)
    (g : BoundedContinuousFunction (Space 3) ℝ) :
    (∫ k, fermiOccupationQuotient (q • Space.basis (0 : Fin 3)) k * g k) =
      (1/2 : ℝ) * ∫ z : ℝ, ∫ n : sphere (0 : Space 2) 1, (∫ t in (0:ℝ)..1,
        (Ioi 0).indicator (fun v => g ((Space.slice (0 : Fin 3)).symm (z, sqrt v • n.val)))
          (1-t*(1-t)*q^2-(z-(t-1/2)*q)^2)) ∂(volume : Measure (Space 2)).toSphere := by
  let f (k : Space 3) := fermiOccupationQuotient (q • Space.basis (0 : Fin 3)) k * g k
  have hi : Integrable f := (axial_integrable q).mul_bdd g.continuous.aestronglyMeasurable
    (ae_of_all _ g.norm_coe_le_norm)
  have hp := (Sphere3.slice_measurePreserving (0 : Fin 3)).symm axial.toHomeomorph.toMeasurableEquiv
  have hprod := hp.integrable_comp_of_integrable hi
  rw [Measure.volume_eq_prod] at hprod
  change (∫ k, f k) = _
  rw [← hp.integral_comp (Space.slice_symm_measurableEmbedding _) f, Measure.volume_eq_prod,
    ← integral_const_mul]
  change (∫ p, (f ∘ axial.symm) p ∂volume.prod volume) = _
  rw [integral_prod (f ∘ axial.symm) hprod]
  apply integral_congr_ae
  filter_upwards [volume.ae_ne (0:ℝ)] with z hz
  change (∫ y, fermiOccupationQuotient _ (axial.symm (z,y)) * g (axial.symm (z,y))) = _
  simp_rw [occupation_slice]
  exact weighted_slice (mul_ne_zero hq hz) _ (g.continuous.comp
    (axial.symm.continuous.comp (continuous_const.prodMk continuous_id))) ‖g‖
      (fun y => g.norm_coe_le_norm _)

private theorem integral_positive_indicator (b a : ℝ) :
    (∫ y in a..b, (Ioi 0).indicator (fun _ => (1 : ℝ)) y) = max b 0 - max a 0 := by
  have H (x y : ℝ) (h : x ≤ y) :
      (∫ u in x..y, (Ioi 0).indicator (fun _ => (1 : ℝ)) u) = max y 0 - max x 0 := by
    rw [intervalIntegral.integral_of_le h, setIntegral_indicator measurableSet_Ioi,
      Ioc_inter_Ioi, setIntegral_const, Real.volume_real_Ioc, smul_eq_mul, mul_one]
    change max (y - max x 0) 0 = _
    rcases le_total 0 x with hx | hx
    · simp [max_eq_left hx, max_eq_left (hx.trans h), max_eq_left (sub_nonneg.mpr h)]
    · simp [max_eq_right hx]
  rcases le_total a b with h | h
  · exact H a b h
  · rw [intervalIntegral.integral_symm, H b a h]; ring

private noncomputable def center (q t : ℝ) := (t-1/2)*q
private noncomputable def radius (q t : ℝ) := sqrt (1-t*(1-t)*q^2)

private theorem radius_sq {q t : ℝ} (hq : 0 ≤ q) (hq' : q < 2) :
    (radius q t)^2 = 1-t*(1-t)*q^2 := by
  apply Real.sq_sqrt
  have h := mul_nonneg (sq_nonneg (t-1/2)) (sq_nonneg q)
  nlinarith [mul_pos (by linarith : 0 < 2-q) (by linarith : 0 < 2+q)]

private theorem profile_identity {q z : ℝ} (hq : 0 < q) (hq' : q < 2) (hz : z ≠ 0) :
    (area (z-q/2)-area (z+q/2))/(2*z*q) =
      π * ∫ t in (0:ℝ)..1, (Ioo (center q t-radius q t) (center q t+radius q t)).indicator
        (fun _ => (1 : ℝ)) z := by
  have h := yukawa_axial_slice (fun _ => (1 : ℝ)) (mul_ne_zero hq.ne' hz)
  rw [integral_positive_indicator] at h
  have ha (u : ℝ) : area u = π * max (1-u^2) 0 := by
    simp [area, mul_max_of_nonneg _ _ pi_pos.le]
  rw [ha, ha, ← mul_sub, show 2*z*q = 2*q*z by ring, mul_div_assoc, h]
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  have he : 1-t*(1-t)*q^2-(z-(t-1/2)*q)^2 ∈ Ioi 0 ↔
      z ∈ Ioo (center q t-radius q t) (center q t+radius q t) := by
    change 0 < 1-t*(1-t)*q^2-(z-center q t)^2 ↔ _ < z ∧ z < _
    rw [← radius_sq (t := t) hq.le hq', sub_pos, sq_lt_sq,
      abs_of_nonneg (a := radius q t) (sqrt_nonneg _), abs_lt]
    constructor <;> intro ⟨hl,hu⟩ <;> constructor <;> linarith
  dsimp only
  classical
  by_cases hm : z ∈ Ioo (center q t-radius q t) (center q t+radius q t)
  · rw [indicator_of_mem (he.mpr hm), indicator_of_mem hm]
  · rw [indicator_of_notMem (he.not.mpr hm), indicator_of_notMem hm]

/-- The axial projection of the occupation measure is the average of the
uniform height measures on the interpolating shells. -/
theorem integral_fermiOccupationQuotient_axial_shells {Q : Space 3} (hQ : Q ≠ 0)
    (hq : ‖Q‖ < 2) (g : BoundedContinuousFunction ℝ ℝ) :
    (∫ k, fermiOccupationQuotient Q k * g (inner ℝ k Q / ‖Q‖)) =
      π * ∫ t in (0 : ℝ)..1, ∫ z in Ioo ((t-1/2)*‖Q‖-sqrt (1-t*(1-t)*‖Q‖^2))
        ((t-1/2)*‖Q‖+sqrt (1-t*(1-t)*‖Q‖^2)), g z := by
  let q := ‖Q‖
  let I (t : ℝ) := Ioo (center q t-radius q t) (center q t+radius q t)
  let F (t z : ℝ) := (I t).indicator g z
  have hm : Measurable (Function.uncurry F) := by
    change Measurable ({p : ℝ × ℝ | center q p.1-radius q p.1 < p.2 ∧
        p.2 < center q p.1+radius q p.1}.indicator (fun p => g p.2))
    apply (g.continuous.comp continuous_snd).measurable.indicator
    unfold center radius
    exact (measurableSet_lt (by fun_prop) measurable_snd).inter
      (measurableSet_lt measurable_snd (by fun_prop))
  have hg (t : ℝ) : Integrable (F t) := (g.continuous.integrableOn_Icc.mono_set
      Ioo_subset_Icc_self).integrable_indicator measurableSet_Ioo
  have hi : Integrable (Function.uncurry F) ((volume.restrict (uIoc 0 1)).prod volume) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).2
    refine ⟨ae_of_all _ hg, ?_⟩
    have hc : Continuous (fun t => (2 * radius q t) * ‖g‖) := by unfold radius; fun_prop
    apply (hc.integrableOn_Icc.mono_set (show uIoc (0:ℝ) 1 ⊆ Icc 0 1 by
      rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self)).mono'
      hm.aestronglyMeasurable.norm.integral_prod_right'
    filter_upwards with t
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    have hlen : volume.real (I t) = 2*radius q t := by
      unfold I
      rw [Real.volume_real_Ioo_of_le (by linarith [show 0 ≤ radius q t from sqrt_nonneg _])]
      ring
    calc
      _ ≤ ∫ z, (I t).indicator (fun _ => ‖g‖) z := by
        apply integral_mono (hg t).norm ((continuous_const.integrableOn_Icc.mono_set
          Ioo_subset_Icc_self).integrable_indicator measurableSet_Ioo)
        intro z
        change ‖(I t).indicator g z‖ ≤ (I t).indicator (fun _ => ‖g‖) z
        by_cases hz : z ∈ I t
        · simpa only [indicator_of_mem hz] using g.norm_coe_le_norm z
        · simp only [indicator_of_notMem hz, norm_zero, le_refl]
      _ = _ := by rw [integral_indicator_const _ measurableSet_Ioo, hlen, smul_eq_mul]
  rw [integral_fermiOccupationQuotient_axial hQ]
  calc
    _ = ∫ z, π * ∫ t in (0:ℝ)..1, F t z := by
      apply integral_congr_ae
      filter_upwards [volume.ae_ne (0:ℝ)] with z hz
      change ((area (z-q/2)-area (z+q/2))/(2*z*q)) * g z = _
      rw [profile_identity (norm_pos_iff.mpr hQ) hq hz, mul_assoc]
      congr 1
      rw [← intervalIntegral.integral_mul_const]
      apply intervalIntegral.integral_congr
      intro t _
      by_cases h : z ∈ I t
      · change (I t).indicator _ z * g z = (I t).indicator g z
        simp [h]
      · change (I t).indicator _ z * g z = (I t).indicator g z
        simp [h]
    _ = _ := by
      rw [integral_const_mul, ← intervalIntegral_integral_swap hi]
      congr 1
      apply intervalIntegral.integral_congr
      intro t _
      exact integral_indicator measurableSet_Ioo

/-- The total occupation mass equals the averaged energy-shell area. -/
theorem integral_fermiOccupationQuotient_eq {Q : Space 3} (hQ : Q ≠ 0) (hq : ‖Q‖ < 2) :
    (∫ k, fermiOccupationQuotient Q k) =
      2 * π * ∫ t in (0:ℝ)..1, sqrt (1-t*(1-t)*‖Q‖^2) := by
  have h := integral_fermiOccupationQuotient_axial_shells hQ hq
    (BoundedContinuousFunction.const ℝ (1:ℝ))
  simp only [BoundedContinuousFunction.const_apply, mul_one, setIntegral_const, smul_eq_mul] at h
  rw [h]
  have hlen (t : ℝ) : volume.real (Ioo (center ‖Q‖ t-radius ‖Q‖ t)
      (center ‖Q‖ t+radius ‖Q‖ t)) = 2*radius ‖Q‖ t := by
    rw [Real.volume_real_Ioo_of_le (by linarith [show 0 ≤ radius ‖Q‖ t from sqrt_nonneg _])]
    ring
  change π * (∫ t in (0:ℝ)..1, volume.real (Ioo (center ‖Q‖ t-radius ‖Q‖ t)
      (center ‖Q‖ t+radius ‖Q‖ t))) = _
  simp_rw [hlen]
  rw [intervalIntegral.integral_const_mul]
  dsimp [radius]; ring

/-- Uniform occupation-mass bound below the Fermi diameter. -/
theorem integral_fermiOccupationQuotient_le {Q : Space 3} (hQ : Q ≠ 0) (hq : ‖Q‖ < 2) :
    (∫ k, fermiOccupationQuotient Q k) ≤ 2*π := by
  rw [integral_fermiOccupationQuotient_eq hQ hq]
  suffices (∫ t in (0:ℝ)..1, sqrt (1-t*(1-t)*‖Q‖^2)) ≤ 1 by
    simpa using mul_le_mul_of_nonneg_left this (show 0 ≤ 2*π by positivity)
  calc
    _ ≤ ∫ _ in (0:ℝ)..1, (1:ℝ) := by
      apply intervalIntegral.integral_mono_on zero_le_one
        ((by fun_prop : Continuous (fun t : ℝ => sqrt (1-t*(1-t)*‖Q‖^2))).intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _)
      intro t ht
      apply Real.sqrt_le_one.mpr
      exact sub_le_self _ (mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) (sq_nonneg _))
    _ = _ := by simp

/-- Absolute integrability of the positive screened vertex in the two momenta. -/
theorem integrable_yukawaVertex {a : ℝ} (ha : 0 < a) (Q : Space 3) :
    Integrable (fun p : Space 3 × Space 3 =>
      fermiOccupationQuotient Q p.1 * fermiOccupationQuotient Q p.2 *
        yukawaWeight a (p.1-p.2)) := by
  have hi := integrable_fermiOccupationQuotient Q
  have hp := hi.mul_prod hi
  rw [← Measure.volume_eq_prod] at hp
  apply (hp.mul_const ((a^2)⁻¹)).mono'
  · exact (hp.aestronglyMeasurable.mul
      ((yukawaWeight_continuous ha).comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable)
  filter_upwards with p
  have hH := mul_nonneg (fermiOccupationQuotient_nonneg Q p.1)
    (fermiOccupationQuotient_nonneg Q p.2)
  have hw := yukawaWeight_bounds ha (p.1-p.2)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hH hw.1)]
  exact mul_le_mul_of_nonneg_left hw.2 hH

/-- The two-momentum screened vertex is bounded by the squared occupation
mass times the maximum of the screened interaction. -/
theorem integral_yukawaVertex_le {a : ℝ} (ha : 0 < a) {Q : Space 3} (hQ : Q ≠ 0)
    (hq : ‖Q‖ < 2) :
    (∫ p : Space 3 × Space 3, fermiOccupationQuotient Q p.1 *
      fermiOccupationQuotient Q p.2 * yukawaWeight a (p.1-p.2)) ≤ 4*π^2/a^2 := by
  let H := fermiOccupationQuotient Q
  have hi := integrable_fermiOccupationQuotient Q
  have hp := hi.mul_prod hi
  rw [← Measure.volume_eq_prod] at hp
  calc
    _ ≤ ∫ p : Space 3 × Space 3, (H p.1 * H p.2) * (a^2)⁻¹ := by
      apply integral_mono (integrable_yukawaVertex ha Q) (hp.mul_const _)
      intro p
      exact mul_le_mul_of_nonneg_left (yukawaWeight_bounds ha _).2
        (mul_nonneg (fermiOccupationQuotient_nonneg _ _) (fermiOccupationQuotient_nonneg _ _))
    _ = (∫ k, H k)^2 * (a^2)⁻¹ := by
      rw [integral_mul_const, Measure.volume_eq_prod, integral_prod_mul]
      ring
    _ ≤ _ := by
      have hm := integral_fermiOccupationQuotient_le hQ hq
      have h0 : 0 ≤ ∫ k, H k := integral_nonneg (fermiOccupationQuotient_nonneg Q)
      have hs := mul_self_le_mul_self h0 hm
      calc
        _ ≤ (2*π)^2 * (a^2)⁻¹ := mul_le_mul_of_nonneg_right (by simpa [sq,H] using hs)
          (by positivity)
        _ = _ := by ring

end QM.ManyBody
