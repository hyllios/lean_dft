/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
module

public import QM.ManyBody.FermiOccupation
public import QM.ManyBody.ShellCoordinates
import Mathlib.MeasureTheory.Group.IntegralConvolution

/-!
# Reduction of the screened static exchange vertex

## Main results

* `integral_fermiOccupationQuotient_shells` represents the occupation integral as an
  average over translated energy shells.
* `integral_yukawaVertex_eq` reduces the two momentum integrations to two real parameters.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Real Metric
open scoped ENNReal

namespace QM.ManyBody

/-- Fermi radius interpolating between the two displaced occupations. -/
def fermiShellRadius (q t : ℝ) : ℝ := sqrt (1-t*(1-t)*q^2)

private lemma radius_pos {q : ℝ} (hq : 0 ≤ q) (hq' : q < 2) (t : ℝ) :
    0 < fermiShellRadius q t := by
  apply Real.sqrt_pos.mpr
  nlinarith [mul_nonneg (sq_nonneg (t-1/2)) (sq_nonneg q),
    mul_pos (sub_pos.mpr hq') (show 0 < 2+q by linarith)]

private abbrev C₂ := sphere (0 : Space 2) 1
private abbrev σ₂ := (volume : Measure (Space 2)).toSphere
private abbrev splitAxis := Space.slice (0 : Fin 3)

private lemma axial_shell_average {q : ℝ} (hq : 0 < q) (hq' : q < 2)
    (g : BoundedContinuousFunction (Space 3) ℝ) :
    (∫ k, fermiOccupationQuotient (q • Space.basis (0 : Fin 3)) k * g k) =
      ∫ t in Ioc (0:ℝ) 1, (fermiShellRadius q t/2) *
        ∫ n : Sphere3.Sph, g (((t-1/2)*q) • Space.basis (0 : Fin 3) +
          fermiShellRadius q t • n.val) ∂Sphere3.sphereMeasure := by
  let c (t : ℝ) := (t-1/2)*q
  let D (t z : ℝ) := 1-t*(1-t)*q^2-(z-c t)^2
  let F (t z : ℝ) (n : C₂) := (Ioi 0).indicator
    (fun v => g (splitAxis.symm (z, sqrt v • n.val))) (D t z)
  let A (t z : ℝ) := ∫ n : C₂, F t z n ∂σ₂
  let K := Icc (-2:ℝ) 2
  have hm : Measurable (fun p : (ℝ × ℝ) × C₂ => F p.1.1 p.1.2 p.2) := by
    change Measurable ({p : (ℝ × ℝ) × C₂ | 0 < D p.1.1 p.1.2}.indicator
      (fun p => g (splitAxis.symm (p.1.2, sqrt (D p.1.1 p.1.2) • p.2.val))))
    unfold D c
    apply Measurable.indicator _ (measurableSet_lt measurable_const (by fun_prop))
    fun_prop
  have hb (t z : ℝ) (n : C₂) : ‖F t z n‖ ≤ ‖g‖ := by
    by_cases h : D t z ∈ Ioi 0
    · simpa only [F, indicator_of_mem h] using g.norm_coe_le_norm _
    · simp [F, h]
  have hA : Measurable (Function.uncurry A) := hm.stronglyMeasurable.integral_prod_right.measurable
  have hB (t z : ℝ) : ‖A t z‖ ≤ ‖g‖ * σ₂.real univ :=
    norm_integral_le_of_norm_le_const (ae_of_all _ (hb t z))
  have hzswap (z : ℝ) : (∫ n : C₂, (∫ t in (0:ℝ)..1, F t z n) ∂σ₂) = ∫ t in Ioc 0 1, A t z := by
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    symm
    apply integral_integral_swap (f := fun t n => F t z n)
    exact (integrable_const ‖g‖).mono' (hm.comp (show Measurable
      (fun p : ℝ × C₂ => ((p.1,z),p.2)) by fun_prop)).aestronglyMeasurable
      (ae_of_all _ fun p => hb p.1 z p.2)
  have outside (t : ℝ) (ht : t ∈ Ioc 0 1) (z : ℝ) (hz : z ∉ K) : A t z = 0 := by
    have hc : -1 ≤ c t ∧ c t ≤ 1 := by
      dsimp [c]
      constructor <;> nlinarith [ht.1, ht.2, mul_nonneg ht.1.le hq.le,
        mul_nonneg (sub_nonneg.mpr ht.2) hq.le]
    have hn : D t z ∉ Ioi 0 := by
      have hh := mul_nonneg (mul_nonneg ht.1.le (sub_nonneg.mpr ht.2)) (sq_nonneg q)
      change ¬0 < 1-t*(1-t)*q^2-(z-c t)^2
      have hz' : z < -2 ∨ 2 < z := by contrapose! hz; exact hz
      rcases hz' with h|h <;> nlinarith [hc.1,hc.2,sq_nonneg (z-c t+1),sq_nonneg (z-c t-1)]
    simp [A,F,hn]
  have swap : (∫ z, ∫ t in Ioc 0 1, A t z) = ∫ t in Ioc 0 1, ∫ z, A t z := by
    have he (z : ℝ) (hz : z ∉ K) : ∫ t in Ioc 0 1, A t z = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero (fun t ht => outside t ht z hz)
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero he]
    calc
      _ = ∫ t in Ioc 0 1, ∫ z in K, A t z := by
        symm; apply integral_integral_swap (f := A)
        exact (integrable_const (‖g‖ * σ₂.real univ)).mono' hA.aestronglyMeasurable
          (ae_of_all _ fun p => hB p.1 p.2)
      _ = _ := setIntegral_congr_fun measurableSet_Ioc fun t ht =>
        setIntegral_eq_integral_of_forall_compl_eq_zero (outside t ht)
  rw [integral_fermiOccupationQuotient_cylindrical hq.ne']
  change 1/2 * (∫ z, ∫ n : C₂, (∫ t in (0:ℝ)..1, F t z n) ∂σ₂) = _
  simp_rw [hzswap]
  rw [swap, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t _
  dsimp only
  let R := fermiShellRadius q t
  have hR : 0 < R := radius_pos hq.le hq' t
  have hs : R^2 = 1-t*(1-t)*q^2 := Real.sq_sqrt (Real.sqrt_pos.mp hR).le
  let I := Ioo (c t-R) (c t+R)
  have H (z : ℝ) : D t z ∈ Ioi 0 ↔ z ∈ I := by
    change 0 < 1-t*(1-t)*q^2-(z-c t)^2 ↔ _ < z ∧ z < _
    rw [← hs, sub_pos, sq_lt_sq, abs_of_pos hR, abs_lt]
    constructor <;> intro ⟨hl,hu⟩ <;> constructor <;> linarith
  have hr : (∫ z, A t z) = R * ∫ n : Sphere3.Sph,
      g (splitAxis.symm (c t,0) + R • n.val) ∂Sphere3.sphereMeasure := by
    rw [← integral_height_azimuth_shell g g.continuous _ hR]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := I)
      (f := A t) (fun z hz => by simp [A,F,(H z).not.mpr hz])]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro z hz
    dsimp only
    simp only [A,F,indicator_of_mem ((H z).mpr hz)]
    simp only [D, hs, splitAxis]
  rw [hr]
  have he : c t • Space.basis (0 : Fin 3) = splitAxis.symm (c t,0) := by
    rw [Space.basis_self_eq_slice, ← map_smul]
    simp
  change _ = (R/2) * ∫ n : Sphere3.Sph, g (c t • Space.basis 0 + R • n.val) ∂_
  rw [he]; ring

/-- The static occupation measure is the average of translated spherical
energy shells, tested against an arbitrary bounded continuous function. -/
theorem integral_fermiOccupationQuotient_shells {Q : Space 3} (hQ : Q ≠ 0) (hq : ‖Q‖ < 2)
    (g : BoundedContinuousFunction (Space 3) ℝ) :
    (∫ k, fermiOccupationQuotient Q k * g k) =
      ∫ t in Ioc (0:ℝ) 1, (fermiShellRadius ‖Q‖ t/2) *
        ∫ n : Sphere3.Sph, g ((t-1/2) • Q + fermiShellRadius ‖Q‖ t • n.val)
          ∂Sphere3.sphereMeasure := by
  let w := ‖Q‖ • Space.basis (0 : Fin 3)
  let U := Submodule.reflection (ℝ ∙ (Q-w))ᗮ
  have he : U Q = w := Submodule.reflection_sub (by simp [w,norm_smul])
  let g' := g.compContinuous ⟨U.symm, U.symm.continuous⟩
  have H := axial_shell_average (norm_pos_iff.mpr hQ) hq g'
  have hu (k : Space 3) : fermiOccupationQuotient w (U k) = fermiOccupationQuotient Q k := by
    unfold fermiOccupationQuotient
    rw [← he, ← U.map_smul, ← U.map_sub, ← U.map_add, U.norm_map, U.norm_map, U.inner_map_map]
  have hl := U.measurePreserving.integral_comp U.toMeasurableEquiv.measurableEmbedding
    (fun k => fermiOccupationQuotient w k * g' k)
  simp only [g', BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk,
    U.symm_apply_apply, hu] at hl
  rw [hl]
  change (∫ k, fermiOccupationQuotient (‖Q‖ • Space.basis 0) k * g' k) = _
  rw [H]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t _
  dsimp only
  congr 1
  let R := fermiShellRadius ‖Q‖ t
  let f (n : Sphere3.Sph) := g ((t-1/2) • Q + R • n.val)
  have hc := (Sphere3.sphereEquiv_measurePreserving U.symm).integral_comp
    (Sphere3.sphereEquiv _).measurableEmbedding f
  change _ = ∫ n, f n ∂Sphere3.sphereMeasure
  rw [← hc]
  apply integral_congr_ae
  filter_upwards with n
  change g (U.symm (((t-1/2)*‖Q‖) • Space.basis 0 + R • n.val)) =
    g ((t-1/2) • Q + R • U.symm n.val)
  rw [← smul_smul, ← show U Q = ‖Q‖ • Space.basis 0 from he, map_add, map_smul,
    map_smul, U.symm_apply_apply]

private lemma normalized_pair {a R S : ℝ} (ha : 0 < a) (hR : 0 < R) (hS : 0 < S)
    (c d : Space 3) :
    R/2 * (S/2 * ∫ n : Sphere3.Sph, (∫ m : Sphere3.Sph,
      yukawaWeight a ((c + R • n.val) - (d + S • m.val)) ∂Sphere3.sphereMeasure)
      ∂Sphere3.sphereMeasure) = yukawaShell a R S ‖c-d‖ := by
  let f (x : Space 3) := yukawaWeight a (x+(c-d))
  have hf : Continuous f := (yukawaWeight_continuous ha).comp (continuous_id.add continuous_const)
  have hb (x : Space 3) : ‖f x‖ ≤ (a^2)⁻¹ := by
    change |yukawaWeight a (x+(c-d))| ≤ _
    rw [abs_of_nonneg (yukawaWeight_bounds ha _).1]
    exact (yukawaWeight_bounds ha _).2
  have hi : Integrable f (sphereAreaMeasure (Space 3) R ∗ sphereAreaMeasure (Space 3) S) :=
    (integrable_const _).mono' hf.aestronglyMeasurable (ae_of_all _ hb)
  have H := integral_yukawaWeight_shellConv ha hR hS (c-d)
  change (∫ x, f x ∂_) / _ = _ at H
  rw [integral_conv hi] at H
  have surface (r : ℝ) (G : Space 3 → ℝ) (hG : Continuous G) :
      (∫ x, G x ∂sphereAreaMeasure (Space 3) r) =
        r^2 * ∫ n : Sphere3.Sph, G (r • n.val) ∂Sphere3.sphereMeasure := by
    rw [sphereAreaMeasure, integral_smul_measure, ENNReal.toReal_ofReal (sq_nonneg _),
      integral_map (by fun_prop) hG.aestronglyMeasurable, smul_eq_mul]
  have inner' (x : Space 3) := surface S (fun y => f (x+y)) (hf.comp (continuous_const.add
    continuous_id))
  simp_rw [inner'] at H
  have hinner : Continuous (fun x : Space 3 => ∫ n : Sphere3.Sph, f (x+S • n.val)
      ∂Sphere3.sphereMeasure) := by
    have hc : Continuous (Function.uncurry fun (x : Space 3) (n : Sphere3.Sph) =>
      f (x+S • n.val)) := by unfold Function.uncurry; fun_prop
    simpa using continuous_parametric_integral_of_continuous (μ := Sphere3.sphereMeasure)
      hc (s := univ) isCompact_univ
  rw [integral_const_mul, surface R _ hinner] at H
  have hn (n : Sphere3.Sph) : (∫ m : Sphere3.Sph,
      yukawaWeight a ((c + R • n.val) - (d + S • m.val)) ∂Sphere3.sphereMeasure) =
      ∫ m : Sphere3.Sph, f (R • n.val + S • m.val) ∂Sphere3.sphereMeasure := by
    rw [← Sphere3.integral_sphere_neg (fun m => f (R • n.val + S • m))]
    apply integral_congr_ae
    filter_upwards with m
    unfold f; congr 1; rw [smul_neg]; abel
  simp_rw [hn]
  rw [← H]
  field_simp
  ring

private lemma swap_shell_parameter (f : ℝ → Sphere3.Sph → ℝ)
    (hf : Continuous (Function.uncurry f)) :
    (∫ n : Sphere3.Sph, (∫ s in Ioc (0:ℝ) 1, f s n) ∂Sphere3.sphereMeasure) =
      ∫ s in Ioc (0:ℝ) 1, ∫ n : Sphere3.Sph, f s n ∂Sphere3.sphereMeasure := by
  symm
  apply integral_integral_swap (f := f)
  apply (integrable_prod_iff hf.aestronglyMeasurable).2
  constructor
  · exact ae_of_all _ fun s => (hf.comp (continuous_const.prodMk continuous_id)
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · have hc := continuous_parametric_integral_of_continuous (μ := Sphere3.sphereMeasure)
      (f := fun s n => ‖f s n‖) hf.norm (s := univ) isCompact_univ
    simp only [Measure.restrict_univ] at hc
    exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self

/-- At fixed positive screening and below the Fermi diameter, the six-dimensional
static exchange vertex equals the two-parameter radial shell formula. -/
theorem integral_yukawaVertex_eq {a : ℝ} (ha : 0 < a) {Q : Space 3} (hQ : Q ≠ 0)
    (hq : ‖Q‖ < 2) :
    (∫ p : Space 3 × Space 3, fermiOccupationQuotient Q p.1 *
        fermiOccupationQuotient Q p.2 * yukawaWeight a (p.1-p.2)) =
      ∫ t in Ioc (0:ℝ) 1, ∫ s in Ioc (0:ℝ) 1,
        yukawaShell a (fermiShellRadius ‖Q‖ t) (fermiShellRadius ‖Q‖ s)
          (‖Q‖ * |t-s|) := by
  let H := fermiOccupationQuotient Q
  let W := yukawaWeight a
  let R := fermiShellRadius ‖Q‖
  let c (t : ℝ) := (t-1/2) • Q
  let x (t : ℝ) (n : Sphere3.Sph) := c t + R t • n.val
  have hc : Continuous c := by unfold c; fun_prop
  have hR : Continuous R := by unfold R fermiShellRadius; fun_prop
  have hw : Continuous W := yukawaWeight_continuous ha
  have hwB (k : Space 3) : ‖W k‖ ≤ (a^2)⁻¹ := by
    change |yukawaWeight a k| ≤ _
    rw [abs_of_nonneg (yukawaWeight_bounds ha _).1]
    exact (yukawaWeight_bounds ha _).2
  let B (p : Space 3) := H p * (a^2)⁻¹
  have hiB : Integrable B := (integrable_fermiOccupationQuotient Q).mul_const _
  have hb (k p : Space 3) : ‖H p * W (k-p)‖ ≤ B p := by
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (fermiOccupationQuotient_nonneg _ _)]
    exact mul_le_mul_of_nonneg_left (hwB _) (fermiOccupationQuotient_nonneg _ _)
  let G (k : Space 3) := ∫ p, H p * W (k-p)
  have hcG : Continuous G := by
    apply continuous_of_dominated (bound := B)
    · intro k
      exact ((measurable_fermiOccupationQuotient Q).mul
        (hw.comp (continuous_const.sub continuous_id)).measurable).aestronglyMeasurable
    · exact fun k => ae_of_all _ (hb k)
    · exact hiB
    · filter_upwards with p
      exact continuous_const.mul (hw.comp (continuous_id.sub continuous_const))
  let G' := BoundedContinuousFunction.ofNormedAddCommGroup G hcG (∫ p, B p)
    (fun k => norm_integral_le_of_norm_le hiB (ae_of_all _ (hb k)))
  have hi := integrable_yukawaVertex ha Q
  rw [Measure.volume_eq_prod] at hi
  conv_lhs => rw [Measure.volume_eq_prod]
  rw [integral_prod _ hi]
  have h1 (k : Space 3) :
      (∫ p, H k * H p * W (k-p)) = H k * G' k := by
    simp_rw [mul_assoc, integral_const_mul]; rfl
  change (∫ k, ∫ p, H k * H p * W (k-p)) = _
  simp_rw [h1]
  change (∫ k, fermiOccupationQuotient Q k * G' k) = _
  rw [integral_fermiOccupationQuotient_shells hQ hq]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t _
  dsimp only
  let J (s : ℝ) (n : Sphere3.Sph) :=
    ∫ m : Sphere3.Sph, W (x t n - x s m) ∂Sphere3.sphereMeasure
  have hj : Continuous (Function.uncurry J) := by
    have hh : Continuous (Function.uncurry fun (p : ℝ × Sphere3.Sph) (m : Sphere3.Sph) =>
        W (x t p.2 - x p.1 m)) := by unfold Function.uncurry x; fun_prop
    change Continuous (fun p : ℝ × Sphere3.Sph => ∫ m : Sphere3.Sph,
      W (x t p.2 - x p.1 m) ∂Sphere3.sphereMeasure)
    simpa only [Measure.restrict_univ] using continuous_parametric_integral_of_continuous
      (μ := Sphere3.sphereMeasure) hh (s := univ) isCompact_univ
  have h2 (n : Sphere3.Sph) : G' (x t n) = ∫ s in Ioc (0:ℝ) 1, R s/2 * J s n := by
    let T := BoundedContinuousFunction.ofNormedAddCommGroup (fun p => W (x t n-p))
      (hw.comp (continuous_const.sub continuous_id)) _ (fun p => hwB _)
    exact integral_fermiOccupationQuotient_shells hQ hq T
  change R t/2 * (∫ n : Sphere3.Sph, G' (x t n) ∂Sphere3.sphereMeasure) = _
  simp_rw [h2]
  rw [swap_shell_parameter (fun s n => R s/2 * J s n)
    (((hR.comp continuous_fst).div_const 2).mul hj), ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro s _
  dsimp only
  rw [integral_const_mul]
  have hdist : ‖c t-c s‖ = ‖Q‖ * |t-s| := by
    unfold c; rw [← sub_smul, norm_smul, Real.norm_eq_abs, show t-1/2-(s-1/2) = t-s by ring,
      mul_comm]
  rw [← hdist]
  exact normalized_pair ha (radius_pos (norm_nonneg Q) hq t)
    (radius_pos (norm_nonneg Q) hq s) (c t) (c s)

end QM.ManyBody
