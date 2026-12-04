/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis, Codex
-/
import ForMathlib.Analysis.Fourier.TorusSobolevCurves
import DFT.Continuum.Torus.TimeDependent.Current.Ring.Flow.InitialPotential

/-!
# Reconstruction of the temporal-gauge vector field

Starting from the scalar potential in laboratory coordinates and the circulation,
integrate the scalar potential in time. The spatial derivative of this phase,
added to the uniform component, is the temporal-gauge vector field.
-/

open QM.ManyBody.Torus QM.ManyBody.Torus.Ring

namespace DFT.Continuum.Torus.TimeDependent.Current.Ring

open DFT.Continuum.Torus.TDDFT QM.ManyBody.Torus
open DFT.Continuum.Torus.TDDFT.RingCurrent QM.ManyBody.Torus.Ring
open DFT.Continuum.Torus.TimeDependent.Density

open Complex Filter Set MeasureTheory Topology ForMathlib UnitAddTorus
open scoped ComplexConjugate

/-- The Fourier coefficients of a spatially constant unit field. -/
noncomputable def uniformMode : Fn 1 := fun k => if k = 0 then 1 else 0

theorem uniformMode_mem (s : ℕ) : MemHs s uniformMode :=
  summable_of_ne_finset_zero (s := {0}) fun k hk => by
    simp only [Finset.mem_singleton] at hk
    simp [uniformMode, hk]

private theorem const_contHs {s : ℕ} {g : Fn 1} (hm : MemHs s g) (T : ℝ) :
    ContHs s (fun _ => g) T :=
  ⟨fun _ _ => hm, fun _ _ => by simpa [normHsSq] using
    (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) _ (𝓝 0))⟩

private theorem real_addition {f g : Fn 1} (a : IsReal f) (b : IsReal g) : IsReal (f+g) := by
  intro k
  simp only [Pi.add_apply, a k, b k, map_add]

/-- The real mean-zero part of the initial gauge is integrated together with V.
Its derivative gives the required temporal vector potential in position space. -/
theorem temporal_gauge_field {T : ℝ} (hT : 0 ≤ T) {A₀ : Fn 1} (h₀ : MemHs 2 A₀)
    (r₀ : IsReal A₀) {a α : ℝ → ℝ} (ha : ∀ t ∈ Icc 0 T, HasDerivWithinAt a (α t) (Icc 0 T) t)
    (hα : ContinuousOn α (Icc 0 T)) (initial : a 0 = (A₀ 0).re)
    {V : ℝ → Fn 1} (hV : AdmissiblePot V T) :
    ∃ (χ : ℝ → Fn 1) (A : ℝ → Field), ContHs 2 χ T ∧ HasDerivHs 2 χ V T ∧
      (∀ t ∈ Icc 0 T, IsReal (χ t)) ∧ χ 0 = primitive A₀ ∧
      Admissible A T ∧ mFourierCoeff (A 0) = A₀ ∧
      ∀ t ∈ Icc 0 T, mFourierCoeff (A t) = a t • uniformMode + dx (χ t) := by
  classical
  let H t (k : Mom 1) := ∫ r in (0 : ℝ)..t, V r k
  let χ t := primitive A₀ + H t
  let v t := a t • uniformMode + dx (χ t)
  let dv t := α t • uniformMode + dx (V t)
  have time := time_integral_contHs hT hV.1
  have p := (primitive_bound h₀).1
  have cχ : ContHs 2 χ T := contHs_add (const_contHs (memHs_mono (by decide) p) T) time.1
  have dχ : HasDerivHs 2 χ V T := hasDerivHs_of_modes cχ.1 hV.1 (fun k t ht =>
    (hasDerivWithinAt_coeff time.2 time.1.1 k t ht).const_add _)
  have initχ : χ 0 = primitive A₀ := by ext k; simp [χ,H]
  have rχ t (ht : t ∈ Icc 0 T) : IsReal (χ t) := by
    apply real_addition (primitive_real r₀)
    intro k
    change (∫ r in (0 : ℝ)..t, V r (-k)) = conj (∫ r in (0 : ℝ)..t, V r k)
    rw [← intervalIntegral.intervalIntegral_conj]
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le ht.1] at hr
    exact (hV.2 r ⟨hr.1, hr.2.trans ht.2⟩).1 k
  have uni := const_contHs (uniformMode_mem 1) T
  have cv : ContHs 1 v T := contHs_add (contHs_smul_time
    (show ContinuousOn a (Icc 0 T) from fun t ht => (ha t ht).continuousWithinAt) uni) (contHs_dx cχ)
  have cdv : ContHs 1 dv T := contHs_add (contHs_smul_time hα uni) (contHs_dx hV.1)
  have deriv : HasDerivHs 1 v dv T := by
    apply hasDerivHs_of_modes cv.1 cdv
    intro k t ht
    exact ((ha t ht).ofReal_comp.mul_const (uniformMode k)).add
      ((hasDerivWithinAt_coeff dχ cχ.1 k t ht).const_mul (derivativeSymbol k))
  let asField (f : Fn 1) : Field := if h : MemL2 f then fnToL2 f h else 0
  have coeff {f : Fn 1} (h : MemL2 f) : mFourierCoeff (asField f) = f := by
    simp only [asField, dite_eq_left h]
    exact funext (mFourierCoeff_fnToL2 _ _)
  have cv' t (ht : t ∈ Icc 0 T) := coeff (cv.1 t ht).memL2
  have cdv' t (ht : t ∈ Icc 0 T) := coeff (cdv.1 t ht).memL2
  let co (h : ℝ → Fn 1) t := mFourierCoeff (asField (h t))
  have transp (h : ℝ → Fn 1) (ch : ContHs 1 h T) : ContHs 1 (co h) T := by
    have eqn t (ht : t ∈ Icc 0 T) : co h t = h t := coeff (ch.1 t ht).memL2
    refine ⟨fun t ht => eqn t ht ▸ ch.1 t ht, fun t ht => (ch.2 t ht).congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [eqn r hr, eqn t ht]
  have dtrans : HasDerivHs 1 (co v) (co dv) T := by
    refine ⟨(transp dv cdv).1, fun t ht => (deriv.2 t ht).congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with r hr
    simp only [co, cv' _ hr.1, cv' t ht, cdv' t ht]
  refine ⟨χ, fun t => asField (v t), cχ, dχ, rχ, initχ, ⟨?_, transp v cv, fun t => asField (dv t),
    transp dv cdv, dtrans⟩, ?_, cv'⟩
  · intro t ht
    apply (forall_mFourierCoeff_neg_iff_ae_im _).mp
    rw [cv' t ht]
    apply real_addition _ (dx_real (rχ t ht))
    intro k
    by_cases hk : k = 0 <;> simp [uniformMode, Complex.real_smul, hk]
  · rw [cv' 0 (left_mem_Icc.mpr hT)]
    funext k
    change a 0 • uniformMode k + derivativeSymbol k * χ 0 k = A₀ k
    rw [initχ, derivative_primitive]
    by_cases h : k = 0
    · subst k
      have hreal := r₀ 0
      rw [neg_zero] at hreal
      simpa [initial, uniformMode, Complex.real_smul] using Complex.conj_eq_iff_re.mp hreal.symm
    · simp [uniformMode,h]

/-- Every admissible temporal field splits into a uniform circulation and a gradient.
The mean-zero return phase has a real, mean-zero time derivative continuous in H². -/
theorem Admissible.uniform_gauge {T : ℝ} (hT : 0 < T) {A : ℝ → Field} (hA : Admissible A T) :
    let G t := mFourierCoeff (A t)
    let a t := (G t 0).re
    let χ t := primitive (G t)
    ∃ (α : ℝ → ℝ) (V : ℝ → Fn 1), ContinuousOn α (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, HasDerivWithinAt a (α t) (Icc 0 T) t) ∧ AdmissiblePot V T ∧
      ContHs 2 χ T ∧ HasDerivHs 2 χ V T ∧ ∀ t ∈ Icc 0 T, IsReal (χ t) ∧ χ t 0 = 0 ∧
        G t = a t • uniformMode + dx (χ t) := by
  intro G a χ
  obtain ⟨realA, cA, B, cB, dA⟩ := hA
  let H t := mFourierCoeff (B t)
  have realG t (ht : t ∈ Icc 0 T) : IsReal (G t) :=
    (forall_mFourierCoeff_neg_iff_ae_im (A t)).mpr (realA t ht)
  have deriv k t (ht : t ∈ Icc 0 T) :
      HasDerivWithinAt (fun s => G s k) (H t k) (Icc 0 T) t :=
    hasDerivWithinAt_coeff dA cA.1 k t ht
  have realH t (ht : t ∈ Icc 0 T) : IsReal (H t) := by
    intro k
    have h := (deriv k t ht).star.congr (fun s hs => realG s hs k) (realG t ht k)
    exact (uniqueDiffOn_Icc hT t ht).eq_deriv _ (deriv (-k) t ht) h
  refine ⟨fun t => (H t 0).re, fun t => primitive (H t), ?_, ?_,
    ⟨primitive_cont cB, fun t ht => ⟨primitive_real (realH t ht), primitive_zero_mode _⟩⟩,
    primitive_cont cA, primitive_hasDeriv cA dA, ?_⟩
  · intro t ht
    apply Complex.continuous_re.continuousAt.tendsto.comp
    apply tendsto_coeff (s := 1) (g := H) _ (cB.2 t ht) 0
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (cB.1 s hs).sub (cB.1 t ht)
  · intro t ht
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t (deriv 0 t ht)
  · intro t ht
    refine ⟨primitive_real (realG t ht), primitive_zero_mode _, ?_⟩
    funext k
    change G t k = a t • uniformMode k + derivativeSymbol k * primitive (G t) k
    rw [derivative_primitive]
    by_cases hk : k = 0
    · subst k
      have r := realG t ht 0
      rw [neg_zero] at r
      simpa [a, uniformMode, Complex.real_smul] using (Complex.conj_eq_iff_re.mp r.symm).symm
    · simp [uniformMode, hk]

/-- A common initial field, circulation history and scalar potential determine
the temporal-gauge vector potential on the whole interval. -/
theorem gauge_field_unique {T : ℝ} (hT : 0 < T) {A B : ℝ → Field} {a : ℝ → ℝ}
    {χ η V : ℝ → Fn 1} (cχ : ContHs 2 χ T) (cη : ContHs 2 η T)
    (dχ : HasDerivHs 2 χ V T) (dη : HasDerivHs 2 η V T) (initial : χ 0 = η 0)
    (fa : ∀ t ∈ Icc 0 T, mFourierCoeff (A t) = a t • uniformMode + dx (χ t))
    (fb : ∀ t ∈ Icc 0 T, mFourierCoeff (B t) = a t • uniformMode + dx (η t)) :
    ∀ t ∈ Icc 0 T, A t = B t := by
  intro t ht
  have phase : χ t = η t := by
    funext k
    have h := hasDerivWithinAt_coeff dχ cχ.1 k
    have g := hasDerivWithinAt_coeff dη cη.1 k
    have ud := uniqueDiffOn_Icc hT
    exact (convex_Icc 0 T).eqOn_of_fderivWithin_eq
      (fun s hs => (h s hs).differentiableWithinAt) (fun s hs => (g s hs).differentiableWithinAt) ud
      (fun s hs => ((h s hs).hasFDerivWithinAt.fderivWithin (ud s hs)).trans
        ((g s hs).hasFDerivWithinAt.fderivWithin (ud s hs)).symm)
      (left_mem_Icc.mpr hT.le) (congrFun initial k) ht
  apply eq_of_mFourierCoeff_eq
  rw [fa t ht, fb t ht, phase]
  intro k; rfl

end DFT.Continuum.Torus.TimeDependent.Current.Ring
