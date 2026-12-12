/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.Dispersion.AtomicGroundForm
import QM.Schrodinger.HVZ.LipschitzForm
import ForMathlib.Analysis.Sobolev.ContinuousWeakGrad
import ForMathlib.Analysis.LaplacianCalculus

/-!
# Uniqueness of the hydrogenic form minimizer

Multiplication by the inverse of the Slater orbital turns the three weak
ground-state equations into vanishing distributional derivatives.
-/

namespace QM.Dispersion
open QM.Schrodinger QM.Schrodinger.HVZ QuantumMechanics QuantumMechanics.SpaceDQuantumSystem
open MeasureTheory SpaceDHilbertSpace SchwartzMap Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal

private lemma exp_test_deriv (ζ : Space 3 → ℝ) (hz : Differentiable ℝ ζ)
    {x : Space 3} (hx : x ≠ 0) (w : Space 3) :
    fderiv ℝ (fun y => Real.exp ‖y‖ * ζ y) x w =
      Real.exp ‖x‖ * fderiv ℝ ζ x w + (inner ℝ w x / ‖x‖) * (Real.exp ‖x‖ * ζ x) := by
  have hd := ForMathlib.hasFDerivAt_comp_norm_clm_sub (ContinuousLinearMap.id ℝ (Space 3)) 0 hx
    (g := Real.exp) (Real.hasDerivAt_exp _)
  simp only [ContinuousLinearMap.id_apply,sub_zero,ContinuousLinearMap.comp_id] at hd
  change fderiv ℝ ((fun y : Space 3 => Real.exp ‖y‖) * ζ) x w = _
  rw [(hd.mul (hz x).hasFDerivAt).fderiv]
  simp [innerSL_apply_apply,real_inner_comm x w]
  ring

private lemma exp_test_lipschitz (ζ : Space 3 → ℝ) (hz : ContDiff ℝ (⊤ : ℕ∞) ζ) (hc : HasCompactSupport ζ) :
    ∃ K, LipschitzWith K (fun x : Space 3 => Real.exp ‖x‖ * ζ x) := by
  let t (x : Space 3) := Real.exp ‖x‖ * ζ x
  have ht : HasCompactSupport t := hc.mul_left
  have loc : LocallyLipschitz t := by
    let F (p : ℝ × ℝ) := Real.exp p.1 * p.2
    have hF : ContDiff ℝ 1 F := by dsimp [F]; fun_prop
    have hnorm : LipschitzWith 1 (norm : Space 3 → ℝ) := lipschitzWith_one_norm
    have hz1 : ContDiff ℝ 1 ζ := hz.of_le (by simp)
    have pair : LocallyLipschitz (fun x : Space 3 => (‖x‖,ζ x)) := hnorm.locallyLipschitz.prodMk hz1.locallyLipschitz
    change LocallyLipschitz (F ∘ (fun x : Space 3 => (‖x‖,ζ x)))
    exact hF.locallyLipschitz.comp pair
  exact loc.exists_lipschitzWith_of_hasCompactSupport ht

private lemma weak_gauged_basis {u : SpaceDHilbertSpace 3} (hu : u ∈ SobolevSubmodule 3 1)
    (he : ∀ i, formDerivative hu i = -atomicRadialMultiplier i u)
    (ζ : Space 3 → ℝ) (hz : ContDiff ℝ (⊤ : ℕ∞) ζ) (hc : HasCompactSupport ζ) (i : Fin 3) :
    (∫ x, ((Real.exp ‖x‖ * fderiv ℝ ζ x (Space.basis i) : ℝ) : ℂ) * u x) = 0 := by
  let t (x : Space 3) := Real.exp ‖x‖ * ζ x
  have ht : HasCompactSupport t := hc.mul_left
  obtain ⟨K,hK⟩ := exp_test_lipschitz ζ hz hc
  let ht₂ := (hK.continuous.memLp_of_hasCompactSupport (μ := volume) (p := 2) ht).ofReal (K := ℂ)
  let hd₂ := (hK.memLp_directional_fderiv ht (Space.basis i)).ofReal (K := ℂ)
  let v := ht₂.toLp _
  let d := hd₂.toLp _
  have hv : v ∈ SobolevSubmodule 3 1 := hK.memSobolev_one_of_hasCompactSupport ht
  have hD : IsFormDerivative v i d := isFormDerivative_of_compact_lipschitz hK ht i
  have h := inner_formDerivative hu hv i
  have hdf : d = formDerivative hv i := hD.unique (exists_formDerivative hv i).choose_spec
  rw [← hdf,he i,inner_neg_right,neg_neg] at h
  have il : Integrable (fun x => conj (d x) * u x) :=  (Lp.memLp d).star.integrable_mul (Lp.memLp u)
  have ir : Integrable (fun x => conj (v x) * atomicRadialMultiplier i u x) :=  (Lp.memLp v).star.integrable_mul (Lp.memLp (atomicRadialMultiplier i u))
  rw [inner_eq_integral_conj_mul,inner_eq_integral_conj_mul] at h
  rw [← sub_eq_zero,← integral_sub il ir] at h
  apply Eq.trans (integral_congr_ae _) h
  filter_upwards [ht₂.coeFn_toLp,hd₂.coeFn_toLp,atomicRadialMultiplier_ae i u,
    Measure.ae_ne volume (0 : Space 3)] with x ht' hd' hM hx
  change _ = star (d x) * u x - star (v x) * atomicRadialMultiplier i u x
  rw [show d x = _ from hd',show v x = _ from ht',hM]
  change _ = star ((fderiv ℝ t x (Space.basis i) : ℝ) : ℂ) * u x -
    star ((t x : ℝ) : ℂ) * _
  rw [show star ((fderiv ℝ t x (Space.basis i) : ℝ) : ℂ) = _ from Complex.conj_ofReal _,
    show star ((t x : ℝ) : ℂ) = _ from Complex.conj_ofReal _,exp_test_deriv ζ (hz.differentiable (by simp)) hx]
  dsimp only [t]
  push_cast
  ring

private lemma gauged_component_const {u : SpaceDHilbertSpace 3} (hu : u ∈ SobolevSubmodule 3 1)
    (he : ∀ i, formDerivative hu i = -atomicRadialMultiplier i u) (P : ℂ →L[ℝ] ℝ) :
    ∃ c : ℝ, (fun x => Real.exp ‖x‖ * P (u x)) =ᵐ[volume] fun _ => c := by
  let v (x : Space 3) := Real.exp ‖x‖ * P (u x)
  have loc : LocallyIntegrable v volume :=
    LocallyIntegrable.continuous_mul (Real.continuous_exp.comp continuous_norm)
      ((P.comp_memLp' (Lp.memLp u)).locallyIntegrable (by norm_num))
  apply ForMathlib.ae_const_of_zero_weakDeriv loc
  intro ζ hz hc w
  let D (x : Space 3) := fderiv ℝ ζ x
  have intD (a : Space 3) : Integrable fun x => v x * D x a := by
    have dc : Continuous (fun x => D x a) := (hz.continuous_fderiv (by simp)).clm_apply continuous_const
    have ds : HasCompactSupport (fun x => D x a) :=
      (hc.fderiv ℝ).comp_left (g := fun M : Space 3 →L[ℝ] ℝ => M a) rfl
    simpa only [smul_eq_mul,mul_comm] using loc.integrable_smul_left_of_hasCompactSupport dc ds
  have basis (i : Fin 3) : (∫ x, v x * D x (Space.basis i)) = 0 := by
    have hb := congrArg P (weak_gauged_basis hu he ζ hz hc i)
    let b (x : Space 3) := Real.exp ‖x‖ * D x (Space.basis i)
    have bi : Integrable fun x => b x • u x := by
      apply (Lp.memLp u).locallyIntegrable (by norm_num) |>.integrable_smul_left_of_hasCompactSupport
      · exact (Real.continuous_exp.comp continuous_norm).mul ((hz.continuous_fderiv (by simp)).clm_apply continuous_const)
      · exact ((hc.fderiv ℝ).comp_left (g := fun M : Space 3 →L[ℝ] ℝ => M (Space.basis i)) rfl).mul_left
    change P (∫ x, b x • u x) = P 0 at hb
    rw [← P.integral_comp_comm bi,map_zero] at hb
    convert hb using 1
    apply integral_congr_ae
    filter_upwards with x
    change v x * D x (Space.basis i) = P (b x • u x)
    rw [map_smul]
    dsimp only [v,b,smul_eq_mul]
    ring
  have expand (x : Space 3) : v x * D x w =
      ∑ i, Space.basis.repr w i * (v x * D x (Space.basis i)) := by
    conv_lhs => rw [← Space.basis.sum_repr w]
    simp only [map_sum,map_smul,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  change (∫ x, v x * D x w) = 0
  simp_rw [expand]
  rw [integral_finsetSum _ (fun i _ => (intD (Space.basis i)).const_mul _)]
  simp only [integral_const_mul,basis,mul_zero,Finset.sum_const_zero]

/-- Every H¹ state at the hydrogenic energy is a complex multiple of the
Slater orbital, including the zero state. -/
theorem atomic_ground_form_unique {u : SpaceDHilbertSpace 3} (hu : u ∈ SobolevSubmodule 3 1)
    (h : formKinetic hu + (∫ x, (molecule 1 ![0] (fun _ => 1)).potential x * ‖u x‖^2) = -(1/2)*‖u‖^2) :
    ∃ c : ℂ, ⇑u =ᵐ[volume] fun x => c * (slater 0 x : ℂ) := by
  obtain ⟨a,ha⟩ := gauged_component_const hu (atomic_ground_equations hu h) Complex.reCLM
  obtain ⟨b,hb⟩ := gauged_component_const hu (atomic_ground_equations hu h) Complex.imCLM
  refine ⟨⟨a,b⟩,?_⟩
  filter_upwards [ha,hb] with x hx hy
  change Real.exp ‖x‖ * (u x).re = a at hx
  change Real.exp ‖x‖ * (u x).im = b at hy
  rw [← hx,← hy]
  apply Complex.ext <;> simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero,zero_add,slater,Real.exp_neg] <;> field_simp

end QM.Dispersion
