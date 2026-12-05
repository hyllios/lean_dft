/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.GroundState.Inversion
import DFT.Continuum.Line.GroundState.HK.Neumann

/-!
# Distributional potentials on the unit ring

The real periodic Sobolev space is the closed subspace of the interval Sobolev space
with equal endpoint traces. Its strong dual acts on complex orbital densities.

## Main results

* `periodic_dual_form_bound` gives infinitesimal form boundedness for every periodic potential.
-/

noncomputable section

namespace DFT.Continuum.Torus.GroundState

open DFT.Continuum.Line.GroundState MeasureTheory Set SturmLiouville Filter Topology
open scoped InnerProductSpace

/-- Equal traces at the two ends of the interval model of the ring. -/
def periodicSpace : Submodule ℝ H1E :=
  (deltaH ⟨1, by simp⟩ - deltaH ⟨0, by simp⟩).ker

/-- Real distributional potentials with the periodic Sobolev test space. -/
abbrev RingDual := StrongDual ℝ periodicSpace

lemma periodic_iff (e : H1E) : e ∈ periodicSpace ↔ fnE e 1 = fnE e 0 := by
  change deltaH _ e - deltaH _ e = 0 ↔ _
  have hev (x : Icc (0 : ℝ) 1) : deltaH x e = fnE e x := by
    simpa using deltaH_toE x (h1N_fnE e)
  rw [hev, hev, sub_eq_zero]

/-- A real absolutely continuous periodic representative as a Sobolev test density. -/
def periodicRep {g : ℝ → ℝ} (hg : H1N g) (ht : g 1 = g 0) : periodicSpace :=
  ⟨toE hg, (periodic_iff _).2 (by simpa [fnE_toE, zero_le_one] using ht)⟩

lemma periodicRep_eval {g : ℝ → ℝ} (hg : H1N g) (ht : g 1 = g 0)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : fnE (periodicRep hg ht).val x = g x :=
  fnE_toE hg hx

lemma kinetic_integrable {f : ℝ → ℂ} (hf : PeriodicH1 f) :
    Integrable (fun x => ‖deriv f x‖ ^ 2) vol01 :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hf.kinetic

lemma ae_real_deriv {g : ℝ → ℝ} (hg : H1N g) :
    ∀ᵐ x ∂vol01, HasDerivAt g (deriv g x) x := by
  filter_upwards [ae_restrict_of_ae hg.1.ae_differentiableAt, ae_restrict_mem measurableSet_Ioo]
    with x hd hx
  exact (hd (by rw [uIcc_of_le zero_le_one]; exact Ioo_subset_Icc_self hx)).hasDerivAt

lemma ofReal_kinetic {u : ℝ → ℝ} (hu : H1N u) :
    (fun x => ‖deriv (fun t => (u t : ℂ)) x‖ ^ 2) =ᵐ[vol01] fun x => deriv u x ^ 2 := by
  filter_upwards [ae_real_deriv hu] with x hx
  simp [hx.ofReal_comp.deriv]

/-- A real periodic Sobolev function defines a complex trial orbital. -/
lemma ofRealH1 {u : ℝ → ℝ} (hu : H1N u) (ht : u 1 = u 0) :
    PeriodicH1 (fun t => (u t : ℂ)) :=
  ⟨Complex.ofRealCLM.lipschitzWith.comp_absolutelyContinuousOnInterval hu.1,
    congrArg Complex.ofReal ht,
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
      (hu.int_dsq.congr (ofReal_kinetic hu).symm)⟩

lemma norm_deriv_bound {f : ℝ → ℂ} (hf : PeriodicH1 f) :
    ∀ᵐ x ∂vol01, |deriv (fun t => ‖f t‖) x| ≤ ‖deriv f x‖ := by
  let g := fun t => ‖f t‖
  have hg := lipschitzWith_one_norm.comp_absolutelyContinuousOnInterval hf.ac
  filter_upwards [ae_restrict_of_ae (ac_ae_deriv hf.ac), ae_restrict_of_ae hg.ae_differentiableAt,
    ae_restrict_mem measurableSet_Ioo] with x hd hnorm hx
  have hi : x ∈ uIcc (0 : ℝ) 1 := by rw [uIcc_of_le zero_le_one]; exact Ioo_subset_Icc_self hx
  by_cases hz : f x = 0
  · have hm : IsLocalMin g x := Filter.Eventually.of_forall fun t => by
        change ‖f x‖ ≤ ‖f t‖; simp [hz]
    simpa [g] using (show |deriv g x| ≤ ‖deriv f x‖ by rw [hm.deriv_eq_zero, abs_zero]; positivity)
  have d1 := ((hnorm hi).hasDerivAt.pow 2).deriv
  have d2 := (hd hi).norm_sq.deriv
  change deriv (fun t => ‖f t‖ ^ 2) x = _ at d1 d2
  have he := d1.symm.trans d2
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Function.comp_apply] at he
  have he' : ‖f x‖ * deriv g x = inner ℝ (f x) (deriv f x) := by
    dsimp [g, Function.comp_def] at *
    linarith
  have hb := abs_real_inner_le_norm (f x) (deriv f x)
  rw [← he', abs_mul, abs_of_nonneg (norm_nonneg _)] at hb
  exact (mul_le_mul_iff_right₀ (norm_pos_iff.mpr hz)).mp hb

lemma orbitalNormH1 {f : ℝ → ℂ} (hf : PeriodicH1 f) : H1N (fun t => ‖f t‖) := by
  refine ⟨lipschitzWith_one_norm.comp_absolutelyContinuousOnInterval hf.ac,
    (kinetic_integrable hf).mono' ((measurable_deriv _).pow_const 2).aestronglyMeasurable ?_⟩
  filter_upwards [norm_deriv_bound hf] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  simpa only [sq_abs] using
    pow_le_pow_left₀ (abs_nonneg _) hx 2

/-- Pointwise squared modulus, represented in the periodic real Sobolev space. -/
def orbitalDensity {f : ℝ → ℂ} (hf : PeriodicH1 f) : periodicSpace :=
  periodicRep ((orbitalNormH1 hf).mul (orbitalNormH1 hf)) (by simp [hf.trace_eq])

lemma orbitalDensity_eval {f : ℝ → ℂ} (hf : PeriodicH1 f) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    fnE (orbitalDensity hf).val x = ‖f x‖ ^ 2 := by
  rw [orbitalDensity, periodicRep_eval _ _ hx, pow_two]

/-- Every periodic distributional potential has arbitrarily small relative kinetic form bound. -/
theorem periodic_dual_form_bound (V : RingDual) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : ℝ → ℂ) (hf : PeriodicH1 f),
      |V (orbitalDensity hf)| ≤ ε * (∫ x in (0 : ℝ)..1, ‖deriv f x‖ ^ 2) + C * ringMass f := by
  obtain ⟨w, hw, -⟩ := exists_extension_norm_eq periodicSpace V
  let a := 2 * ε
  have ha : 0 < a := by dsimp [a]; positivity
  let v : PotH := a⁻¹ • w
  refine ⟨a * cH v, mul_nonneg ha.le (cH_nonneg _), fun f hf => ?_⟩
  have h := mul_le_mul_of_nonneg_left (abs_v_sq_le v (orbitalNormH1 hf)) ha.le
  have hv : a * |v (sqE (orbitalNormH1 hf))| = |V (orbitalDensity hf)| := by
    rw [← hw (orbitalDensity hf)]
    change a * |a⁻¹ * w _| = |w _|
    rw [abs_mul, abs_of_pos (inv_pos.mpr ha), ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
    rfl
  rw [hv, integral_vol01] at h
  have hk : kinM (fun t => ‖f t‖) ≤ ∫ x in (0 : ℝ)..1, ‖deriv f x‖ ^ 2 := by
    rw [← integral_vol01]
    apply integral_mono_ae (orbitalNormH1 hf).int_dsq (kinetic_integrable hf)
    filter_upwards [norm_deriv_bound hf] with x hx
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hx 2
  unfold ringMass
  dsimp only [a] at h ⊢
  linarith [mul_le_mul_of_nonneg_left hk hε.le]

end DFT.Continuum.Torus.GroundState
