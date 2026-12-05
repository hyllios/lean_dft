/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.GroundState.SlaterKinetic
import DFT.Continuum.Torus.GroundState.SpinlessEnsemble
import DFT.Continuum.Torus.GroundState.OccupiedOrbitals

/-!
# Real occupied orbitals as complex spinless many-particle states

## Main results

* `exists_spinless_slater` realizes any real orthonormal periodic orbital family in
  the complex spinless form domain with exactly its one-body density and energy.
-/

noncomputable section

namespace DFT.Continuum.Torus.GroundState

open Set AddCircle MeasureTheory ForMathlib UnitAddTorus SturmLiouville Complex
open DFT.Continuum.Line.GroundState QM.ManyBody.Torus.Ring
open scoped InnerProductSpace

private def complexOrbital (e : periodicSpace) : C(UnitAddCircle, ℂ) :=
  ⟨fun x => (circleField e x : ℂ), continuous_ofReal.comp (circleField e).continuous⟩

private lemma orbital_lift (e : periodicSpace) :
    ⇑(complexOrbital e) = liftIoc 1 0 (fun t => (fnE e.val t : ℂ)) := by
  funext x
  obtain ⟨t, ht, rfl⟩ := eq_coe_Ioc x
  change (circleField e (t : UnitAddCircle) : ℂ) = _
  rw [circleField_eval _ (Ioc_subset_Icc_self ht), liftIoc_zero_coe_apply (f := fun t => (fnE e.val t : ℂ)) ht]

/-- Every orthonormal occupied real orbital family yields a normalized spinless
Slater wavefunction, with the same trace energy simultaneously for all potentials. -/
theorem exists_spinless_slater {n : ℕ} (e : Fin (n + 1) → periodicSpace)
    (ho : Orthonormal ℝ (fun i => JE (e i).val)) :
    ∃ u : SpinlessState n, u.density = ∑ i, periodicProduct (e i) (e i) ∧
      ∀ v : RingDual, u.energy v = ∑ i, orbitalForm v (e i) (e i) := by
  let a (i : Fin (n + 1)) (t : ℝ) : ℂ := fnE (e i).val t
  have reg (i) : PeriodicH1 (a i) :=
    ofRealH1 (h1N_fnE (e i).val) ((periodic_iff _).1 (e i).prop)
  let f (i : Fin (n + 1)) : CircleL2 := (complexOrbital (e i)).toLp 2 haarAddCircle ℂ
  have hf i : ⇑(f i) =ᵐ[haarAddCircle] liftIoc 1 0 (a i) :=
    (ContinuousMap.coeFn_toLp haarAddCircle (complexOrbital (e i))).trans
      (Filter.EventuallyEq.of_eq (orbital_lift _))
  have ortho : Orthonormal ℂ f := by
    apply orthonormal_iff_ite.mpr
    intro i j
    rw [L2.inner_def, integral_period_cover]
    have pull i := (period_cover.quasiMeasurePreserving.ae_eq_comp (hf i)).trans (lifted_ae (a i))
    have h : (∫ x, inner ℂ ((f i) (x : UnitAddCircle)) ((f j) (x : UnitAddCircle)) ∂vol01) =
        ((inner ℝ (JE (e i).val) (JE (e j).val) : ℝ) : ℂ) := by
      rw [inner_JE, ← integral_complex_ofReal]
      apply integral_congr_ae
      filter_upwards [pull i, pull j] with t hi hj
      change f i (t : UnitAddCircle) = a i t at hi
      change f j (t : UnitAddCircle) = a j t at hj
      simp [hi, hj, a, RCLike.inner_apply', mul_comm]
    rw [h, orthonormal_iff_ite.mp ho i j]
    split <;> simp
  have dm i : MemLp (liftIoc 1 0 (deriv (a i))) 2 haarAddCircle :=
    lift_mem ((memLp_two_iff_integrable_sq_norm (measurable_deriv _).aestronglyMeasurable).2
      (kinetic_integrable (reg i)))
  let d i : CircleL2 := (dm i).toLp _
  have hd i : ⇑(d i) =ᵐ[haarAddCircle] liftIoc 1 0 (deriv (a i)) := (dm i).coeFn_toLp
  have derivs i k : fourierCoeff (d i) k = 2 * Real.pi * I * k * fourierCoeff (f i) k := by
    rw [fourierCoeff_congr_ae (hd i), fourierCoeff_congr_ae (hf i)]
    exact orbital_fourier_derivative (reg i) k
  obtain ⟨hr, hk⟩ := spinless_slater_kinetic f d ortho derivs
  have hnorm i : ‖d i‖ ^ 2 = ‖(e i).val.snd‖ ^ 2 := by
    rw [← circle_norm_sq, integral_period_cover, ← kinM_fnE]
    apply integral_congr_ae
    have H := (period_cover.quasiMeasurePreserving.ae_eq_comp (hd i)).trans (lifted_ae (deriv (a i)))
    filter_upwards [H, ofReal_kinetic (h1N_fnE (e i).val)] with t h₁ h₂
    exact (congrArg (fun z : ℂ => ‖z‖ ^ 2) h₁).trans h₂
  let ψ := ringSlater f
  have dens := spinless_slater_density f ortho
  have mass := integral_totalDensity (fun _ : Unit => ψ)
  rw [integral_congr_ae dens, integral_finsetSum _ (fun i _ =>
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (f i))).mp (Lp.memLp (f i)))] at mass
  simp only [circle_norm_sq, ortho.1, one_pow, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, Fintype.card_unit, Nat.cast_one, one_mul] at mass
  have hn : ‖ψ‖ = 1 := by
    have h : 0 < (n + 1 : ℕ) := Nat.succ_pos _
    have h' : (0 : ℝ) < (n + 1 : ℕ) := by exact_mod_cast h
    have he : ‖ψ‖ ^ 2 = 1 := mul_left_cancel₀ h'.ne' (mass.symm.trans (mul_one _).symm)
    nlinarith [norm_nonneg ψ]
  let u : SpinlessState n := ⟨ψ, hr, hn, fun σ => by
    have h := (perm_preserving σ).quasiMeasurePreserving.ae_eq_comp (ringSlater_ae f)
    filter_upwards [h, ringSlater_ae f] with x h₁ h₂
    exact h₁.trans ((ringDet_permute _ _ _).trans (congrArg (_ * ·) h₂.symm))⟩
  let ρ := ∑ i, periodicProduct (e i) (e i)
  have heval {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : fnE ρ.val t = ∑ i, fnE (e i).val t ^ 2 := by
    let L := (deltaH ⟨t, ht⟩).comp periodicSpace.subtypeL
    have Lval (z : periodicSpace) : L z = fnE z.val t := by
      change deltaH ⟨t, ht⟩ z.val = _
      simpa using deltaH_toE ⟨t, ht⟩ (h1N_fnE z.val)
    rw [← Lval, show L ρ = _ from map_sum L _ _]
    exact Finset.sum_congr rfl fun i _ =>
      (Lval _).trans (by simpa [periodicProduct, sq] using fnE_dE2 (e i).val (e i).val ht)
  have hu : u.density = ρ := by
    have H := (totalDensityRep_ae (fun _ : Unit => ψ) (fun _ => hr)).trans
      (period_cover.quasiMeasurePreserving.ae_eq_comp dens)
    have pull i := (period_cover.quasiMeasurePreserving.ae_eq_comp (hf i)).trans (lifted_ae (a i))
    have eq : fnE u.density.val =ᵐ[vol01] fnE ρ.val := by
      filter_upwards [H, ae_all_iff.mpr pull, ae_restrict_mem measurableSet_Ioo] with t hh h ht
      rw [show fnE u.density.val t = _ from hh, heval (Ioo_subset_Icc_self ht)]
      apply Finset.sum_congr rfl
      intro i _
      change ‖f i (t : UnitAddCircle)‖ ^ 2 = _
      rw [show f i (t : UnitAddCircle) = a i t from h i]
      simp [a]
    apply Subtype.ext
    apply JE_injective
    exact Lp.ext ((JE_ae _).trans (eq.trans (JE_ae _).symm))
  refine ⟨u, hu, fun v => ?_⟩
  change spinorKinetic _ _ + v u.density = _
  rw [hu, hk, show v ρ = _ from map_sum v _ _]
  simp only [hnorm, orbitalForm_apply, real_inner_self_eq_norm_sq, Finset.sum_add_distrib]

end DFT.Continuum.Torus.GroundState
