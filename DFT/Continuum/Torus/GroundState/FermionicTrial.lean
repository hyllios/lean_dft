/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.GroundState.HarrimanFamily
import DFT.Continuum.Torus.GroundState.SpinSlater

/-!
# Fermionic trial states for prescribed densities on the unit ring

## Main results

* `trialPhase_eq` identifies the phase coordinate with the cumulative prescribed density.
* `fermionic_density_realization` constructs a normalized spin-up Slater determinant in
  the periodic spinor form domain. Its density is the prescribed density almost everywhere,
  with a kinetic bound affine in the kinetic energy of its square root.
-/

noncomputable section

namespace DFT.Continuum.Torus.GroundState

open MeasureTheory Set AddCircle ForMathlib SturmLiouville DFT.Continuum.Line.GroundState
open QM.ManyBody.Torus.Ring

def normalizedRoot (N : ℕ) (u : C(UnitAddCircle, ℝ)) (t : ℝ) : ℝ :=
  (Real.sqrt N)⁻¹ * u (t : UnitAddCircle)

private lemma root_sq {ρ : UnitAddCircle → ℝ} {u : C(UnitAddCircle, ℝ)}
    (hρ : 0 ≤ᵐ[haarAddCircle] ρ) (hr : ⇑u =ᵐ[haarAddCircle] fun x => √(ρ x)) :
    (fun x => u x ^ 2) =ᵐ[haarAddCircle] ρ := by
  filter_upwards [hρ, hr] with x hx he
  exact (congrArg (· ^ 2) he).trans (Real.sq_sqrt hx)

theorem trialPhase_eq (N : ℕ) {ρ : UnitAddCircle → ℝ} {u : C(UnitAddCircle, ℝ)}
    (hρ : 0 ≤ᵐ[haarAddCircle] ρ) (hr : ⇑u =ᵐ[haarAddCircle] fun x => √(ρ x))
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    cumF (normalizedRoot N u) x = (N : ℝ)⁻¹ * ∫ t in (0 : ℝ)..x, ρ (t : UnitAddCircle) := by
  simp only [cumF, normalizedRoot, mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg N),
    intervalIntegral.integral_const_mul]
  congr 1
  rw [intervalIntegral.integral_of_le hx.1, intervalIntegral.integral_of_le hx.1]
  apply integral_congr_ae
  have he := period_cover.quasiMeasurePreserving.ae_eq_comp (root_sq hρ hr)
  change (fun t : ℝ => u (t : UnitAddCircle) ^ 2) =ᵐ[volume.restrict (Ioo 0 1)]
    (fun t => ρ (t : UnitAddCircle)) at he
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc] at he
  exact he.filter_mono (ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right hx.2) le_rfl))

/-- The nonnegative density is specified up to Haar-a.e. equality. Its square root is given
by its continuous periodic Sobolev representative. Particle number is `n + 1`. -/
theorem fermionic_density_realization (n : ℕ) (spin : ℕ := 1) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ (ρ : UnitAddCircle → ℝ) (u : C(UnitAddCircle, ℝ)),
      0 ≤ᵐ[haarAddCircle] ρ → (∫ x, ρ x ∂haarAddCircle) = (n + 1 : ℕ) →
      ⇑u =ᵐ[haarAddCircle] (fun x => √(ρ x)) → H1N (fun t : ℝ => u (t : UnitAddCircle)) →
      let φ (i : Fin (n + 1)) := harrimanOrbital (normalizedRoot (n + 1) u) (i : ℕ)
      let a (i : Fin (n + 1)) := liftIoc 1 0 (φ i)
      (∀ i, PeriodicH1 (φ i)) ∧ ∃ f : Fin (n + 1) → CircleL2, Orthonormal ℂ f ∧
        (∀ i, ⇑(f i) =ᵐ[haarAddCircle] a i) ∧
        let ψ := polarizedWithSpin (spin := spin) (ringSlater f)
        (∀ s, ⇑(ψ s) =ᵐ[torusMeasure _] polarizedDetWithSpin a s) ∧
        (∀ (s : Fin (n + 1) → Fin (spin + 1)) x (σ : Equiv.Perm (Fin (n + 1))), polarizedDetWithSpin a (s ∘ σ) (x ∘ σ) =
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * polarizedDetWithSpin a s x) ∧
        (∑ s, ‖ψ s‖ ^ 2) = 1 ∧ totalDensity ψ =ᵐ[haarAddCircle] ρ ∧
        ∃ hp : ∀ s, MemWs 1 (ψ s),
          spinorKinetic ψ hp ≤ A + B * kinM (fun t : ℝ => u (t : UnitAddCircle)) := by
  let N := n + 1
  let C := (N : ℝ) * (N.factorial : ℝ) ^ 2 * familyBound N
  have hC : 0 ≤ C := mul_nonneg (by positivity) (familyBound_nonneg N)
  refine ⟨C, C, hC, hC, fun ρ u hρ hm hr hu => ?_⟩
  let c := (Real.sqrt N)⁻¹
  let U (t : ℝ) := u (t : UnitAddCircle)
  let g := normalizedRoot N u
  have hN : (1 : ℝ) ≤ N := by dsimp [N]; exact_mod_cast Nat.succ_pos n
  have hNp : (0 : ℝ) < N := by linarith
  have hc : c ^ 2 * N = 1 := by simp [c, inv_pow, Real.sq_sqrt hNp.le, hNp.ne']
  have hc1 : c ^ 2 ≤ 1 := by nlinarith [mul_nonneg (sq_nonneg c) (sub_nonneg.mpr hN)]
  have deriv_sq : (fun t => deriv g t ^ 2) = fun t => c ^ 2 * deriv U t ^ 2 := by
    funext t
    change deriv (fun s => c * U s) t ^ 2 = _
    rw [deriv_const_mul_field', mul_pow]
  have hg : H1N g := by
    refine ⟨hu.1.const_mul c, ?_⟩
    rw [deriv_sq]
    exact hu.int_dsq.const_mul (c ^ 2)
  have hcU : Continuous U := u.continuous.comp (AddCircle.continuous_mk' 1)
  have hgc : Continuous g := continuous_const.mul hcU
  have hgt : g 1 = g 0 := by simp [g, normalizedRoot, AddCircle.coe_period]
  have hgM : (∫ t, g t ^ 2 ∂vol01) = 1 := by
    have huM := (integral_period_cover (fun x => u x ^ 2)).symm.trans
      ((integral_congr_ae (root_sq hρ hr)).trans hm)
    simpa only [g, normalizedRoot, mul_pow, integral_const_mul, huM] using hc
  have hU : 0 ≤ kinM U := integral_nonneg fun _ => sq_nonneg _
  have hgK : kinM g ≤ kinM U := by
    calc kinM g = c ^ 2 * kinM U := by rw [kinM, deriv_sq, integral_const_mul, kinM]
         _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right hc1 hU
  obtain ⟨f, d, ho, ha, hd, hb⟩ := harriman_family N hg hgc hgt hgM
  let ψ := polarizedWithSpin (spin := spin) (ringSlater f)
  let q (x : UnitAddCircle) := (c * u x) ^ 2
  have hq (i : Fin N) : (fun x => ‖f i x‖ ^ 2) =ᵐ[haarAddCircle] q := by
    filter_upwards [ha i] with x hx
    obtain ⟨t, ht, rfl⟩ := eq_coe_Ioc x
    rw [hx, liftIoc_zero_coe_apply ht]
    have he : ‖fourier (i : ℤ) ((cumF g t : ℝ) : UnitAddCircle)‖ = 1 := Circle.norm_coe _
    simp only [harrimanOrbital, norm_mul, he, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rfl
  have hden : totalDensity ψ =ᵐ[haarAddCircle] ρ := by
    apply (polarized_density (spin := spin) _ (slater_coord_density f ho hq)).trans
    filter_upwards [root_sq hρ hr] with x hx
    change (N : ℝ) * (c * u x) ^ 2 = ρ x
    rw [mul_pow, ← mul_assoc, mul_comm (N : ℝ), hc, one_mul, hx]
  have hnorm := (integral_totalDensity ψ).symm.trans ((integral_congr_ae hden).trans hm)
  change (N : ℝ) * _ = (N : ℝ) at hnorm
  have hg0 : 0 ≤ kinM g := integral_nonneg fun _ => sq_nonneg _
  have hK : 0 ≤ familyBound N * (1 + kinM g) := mul_nonneg (familyBound_nonneg _) (by linarith)
  obtain ⟨hp, hT⟩ := polarized_form (spin := spin) _ (ringSlater_derivative f d ho hd hK hb)
  refine ⟨fun i => (harriman_regular hg hgc hgt hgM (i : ℕ)).1, f, ho, ha,
    polarized_ae ha, polarizedDet_permute _, (mul_eq_left₀ hNp.ne').mp hnorm, hden, hp, hT.trans ?_⟩
  calc
    _ = C * (1 + kinM g) := by dsimp only [C, N]; ring
    _ ≤ C * (1 + kinM U) := by gcongr
    _ = _ := by ring

end DFT.Continuum.Torus.GroundState
