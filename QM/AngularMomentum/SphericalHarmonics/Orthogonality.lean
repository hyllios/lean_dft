/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import ForMathlib.Analysis.SphereIntegral
import QM.AngularMomentum.Schwartz
import QM.AngularMomentum.SphericalHarmonics.Restriction

/-!
# `L²(S², σ)` orthogonality of spherical harmonics

Stage B of spherical harmonics (A4++). For homogeneous polynomials `p ∈ P_l`, `q ∈ P_{l'}`, polar
coordinates factor the `L²(ℝ³)` inner product of the Schwartz functions
`gaussPoly p = p e^{-|x|²/2}` and `gaussPoly q = q e^{-|x|²/2}` into a strictly positive radial
Gaussian moment `∫_{0}^∞ r^{l + l' + 2} e^{-r²} dr > 0` times the sphere integral
`∫_{S²} conj(p) q dσ`.

Because Physlib's `𝐋²` and `𝐋_z` are symmetric on Schwartz functions, harmonic polynomials with
distinct degrees `l ≠ l'` or distinct `L_z` eigenvalues `m ≠ m'` are orthogonal on `S²`. The same
factorisation yields the adjointness `⟨L₊ p, q⟩_{S²} = ⟨p, L₋ q⟩_{S²}` on `harmonic l`.

## Main results

* `QM.AngularMomentum.SphericalHarmonics.inner_gaussPoly_eq_radial_mul_sphere`: polar factorisation
  of `⟨p e^{-|x|²/2}, q e^{-|x|²/2}⟩_{L²(ℝ³)}`.
* `QM.AngularMomentum.SphericalHarmonics.harmonic_sphere_orthogonal`: orthogonality for `l ≠ l'`
  (Axler–Bourdon–Ramey, Prop. 5.9).
* `QM.AngularMomentum.SphericalHarmonics.Lz_eigen_sphere_orthogonal`: orthogonality for `m ≠ m'`.
* `QM.AngularMomentum.SphericalHarmonics.sphere_inner_Lp_eq_Lm`, `sphere_inner_Lm_eq_Lp`: ladder
  adjointness on `S²`.
-/

namespace QM.AngularMomentum.SphericalHarmonics

open MeasureTheory MvPolynomial Complex QuantumMechanics SchwartzMap Constants
open SpaceDHilbertSpace SchwartzSubmodule
open scoped InnerProductSpace

/-- Polar factorisation of the `L²(Space 3)` inner product of `gaussPoly p` and `gaussPoly q`
for homogeneous polynomials `p ∈ P_l`, `q ∈ P_{l'}`. -/
theorem inner_gaussPoly_eq_radial_mul_sphere {l l' : ℕ} {p q : Poly3}
    (hp : p ∈ homogeneousSubmodule (Fin 3) ℂ l) (hq : q ∈ homogeneousSubmodule (Fin 3) ℂ l') :
    ⟪(schwartzEquiv volume (gaussPoly p) : SpaceDHilbertSpace 3),
        schwartzEquiv volume (gaussPoly q)⟫_ℂ =
      ((∫ r in Set.Ioi (0 : ℝ), r ^ (l + l' + 2) * Real.exp (-r ^ 2) : ℝ) : ℂ) *
        ∫ ω : S2, starRingEnd ℂ (sphRestrict p ω) * sphRestrict q ω ∂σ := by
  have hp' : p.IsHomogeneous l := (mem_homogeneousSubmodule l p).mp hp
  have hq' : q.IsHomogeneous l' := (mem_homogeneousSubmodule l' q).mp hq
  -- Express the `L²` inner product as the integral over `Space 3`.
  rw [L2.inner_def]
  have hae : (fun x : Space 3 =>
        ⟪((schwartzEquiv volume (gaussPoly p) : SpaceDHilbertSpace 3) : Space 3 → ℂ) x,
          ((schwartzEquiv volume (gaussPoly q) : SpaceDHilbertSpace 3) : Space 3 → ℂ) x⟫_ℂ)
      =ᵐ[volume] fun x : Space 3 => starRingEnd ℂ (gaussPoly p x) * gaussPoly q x := by
    filter_upwards [schwartzEquiv_coe_ae (gaussPoly p), schwartzEquiv_coe_ae (gaussPoly q)]
      with x hxp hxq
    rw [hxp, hxq, RCLike.inner_apply']
  have hint_L2 : Integrable
      (fun x : Space 3 =>
        ⟪((schwartzEquiv volume (gaussPoly p) : SpaceDHilbertSpace 3) : Space 3 → ℂ) x,
         ((schwartzEquiv volume (gaussPoly q) : SpaceDHilbertSpace 3) : Space 3 → ℂ) x⟫_ℂ) volume :=
    L2.integrable_inner _ _
  have hint :
      Integrable (fun x : Space 3 => starRingEnd ℂ (gaussPoly p x) * gaussPoly q x) volume :=
    hint_L2.congr hae
  rw [integral_congr_ae hae, Space.integral_volume_eq_spherical_integral _ hint]
  -- Evaluate the integrand on `r • ω` using homogeneity and `e^{-r²/2} * e^{-r²/2} = e^{-r²}`.
  have hinner : ∀ ω : S2,
      (∫ r : Set.Ioi (0 : ℝ),
        (r.1 ^ (3 - 1)) • (starRingEnd ℂ (gaussPoly p (r.1 • ω.1)) * gaussPoly q (r.1 • ω.1))
        ∂(Measure.comap Subtype.val volume)) =
      ((∫ r in Set.Ioi (0 : ℝ), r ^ (l + l' + 2) * Real.exp (-r ^ 2) : ℝ) : ℂ) *
        (starRingEnd ℂ (sphRestrict p ω) * sphRestrict q ω) := by
    intro ω
    have hpt : ∀ r : Set.Ioi (0 : ℝ),
        (r.1 ^ (3 - 1)) • (starRingEnd ℂ (gaussPoly p (r.1 • ω.1)) * gaussPoly q (r.1 • ω.1)) =
        (((r.1 ^ (l + l' + 2) * Real.exp (-r.1 ^ 2) : ℝ) : ℂ)) *
          (starRingEnd ℂ (sphRestrict p ω) * sphRestrict q ω) := by
      intro r
      have hnorm : ‖r.1 • ω.1‖ = r.1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos r.2, mem_sphere_zero_iff_norm.mp ω.2, mul_one]
      rw [gaussPoly_apply, gaussPoly_apply, eval_space_smul_of_isHomogeneous hp',
        eval_space_smul_of_isHomogeneous hq', gauss_apply, hnorm]
      simp only [Nat.reduceSub, Complex.real_smul, map_mul, map_pow, Complex.conj_ofReal,
        sphRestrict_apply]
      have hexp : Real.exp (-2⁻¹ * r.1 ^ 2) * Real.exp (-2⁻¹ * r.1 ^ 2) = Real.exp (-r.1 ^ 2) := by
        rw [← Real.exp_add]
        congr 1; ring
      have hexpC : (Real.exp (-2⁻¹ * r.1 ^ 2) : ℂ) * (Real.exp (-2⁻¹ * r.1 ^ 2) : ℂ) =
          (Real.exp (-r.1 ^ 2) : ℂ) := by
        rw [← Complex.ofReal_mul, hexp]
      rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_pow]
      calc (r.1 : ℂ) ^ 2 *
            ((r.1 : ℂ) ^ l * starRingEnd ℂ (eval (fun i => (ω.1 i : ℂ)) p) *
              (Real.exp (-2⁻¹ * r.1 ^ 2) : ℂ) *
              ((r.1 : ℂ) ^ l' * eval (fun i => (ω.1 i : ℂ)) q *
                (Real.exp (-2⁻¹ * r.1 ^ 2) : ℂ)))
          = ((r.1 : ℂ) ^ 2 * (r.1 : ℂ) ^ l * (r.1 : ℂ) ^ l' *
              ((Real.exp (-2⁻¹ * r.1 ^ 2) : ℂ) * (Real.exp (-2⁻¹ * r.1 ^ 2) : ℂ))) *
            (starRingEnd ℂ (eval (fun i => (ω.1 i : ℂ)) p) * eval (fun i => (ω.1 i : ℂ)) q) := by
            ring
        _ = (r.1 : ℂ) ^ (l + l' + 2) * (Real.exp (-r.1 ^ 2) : ℂ) *
            (starRingEnd ℂ (eval (fun i => (ω.1 i : ℂ)) p) * eval (fun i => (ω.1 i : ℂ)) q) := by
            rw [hexpC, pow_add, pow_add]; ring
    simp_rw [hpt, integral_mul_const]
    congr 1
    rw [integral_subtype_comap measurableSet_Ioi
      (fun r : ℝ => ((r ^ (l + l' + 2) * Real.exp (-r ^ 2) : ℝ) : ℂ))]
    exact Complex.ofRealCLM.integral_comp_comm
      (ForMathlib.integrableOn_Ioi_pow_mul_exp_neg_sq (l + l' + 2))
  simp_rw [hinner, integral_const_mul]

/-- **Orthogonality of distinct degrees** (Axler–Bourdon–Ramey, Prop. 5.9):
harmonic polynomials of distinct degrees `l ≠ l'` are orthogonal in `L²(S², σ)`. -/
theorem harmonic_sphere_orthogonal {l l' : ℕ} (hll' : l ≠ l') {p q : Poly3}
    (hp : p ∈ harmonic l) (hq : q ∈ harmonic l') :
    ∫ ω : S2, starRingEnd ℂ (sphRestrict p ω) * sphRestrict q ω ∂σ = 0 := by
  have hsym := angularMomentumSqr_inner (gaussPoly p) (gaussPoly q)
  rw [angularMomentumSqr_gaussPoly hp, angularMomentumSqr_gaussPoly hq] at hsym
  simp only [map_smul, Submodule.coe_smul, inner_smul_left, inner_smul_right,
    map_mul, map_pow, map_add, map_natCast, map_one, Complex.conj_ofReal] at hsym
  have hcoeff : ((ℏ : ℂ) ^ 2 * ((l : ℂ) * ((l : ℂ) + 1))) ≠
      ((ℏ : ℂ) ^ 2 * ((l' : ℂ) * ((l' : ℂ) + 1))) := by
    intro heq
    have h1 : (l : ℂ) * ((l : ℂ) + 1) = (l' : ℂ) * ((l' : ℂ) + 1) :=
      mul_left_cancel₀ (pow_ne_zero 2 ℏ_ofReal_ne_zero) heq
    have h2 : l * (l + 1) = l' * (l' + 1) := by exact_mod_cast h1
    apply hll'
    nlinarith
  have h0 : ⟪(schwartzEquiv volume (gaussPoly p) : SpaceDHilbertSpace 3),
      schwartzEquiv volume (gaussPoly q)⟫_ℂ = 0 := by
    have hsub : (((ℏ : ℂ) ^ 2 * ((l : ℂ) * ((l : ℂ) + 1))) -
        ((ℏ : ℂ) ^ 2 * ((l' : ℂ) * ((l' : ℂ) + 1)))) *
        ⟪(schwartzEquiv volume (gaussPoly p) : SpaceDHilbertSpace 3),
          schwartzEquiv volume (gaussPoly q)⟫_ℂ = 0 := by
      linear_combination hsym
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hcoeff)
  rw [inner_gaussPoly_eq_radial_mul_sphere hp.1 hq.1] at h0
  have hrad_ne : ((∫ r in Set.Ioi (0 : ℝ), r ^ (l + l' + 2) * Real.exp (-r ^ 2) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (ForMathlib.integral_Ioi_pow_mul_exp_neg_sq_pos (l + l' + 2)).ne'
  exact (mul_eq_zero.mp h0).resolve_left hrad_ne

/-- **Orthogonality of distinct `L_z` eigenvalues**:
harmonic `L_z` eigenvectors with distinct integer eigenvalues `m ≠ m'` are orthogonal in
`L²(S², σ)`. -/
theorem Lz_eigen_sphere_orthogonal {l l' : ℕ} {m m' : ℤ} (hmm' : m ≠ m') {p q : Poly3}
    (hp : p ∈ harmonic l) (hq : q ∈ harmonic l')
    (hpm : Lz p = (m : ℂ) • p) (hqm : Lz q = (m' : ℂ) • q) :
    ∫ ω : S2, starRingEnd ℂ (sphRestrict p ω) * sphRestrict q ω ∂σ = 0 := by
  have hsym := angularMomentumCLM_inner (d := 3) 0 1 (gaussPoly p) (gaussPoly q)
  have hzp : 𝐋 0 1 (gaussPoly p) = ((ℏ : ℂ) * (m : ℂ)) • gaussPoly p := by
    change angularMomentumOperator3D 2 (gaussPoly p) = _
    rw [angularMomentum_gaussPoly_z, hpm, map_smul, smul_smul]
  have hzq : 𝐋 0 1 (gaussPoly q) = ((ℏ : ℂ) * (m' : ℂ)) • gaussPoly q := by
    change angularMomentumOperator3D 2 (gaussPoly q) = _
    rw [angularMomentum_gaussPoly_z, hqm, map_smul, smul_smul]
  rw [hzp, hzq] at hsym
  simp only [map_smul, Submodule.coe_smul, inner_smul_left, inner_smul_right,
    map_mul, Complex.conj_ofReal, map_intCast] at hsym
  have hcoeff : (ℏ : ℂ) * (m : ℂ) ≠ (ℏ : ℂ) * (m' : ℂ) := by
    intro heq
    have h1 : (m : ℂ) = (m' : ℂ) := mul_left_cancel₀ ℏ_ofReal_ne_zero heq
    exact hmm' (by exact_mod_cast h1)
  have h0 : ⟪(schwartzEquiv volume (gaussPoly p) : SpaceDHilbertSpace 3),
      schwartzEquiv volume (gaussPoly q)⟫_ℂ = 0 := by
    have hsub : ((ℏ : ℂ) * (m : ℂ) - (ℏ : ℂ) * (m' : ℂ)) *
        ⟪(schwartzEquiv volume (gaussPoly p) : SpaceDHilbertSpace 3),
          schwartzEquiv volume (gaussPoly q)⟫_ℂ = 0 := by
      linear_combination hsym
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hcoeff)
  rw [inner_gaussPoly_eq_radial_mul_sphere hp.1 hq.1] at h0
  have hrad_ne : ((∫ r in Set.Ioi (0 : ℝ), r ^ (l + l' + 2) * Real.exp (-r ^ 2) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (ForMathlib.integral_Ioi_pow_mul_exp_neg_sq_pos (l + l' + 2)).ne'
  exact (mul_eq_zero.mp h0).resolve_left hrad_ne

/-- **Ladder adjointness on `S²`**: `⟨L₊ p, q⟩_{S²} = ⟨p, L₋ q⟩_{S²}` for `p, q ∈ harmonic l`. -/
theorem sphere_inner_Lp_eq_Lm {l : ℕ} {p q : Poly3} (hp : p ∈ harmonic l) (hq : q ∈ harmonic l) :
    ∫ ω : S2, starRingEnd ℂ (sphRestrict (Lp p) ω) * sphRestrict q ω ∂σ =
      ∫ ω : S2, starRingEnd ℂ (sphRestrict p ω) * sphRestrict (Lm q) ω ∂σ := by
  have hx := angularMomentumCLM_inner (d := 3) 1 2 (gaussPoly p) (gaussPoly q)
  have hy := angularMomentumCLM_inner (d := 3) 2 0 (gaussPoly p) (gaussPoly q)
  have hpm : ⟪(schwartzEquiv volume (angularMomentumRaisingCLM (gaussPoly p)) :
        SpaceDHilbertSpace 3), schwartzEquiv volume (gaussPoly q)⟫_ℂ =
      ⟪(schwartzEquiv volume (gaussPoly p) : SpaceDHilbertSpace 3),
        schwartzEquiv volume (angularMomentumLoweringCLM (gaussPoly q))⟫_ℂ := by
    rw [angularMomentumRaisingCLM, angularMomentumLoweringCLM]
    simp only [add_apply, sub_apply, smul_apply, map_add, map_sub, map_smul,
      Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul,
      inner_add_left, inner_sub_right, inner_smul_left, inner_smul_right,
      Complex.conj_I]
    change ⟪(schwartzEquiv volume (𝐋 1 2 (gaussPoly p)) : SpaceDHilbertSpace 3),
        schwartzEquiv volume (gaussPoly q)⟫_ℂ +
      (-I) * ⟪(schwartzEquiv volume (𝐋 2 0 (gaussPoly p)) : SpaceDHilbertSpace 3),
        schwartzEquiv volume (gaussPoly q)⟫_ℂ =
      ⟪(schwartzEquiv volume (gaussPoly p) : SpaceDHilbertSpace 3),
        schwartzEquiv volume (𝐋 1 2 (gaussPoly q))⟫_ℂ -
      I * ⟪(schwartzEquiv volume (gaussPoly p) : SpaceDHilbertSpace 3),
        schwartzEquiv volume (𝐋 2 0 (gaussPoly q))⟫_ℂ
    rw [hx, hy]
    ring
  rw [raising_gaussPoly, lowering_gaussPoly] at hpm
  simp only [map_smul, Submodule.coe_smul, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal] at hpm
  have hG := mul_left_cancel₀ ℏ_ofReal_ne_zero hpm
  rw [inner_gaussPoly_eq_radial_mul_sphere (L_mem_harmonic hp).1.1 hq.1,
    inner_gaussPoly_eq_radial_mul_sphere hp.1 (L_mem_harmonic hq).2.1.1] at hG
  have hrad_ne : ((∫ r in Set.Ioi (0 : ℝ), r ^ (l + l + 2) * Real.exp (-r ^ 2) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (ForMathlib.integral_Ioi_pow_mul_exp_neg_sq_pos (l + l + 2)).ne'
  exact mul_left_cancel₀ hrad_ne hG

/-- **Ladder adjointness on `S²`**: `⟨L₋ p, q⟩_{S²} = ⟨p, L₊ q⟩_{S²}` for `p, q ∈ harmonic l`. -/
theorem sphere_inner_Lm_eq_Lp {l : ℕ} {p q : Poly3} (hp : p ∈ harmonic l) (hq : q ∈ harmonic l) :
    ∫ ω : S2, starRingEnd ℂ (sphRestrict (Lm p) ω) * sphRestrict q ω ∂σ =
      ∫ ω : S2, starRingEnd ℂ (sphRestrict p ω) * sphRestrict (Lp q) ω ∂σ := by
  have h := congrArg (starRingEnd ℂ) (sphere_inner_Lp_eq_Lm hq hp)
  rw [← integral_conj, ← integral_conj] at h
  have h1 : ∀ f g : S2 → ℂ,
      (fun ω => starRingEnd ℂ (starRingEnd ℂ (f ω) * g ω)) =
        fun ω => starRingEnd ℂ (g ω) * f ω := fun f g => by
    funext ω
    simp [mul_comm]
  rw [h1, h1] at h
  exact h.symm

end QM.AngularMomentum.SphericalHarmonics
