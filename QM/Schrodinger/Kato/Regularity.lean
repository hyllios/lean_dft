/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.Schrodinger.Kinetic
import QM.Schrodinger.Molecular
import ForMathlib.Analysis.Sobolev.WeakRn

/-!
# Kato regularity: the operator side (K2, K3.3)

Stage K2/K3.3 of the Kato regularity proposal (`git show
8f005a9:docs/proposals/kato-regularity-2026-11.md`), operator side. In atomic units
(`m = ℏ²`) the kinetic energy of `SpaceDQuantumSystem` is `-½Δ`, so `T + λ` is the Fourier
multiplier `besselOp λ` of `ForMathlib/Analysis/Sobolev/WeakRn.lean`, whose weak solutions are
convolutions with the Bessel kernel (`ForMathlib.ae_eq_conv_besselKernel_of_weak`). An eigenvector
of the closure of an essentially self-adjoint Hamiltonian satisfies the eigenvalue equation
weakly, tested against Schwartz functions.

## Main results

* `kineticSymbol_atomic`: `k(ξ) = 2π² ‖ξ‖²` when `m = ℏ²`.
* `besselOp_eq_kineticCLM`: `besselOp λ η = T η + λ η` for Schwartz `η`.
* `inner_hamiltonian_eq_of_eigen`: `⟪H η, ψ⟫ = E ⟪η, ψ⟫` for Schwartz `η` in the domain of `H`
  and `H̄ ψ = E ψ`.
* `kineticCLM_apply_eq_laplacian`, `kineticCLM_ofReal_apply`: in atomic units `T η = -½ Δη`
  pointwise (piece 2 of K2.2).
* `sobolevGrad`, `inner_lineDerivOp_eq_neg_inner_sobolevGrad`: the weak derivative `∂_w ψ ∈ L²` of
  `ψ` in the domain of the kinetic energy (`H²`), as the Fourier multiplier `2πi ⟪ξ, w⟫`, with
  `⟪∂_w θ, ψ⟫ = -⟪θ, ∂_w ψ⟫` for Schwartz `θ` (Plancherel; piece 1 of K2.2).
* `integral_eigen_ofReal`: for a Coulomb-sum potential and `H̄ ψ = E ψ`,
  `∫ (-½Δg + V g) ψ = E ∫ g ψ` for every real Schwartz `g`.
-/

open QuantumMechanics QuantumMechanics.SpaceDQuantumSystem

namespace QM.Schrodinger.Kato

open MeasureTheory SchwartzMap SpaceDHilbertSpace LinearPMap Complex Constants
open scoped FourierTransform InnerProductSpace Laplacian

variable {d : ℕ} (Q : SpaceDQuantumSystem d)

/-- In atomic units `m = ℏ²` the kinetic symbol is `2π² ‖ξ‖²`. -/
lemma _root_.QuantumMechanics.SpaceDQuantumSystem.kineticSymbol_atomic (hm : Q.m = (ℏ : ℝ) ^ 2) (ξ : Space d) :
    Q.kineticSymbol ξ = ((2 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) := by
  simp only [kineticSymbol, hm]
  congr 1
  have := ℏ_ne_zero
  field_simp

/-- **`T + λ` is the Bessel multiplier**: in atomic units, `besselOp λ η = T η + λ η`. -/
theorem _root_.QuantumMechanics.SpaceDQuantumSystem.besselOp_eq_kineticCLM (hm : Q.m = (ℏ : ℝ) ^ 2) (lam : ℝ) (η : 𝓢(Space d, ℂ)) :
    ForMathlib.besselOp lam η = Q.kineticCLM η + (lam : ℂ) • η := by
  have h : 𝓕 (ForMathlib.besselOp lam η) = 𝓕 (Q.kineticCLM η + (lam : ℂ) • η) := by
    rw [ForMathlib.besselOp, FourierInvPair.fourier_fourierInv_eq]
    have h2 : ∀ g : 𝓢(Space d, ℂ), 𝓕 g = fourierTransformCLM ℂ g := fun _ => rfl
    rw [h2 (Q.kineticCLM η + _), _root_.map_add, _root_.map_smul, ← h2, ← h2, fourier_kineticCLM]
    ext ξ
    simp only [_root_.add_apply, _root_.smul_apply,
      smulLeftCLM_apply_apply (ForMathlib.besselSymbol_hasTemperateGrowth lam),
      smulLeftCLM_apply_apply Q.kineticSymbol_hasTemperateGrowth, smul_eq_mul,
      kineticSymbol_atomic Q hm, ForMathlib.besselSymbol]
    push_cast; ring
  have h0 := congrArg 𝓕⁻ h
  simpa only [FourierPair.fourierInv_fourier_eq] using h0

/-- **The weak eigenvalue equation**: if `H` is essentially self-adjoint and `H̄ ψ = E ψ`, then
`⟪H η, ψ⟫ = E ⟪η, ψ⟫` for every `η` in the domain of `H`. -/
theorem _root_.QuantumMechanics.SpaceDQuantumSystem.inner_hamiltonian_eq_of_eigen (hsa : Q.hamiltonianOperator.IsEssentiallySelfAdjoint)
    {ψ : SpaceDHilbertSpace d} (hψ : ψ ∈ Q.hamiltonianOperator.closure.domain) {E : ℝ}
    (hE : Q.hamiltonianOperator.closure ⟨ψ, hψ⟩ = (E : ℂ) • ψ)
    (η : Q.hamiltonianOperator.domain) :
    ⟪Q.hamiltonianOperator η, ψ⟫_ℂ = (E : ℂ) * ⟪(η : SpaceDHilbertSpace d), ψ⟫_ℂ := by
  have hsym := LinearPMap.IsSelfAdjoint.isSymmetric hsa
  have hle := Q.hamiltonianOperator.le_closure
  set x : Q.hamiltonianOperator.closure.domain := ⟨η, hle.1 η.2⟩
  have hx : Q.hamiltonianOperator.closure x = Q.hamiltonianOperator η := (hle.2 rfl).symm
  have := hsym x ⟨ψ, hψ⟩
  rw [hx, hE, inner_smul_right] at this
  exact this

/-! ### The kinetic operator is `-½Δ` pointwise -/

lemma fderiv_fderiv_apply_schwartz (v : Space d) (f : 𝓢(Space d, ℂ)) (x : Space d) :
    fderiv ℝ (fun y => fderiv ℝ (⇑f) y v) x v = fderiv ℝ (fderiv ℝ ⇑f) x v v := by
  rw [fderiv_clm_apply ((f.smooth ⊤).fderiv_right (m := 1) (by simp) |>.differentiable
    (by simp) x) (differentiableAt_const v)]
  simp

lemma differentiable_fderiv_apply_schwartz (v : Space d) (f : 𝓢(Space d, ℂ)) :
    Differentiable ℝ fun y => fderiv ℝ (⇑f) y v :=
  ((f.smooth ⊤).fderiv_right (m := 1) (by simp) |>.differentiable (by simp)).clm_apply
    (differentiable_const v)

lemma momentumCLM_momentumCLM_apply (i : Fin d) (f : 𝓢(Space d, ℂ)) (x : Space d) :
    (𝐩 i (𝐩 i f)) x =
      -((ℏ : ℝ) : ℂ) ^ 2 * fderiv ℝ (fderiv ℝ ⇑f) x (Space.basis i) (Space.basis i) := by
  have h : (⇑(𝐩 i f) : Space d → ℂ) = fun y => (-I * ℏ) * fderiv ℝ (⇑f) y (Space.basis i) :=
    funext fun y => by rw [momentumCLM_apply, Space.deriv_eq]
  rw [momentumCLM_apply, Space.deriv_eq, h,
    fderiv_const_mul (differentiable_fderiv_apply_schwartz _ f x)]
  rw [_root_.smul_apply, fderiv_fderiv_apply_schwartz, smul_eq_mul]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- **`T η = -½ Δη`** pointwise for Schwartz `η`, in atomic units `m = ℏ²`. -/
theorem _root_.QuantumMechanics.SpaceDQuantumSystem.kineticCLM_apply_eq_laplacian (hm : Q.m = (ℏ : ℝ) ^ 2) (f : 𝓢(Space d, ℂ)) (x : Space d) :
    Q.kineticCLM f x = -(1 / 2 : ℂ) * (Δ (⇑f : Space d → ℂ)) x := by
  have h1 : Q.kineticCLM f = ((2 * Q.m)⁻¹ : ℝ) • ∑ i, 𝐩 i (𝐩 i f) := by
    simp [kineticCLM, dotProduct]
  rw [h1, InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ Space.basis,
    _root_.smul_apply, _root_.sum_apply]
  simp only [momentumCLM_momentumCLM_apply, iteratedFDeriv_two_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, ← Finset.mul_sum, Complex.real_smul]
  rw [hm]
  have := ℏ_ofReal_ne_zero
  push_cast
  field_simp

/-- **`T g = -½ Δg`** for a real Schwartz function `g` (embedded in `ℂ`), in atomic units. -/
theorem _root_.QuantumMechanics.SpaceDQuantumSystem.kineticCLM_ofReal_apply (hm : Q.m = (ℏ : ℝ) ^ 2) (g : 𝓢(Space d, ℝ)) (x : Space d) :
    Q.kineticCLM (SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM g) x =
      ((-(1 / 2) * (Δ (⇑g : Space d → ℝ)) x : ℝ) : ℂ) := by
  rw [kineticCLM_apply_eq_laplacian Q hm]
  have hc : (⇑(SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM g) : Space d → ℂ) =
      ⇑Complex.ofRealCLM ∘ ⇑g := funext fun y => postcompCLM_apply _ _ _
  rw [hc, ((g.smooth ⊤).contDiffAt.of_le (by simp)).laplacian_CLM_comp_left]
  simp

/-! ### The weak gradient of an `H²` function -/

/-- The Fourier symbol of `∂_w`, `2πi ⟪ξ, w⟫`. -/
noncomputable def gradSymbol (w ξ : Space d) : ℂ := 2 * Real.pi * I * (inner ℝ ξ w : ℂ)

lemma continuous_gradSymbol (w : Space d) : Continuous (gradSymbol w) := by
  unfold gradSymbol; fun_prop

lemma _root_.QuantumMechanics.SpaceDQuantumSystem.memHS_gradSymbol_smul {ψ : SpaceDHilbertSpace d} (hψ : ψ ∈ Q.kineticSA.domain)
    (w : Space d) : MemHS (gradSymbol w • ⇑(fourierUnitary d ψ)) volume := by
  set a := fourierUnitary d ψ
  have hb := Q.memHS_weight_smul a (Q.mem_mulOperator_of_mem_kineticSA hψ)
  refine (hb.const_smul ((2 * Real.pi * ‖w‖ : ℝ) : ℂ)).mono
    ((continuous_gradSymbol w).aestronglyMeasurable.smul (Lp.aestronglyMeasurable a))
    (Filter.Eventually.of_forall fun ξ => ?_)
  show ‖gradSymbol w ξ * a ξ‖ ≤ ‖((2 * Real.pi * ‖w‖ : ℝ) : ℂ) * (weight ξ * a ξ)‖
  have hξ : ‖ξ‖ ≤ 1 + ‖ξ‖ ^ 2 := by nlinarith [norm_nonneg ξ]
  have hi := abs_real_inner_le_norm ξ w
  have hg : ‖gradSymbol w ξ‖ = 2 * Real.pi * |inner ℝ ξ w| := by
    simp [gradSymbol, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  have hw : ‖weight ξ‖ = 1 + ‖ξ‖ ^ 2 := by
    simp only [weight, Complex.norm_real, Real.norm_eq_abs]; exact abs_of_nonneg (by positivity)
  rw [norm_mul, norm_mul, norm_mul, hg, hw, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi * ‖w‖)]
  have ha := norm_nonneg (a ξ)
  have : |inner ℝ ξ w| ≤ ‖w‖ * (1 + ‖ξ‖ ^ 2) := by nlinarith [norm_nonneg w]
  calc 2 * Real.pi * |inner ℝ ξ w| * ‖a ξ‖ ≤ 2 * Real.pi * (‖w‖ * (1 + ‖ξ‖ ^ 2)) * ‖a ξ‖ := by
        gcongr
    _ = _ := by ring

/-- **The weak derivative `∂_w ψ`** of `ψ ∈ H²`: `𝓕⁻¹ (2πi ⟪ξ, w⟫ 𝓕ψ)`. -/
noncomputable def _root_.QuantumMechanics.SpaceDQuantumSystem.sobolevGrad {ψ : SpaceDHilbertSpace d} (hψ : ψ ∈ Q.kineticSA.domain)
    (w : Space d) : SpaceDHilbertSpace d :=
  (fourierUnitary d).symm (SpaceDHilbertSpace.mk (Q.memHS_gradSymbol_smul hψ w))

/-- **Integration by parts against Schwartz functions**: `⟪∂_w θ, ψ⟫ = -⟪θ, ∂_w ψ⟫`. -/
theorem _root_.QuantumMechanics.SpaceDQuantumSystem.inner_lineDerivOp_eq_neg_inner_sobolevGrad {ψ : SpaceDHilbertSpace d}
    (hψ : ψ ∈ Q.kineticSA.domain) (w : Space d) (θ : 𝓢(Space d, ℂ)) :
    ⟪schwartzIncl volume (LineDeriv.lineDerivOp w θ), ψ⟫_ℂ =
      -⟪schwartzIncl volume θ, Q.sobolevGrad hψ w⟫_ℂ := by
  set U := fourierUnitary d
  have hU : ∀ x y : SpaceDHilbertSpace d, ⟪x, U.symm y⟫_ℂ = ⟪U x, y⟫_ℂ := fun x y => by
    rw [← U.inner_map_map, U.apply_symm_apply]
  have hS : ∀ g : 𝓢(Space d, ℂ), U (schwartzIncl volume g) = schwartzIncl volume (𝓕 g) :=
    fun g => by rw [fourierUnitary_apply, schwartzIncl_fourier_eq]
  rw [sobolevGrad, hU, ← U.inner_map_map, hS, hS, MeasureTheory.L2.inner_def,
    MeasureTheory.L2.inner_def, ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [schwartzIncl_coe_ae (𝓕 (LineDeriv.lineDerivOp w θ)),
    schwartzIncl_coe_ae (𝓕 θ), SpaceDHilbertSpace.coeFn_mk (Q.memHS_gradSymbol_smul hψ w)]
    with ξ h1 h2 h3
  have hinner : (fun ξ : Space d => inner ℝ ξ w).HasTemperateGrowth :=
    ((innerSL ℝ).flip w).hasTemperateGrowth
  simp only [RCLike.inner_apply]
  rw [h1, h2, h3, fourier_lineDerivOp_eq]
  simp only [U, _root_.smul_apply, smulLeftCLM_apply_apply hinner, smul_eq_mul, map_mul,
    Complex.real_smul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, Pi.mul_apply]
  simp only [gradSymbol]
  ring

/-! ### The eigenvalue equation tested against real Schwartz functions -/

lemma schwartzIncl_ofReal_coe_ae (g : 𝓢(Space d, ℝ)) :
    (schwartzIncl volume (SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM g) :
      Space d → ℂ) =ᵐ[volume] fun x => (g x : ℂ) := by
  filter_upwards [schwartzIncl_coe_ae (SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM g)]
    with x hx
  rw [hx, postcompCLM_apply]; rfl

section CoulombSum

variable {τ : Type*} [Fintype τ] (T : τ → CoulombTerm d)

/-- The Hamiltonian applied to a real Schwartz function `g` is `-½Δg + V g` pointwise. -/
lemma _root_.QuantumMechanics.SpaceDQuantumSystem.hamiltonian_ofReal_ae (hm : Q.m = (ℏ : ℝ) ^ 2) (hQ : Q.potential = coulombSum T)
    (g : 𝓢(Space d, ℝ)) (hη : schwartzIncl volume
      (SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM g) ∈ Q.hamiltonianOperator.domain) :
    (Q.hamiltonianOperator ⟨_, hη⟩ : Space d → ℂ) =ᵐ[volume]
      fun x => (((-(1 / 2) * (Δ (⇑g : Space d → ℝ)) x + Q.potential x * g x : ℝ)) : ℂ) := by
  set gc := SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM g
  have hT : schwartzIncl volume gc ∈ (kineticOperator (Q := Q)).domain := hη.1
  have hV : schwartzIncl volume gc ∈ Q.potentialOperator.domain := hη.2
  have hsplit : Q.hamiltonianOperator ⟨_, hη⟩ =
      kineticOperator (Q := Q) ⟨schwartzIncl volume gc, hT⟩ +
        Q.potentialOperator ⟨schwartzIncl volume gc, hV⟩ := rfl
  rw [hsplit, Q.kineticOperator_schwartz gc hT, Q.potentialOperator_schwartz_sum T hQ gc hV]
  filter_upwards [Lp.coeFn_add (schwartzIncl volume (Q.kineticCLM gc))
    (SpaceDHilbertSpace.mk (memHS_coulombSum_smul T gc)),
    schwartzIncl_coe_ae (Q.kineticCLM gc),
    SpaceDHilbertSpace.coeFn_mk (memHS_coulombSum_smul T gc),
    schwartzIncl_ofReal_coe_ae g] with x h1 h2 h3 h4
  rw [h1, Pi.add_apply, h2, h3, Pi.smul_apply', h4, Q.kineticCLM_ofReal_apply hm g x, ← hQ]
  simp

lemma _root_.QuantumMechanics.SpaceDQuantumSystem.mem_hamiltonian_domain_ofReal (hQ : Q.potential = coulombSum T) (g : 𝓢(Space d, ℝ)) :
    schwartzIncl volume (SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM g) ∈
      Q.hamiltonianOperator.domain := by
  have hT : schwartzIncl volume (SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM g) ∈
      (kineticOperator (Q := Q)).domain := by
    rw [kineticOperator_domain]; exact ⟨_, rfl⟩
  exact ⟨hT, Q.kineticOperator_domain_le_potentialOperator_domain_sum T hQ hT⟩

/-- `-½Δg + V g ∈ L²` for real Schwartz `g`. -/
lemma _root_.QuantumMechanics.SpaceDQuantumSystem.memLp_eigenTest (hm : Q.m = (ℏ : ℝ) ^ 2) (hQ : Q.potential = coulombSum T)
    (g : 𝓢(Space d, ℝ)) :
    MemLp (fun x => (((-(1 / 2) * (Δ (⇑g : Space d → ℝ)) x + Q.potential x * g x : ℝ)) : ℂ))
      2 volume :=
  (Lp.memLp _).ae_eq (Q.hamiltonian_ofReal_ae T hm hQ g (Q.mem_hamiltonian_domain_ofReal T hQ g))

/-- **The weak eigenvalue equation, pointwise form**: for a Coulomb-sum potential, `m = ℏ²` and
`H̄ ψ = E ψ`, `∫ (-½Δg + V g) ψ = E ∫ g ψ` for every real Schwartz `g`. -/
theorem _root_.QuantumMechanics.SpaceDQuantumSystem.integral_eigen_ofReal (hm : Q.m = (ℏ : ℝ) ^ 2) (hQ : Q.potential = coulombSum T)
    {ψ : SpaceDHilbertSpace d} (hψ : ψ ∈ Q.hamiltonianOperator.closure.domain) {E : ℝ}
    (hE : Q.hamiltonianOperator.closure ⟨ψ, hψ⟩ = (E : ℂ) • ψ) (g : 𝓢(Space d, ℝ)) :
    ∫ x, (((-(1 / 2) * (Δ (⇑g : Space d → ℝ)) x + Q.potential x * g x : ℝ)) : ℂ) * ψ x =
      (E : ℂ) * ∫ x, (g x : ℂ) * ψ x := by
  set gc := SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM g
  have hη := Q.mem_hamiltonian_domain_ofReal T hQ g
  set η : Q.hamiltonianOperator.domain := ⟨schwartzIncl volume gc, hη⟩
  have key := Q.inner_hamiltonian_eq_of_eigen
    (Q.coulombSumHamiltonian_isEssentiallySelfAdjoint T hQ) hψ hE η
  have hHη := Q.hamiltonian_ofReal_ae T hm hQ g hη
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def] at key
  have e1 : ∫ x, ⟪(Q.hamiltonianOperator η : Space d → ℂ) x, ψ x⟫_ℂ =
      ∫ x, (((-(1 / 2) * (Δ (⇑g : Space d → ℝ)) x + Q.potential x * g x : ℝ)) : ℂ) * ψ x := by
    refine integral_congr_ae ?_
    filter_upwards [hHη] with x hx
    rw [RCLike.inner_apply, hx, Complex.conj_ofReal, mul_comm]
  have e2 : ∫ x, ⟪((η : SpaceDHilbertSpace d) : Space d → ℂ) x, ψ x⟫_ℂ =
      ∫ x, (g x : ℂ) * ψ x := by
    refine integral_congr_ae ?_
    filter_upwards [schwartzIncl_ofReal_coe_ae g] with x hx
    rw [RCLike.inner_apply]
    change ψ x * (starRingEnd ℂ) ((schwartzIncl volume gc : Space d → ℂ) x) = _
    rw [hx, Complex.conj_ofReal, mul_comm]
  rw [e1, e2] at key
  exact key

end CoulombSum

end QM.Schrodinger.Kato
