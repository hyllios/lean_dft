/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.Schrodinger.Kato.Regularity
import QM.Schrodinger.Kato.CoulombNull

/-!
# Weak gradient of the Jastrow-gauged eigenfunction

Apply the real or imaginary part map to the molecular eigenfunction and regularize the
cut-off Jastrow factor to test its weak derivative.

## Main results

* `integral_eigen_part` gives the eigenvalue equation for the chosen part.
* `integral_gauge_fderiv` identifies the weak gradient after removing the regularization.
-/

open QuantumMechanics QuantumMechanics.SpaceDQuantumSystem

namespace QM.Schrodinger.Kato

open MeasureTheory SchwartzMap SpaceDHilbertSpace Complex Constants Filter Topology
open scoped FourierTransform InnerProductSpace Laplacian Convolution ComplexConjugate

variable {d : ℕ} (Q : SpaceDQuantumSystem d)

/-! ### Real and imaginary parts -/

/-- A real-linear map `P : ℂ → ℝ` with `P (r z) = r P z` for real `r` (`Re` and `Im`). -/
structure PartMap where
  P : ℂ →L[ℝ] ℝ
  P_mul : ∀ (r : ℝ) (z : ℂ), P ((r : ℂ) * z) = r * P z

/-- The real part. -/
noncomputable def PartMap.re : PartMap := ⟨Complex.reCLM, fun r z => by simp⟩

/-- The imaginary part. -/
noncomputable def PartMap.im : PartMap := ⟨Complex.imCLM, fun r z => by simp⟩

lemma PartMap.integral_ofReal_mul (P : PartMap) {r : Space d → ℝ} {f : Space d → ℂ}
    (h : Integrable fun x => (r x : ℂ) * f x) :
    P.P (∫ x, (r x : ℂ) * f x) = ∫ x, r x * P.P (f x) := by
  rw [← P.P.integral_comp_comm h]
  exact integral_congr_ae (Eventually.of_forall fun x => P.P_mul _ _)

lemma memLp_ofReal_schwartz (g : 𝓢(Space d, ℝ)) : MemLp (fun x => (g x : ℂ)) 2 volume :=
  (g.memLp 2).ofReal

lemma lineDerivOp_ofReal_apply (w : Space d) (g : 𝓢(Space d, ℝ)) (x : Space d) :
    LineDeriv.lineDerivOp w (SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM g) x =
      (fderiv ℝ (⇑g) x w : ℂ) := by
  rw [lineDerivOp_apply_eq_fderiv]
  have hc : (⇑(SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM g) : Space d → ℂ) =
      ⇑Complex.ofRealCLM ∘ ⇑g := funext fun y => postcompCLM_apply _ _ _
  rw [hc, (Complex.ofRealCLM.hasFDerivAt.comp x (g.differentiableAt.hasFDerivAt)).fderiv]
  simp

section CoulombSum

variable {τ : Type*} [Fintype τ] (T : τ → CoulombTerm d)

/-- **The eigenvalue equation for `u = P ∘ ψ`**: `∫ (-½Δg + V g) u = E ∫ g u` for real
Schwartz `g`. -/
theorem _root_.QuantumMechanics.SpaceDQuantumSystem.integral_eigen_part (hm : Q.m = (ℏ : ℝ) ^ 2) (hQ : Q.potential = coulombSum T)
    {ψ : SpaceDHilbertSpace d} (hψ : ψ ∈ Q.hamiltonianOperator.closure.domain) {E : ℝ}
    (hE : Q.hamiltonianOperator.closure ⟨ψ, hψ⟩ = (E : ℂ) • ψ) (P : PartMap)
    (g : 𝓢(Space d, ℝ)) :
    ∫ x, (-(1 / 2) * (Δ (⇑g : Space d → ℝ)) x + Q.potential x * g x) * P.P (ψ x) =
      E * ∫ x, g x * P.P (ψ x) := by
  have h := congrArg P.P (Q.integral_eigen_ofReal T hm hQ hψ hE g)
  have hi1 := (Q.memLp_eigenTest T hm hQ g).integrable_mul (Lp.memLp ψ)
  have hi2 := (memLp_ofReal_schwartz g).integrable_mul (Lp.memLp ψ)
  rw [P.integral_ofReal_mul hi1, P.P_mul, P.integral_ofReal_mul hi2] at h
  exact h

/-- **Integration by parts for `u = P ∘ ψ`**: `∫ (∂_w g) u = -∫ g (P ∘ ∂_w ψ)` for real
Schwartz `g`, with `∂_w ψ = sobolevGrad`. -/
theorem _root_.QuantumMechanics.SpaceDQuantumSystem.integral_fderiv_mul_part {ψ : SpaceDHilbertSpace d} (hψ : ψ ∈ Q.kineticSA.domain)
    (P : PartMap) (w : Space d) (g : 𝓢(Space d, ℝ)) :
    ∫ x, fderiv ℝ (⇑g) x w * P.P (ψ x) = -∫ x, g x * P.P (Q.sobolevGrad hψ w x) := by
  set gc := SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM g
  have h := Q.inner_lineDerivOp_eq_neg_inner_sobolevGrad hψ w gc
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def] at h
  have e1 : ∫ x, ⟪(schwartzIncl volume (LineDeriv.lineDerivOp w gc) : Space d → ℂ) x, ψ x⟫_ℂ =
      ∫ x, (fderiv ℝ (⇑g) x w : ℂ) * ψ x := by
    refine integral_congr_ae ?_
    filter_upwards [schwartzIncl_coe_ae (LineDeriv.lineDerivOp w gc)] with x hx
    rw [RCLike.inner_apply, hx, lineDerivOp_ofReal_apply, Complex.conj_ofReal, mul_comm]
  have e2 : ∫ x, ⟪(schwartzIncl volume gc : Space d → ℂ) x, Q.sobolevGrad hψ w x⟫_ℂ =
      ∫ x, (g x : ℂ) * Q.sobolevGrad hψ w x := by
    refine integral_congr_ae ?_
    filter_upwards [schwartzIncl_ofReal_coe_ae g] with x hx
    rw [RCLike.inner_apply, hx, Complex.conj_ofReal, mul_comm]
  rw [e1, e2] at h
  have hd : MemLp (fun x => (fderiv ℝ (⇑g) x w : ℂ)) 2 volume := by
    have := (schwartzIncl volume (LineDeriv.lineDerivOp w gc)).2
    refine (Lp.memLp (schwartzIncl volume (LineDeriv.lineDerivOp w gc))).ae_eq ?_
    filter_upwards [schwartzIncl_coe_ae (LineDeriv.lineDerivOp w gc)] with x hx
    rw [hx, lineDerivOp_ofReal_apply]
  have hi1 := hd.integrable_mul (Lp.memLp ψ)
  have hi2 := (memLp_ofReal_schwartz g).integrable_mul (Lp.memLp (Q.sobolevGrad hψ w))
  have h' := congrArg P.P h
  rw [P.integral_ofReal_mul hi1, map_neg, P.integral_ofReal_mul hi2] at h'
  exact h'

end CoulombSum

/-! ### The regularised gauge factor is a Schwartz multiplier -/

section Molecular

variable {N K : ℕ}

lemma hasTemperateGrowth_comp_affine {h : R3 → ℝ} (hh : h.HasTemperateGrowth)
    (P : Space (N * 3) →L[ℝ] R3) (v : R3) :
    (fun x => h (P x - v)).HasTemperateGrowth :=
  hh.comp (P.hasTemperateGrowth.sub (Function.HasTemperateGrowth.const v))

lemma hasCompactSupport_regProfile_norm (ε : ℝ) :
    HasCompactSupport fun y : R3 => regProfile ε ‖y‖ := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : R3) 2) fun y hy => ?_
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hy
  refine cutProfile_of_two_le ?_
  calc (2 : ℝ) ≤ ‖y‖ := hy.le
    _ = Real.sqrt (‖y‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith)

lemma contDiff_regProfile_norm {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ (⊤ : ℕ∞) fun y : R3 => regProfile ε ‖y‖ := by
  unfold regProfile
  exact contDiff_cutProfile.comp ((contDiff_norm_sq ℝ).add contDiff_const |>.sqrt
    fun y => by positivity)

/-- `F_ε` has temperate growth. -/
lemma hasTemperateGrowth_jastrowReg (R : Fin K → R3) (Z : Fin K → ℝ) {ε : ℝ} (hε : 0 < ε) :
    (jastrowReg (N := N) R Z ε).HasTemperateGrowth := by
  have hh : (fun y : R3 => regProfile ε ‖y‖).HasTemperateGrowth :=
    (hasCompactSupport_regProfile_norm ε).hasTemperateGrowth (contDiff_regProfile_norm hε)
  have : jastrowReg (N := N) R Z ε = fun x => ∑ q ∈ Finset.univ,
      (molTerms R Z q).coef * regProfile ε ‖(molTerms R Z q).P x - (molTerms R Z q).v‖ := rfl
  rw [this]
  exact Function.HasTemperateGrowth.sum fun q _ => (Function.HasTemperateGrowth.const _).mul
    (hasTemperateGrowth_comp_affine hh _ _)

/-- `|F_ε| ≤ 2 Σ |a_q|`. -/
lemma abs_jastrowReg_le (R : Fin K → R3) (Z : Fin K → ℝ) (ε : ℝ) (x : Space (N * 3)) :
    |jastrowReg R Z ε x| ≤ 2 * ∑ q, |(molTerms (N := N) R Z q).coef| := by
  unfold jastrowReg termSum
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => ?_)
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (abs_cutProfile_le (Real.sqrt_nonneg _)) (abs_nonneg _)

/-- **`e^{-F_ε}` has temperate growth**, so `e^{-F_ε} g` is Schwartz for Schwartz `g`. -/
lemma hasTemperateGrowth_exp_neg_jastrowReg (R : Fin K → R3) (Z : Fin K → ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    (fun x : Space (N * 3) => Real.exp (-jastrowReg R Z ε x)).HasTemperateGrowth := by
  set B := 2 * ∑ q, |(molTerms (N := N) R Z q).coef|
  have hf : (fun x : Space (N * 3) => -jastrowReg R Z ε x).HasTemperateGrowth :=
    (hasTemperateGrowth_jastrowReg R Z hε).neg
  have ht : Set.range (fun x : Space (N * 3) => -jastrowReg R Z ε x) ⊆ Set.Iio (B + 1) := by
    rintro _ ⟨x, rfl⟩
    have := abs_jastrowReg_le R Z ε x
    simp only [Set.mem_Iio]
    linarith [neg_abs_le (jastrowReg R Z ε x)]
  have hopen : IsOpen (Set.Iio (B + 1)) := isOpen_Iio
  refine Function.HasTemperateGrowth.comp' (g := Real.exp) ht hopen.uniqueDiffOn
    Real.contDiff_exp.contDiffOn (fun n => ⟨0, Real.exp (B + 1), (Real.exp_pos _).le,
      fun m _ y hy => ?_⟩) hf
  rw [iteratedFDerivWithin_of_isOpen m hopen hy, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    iteratedDeriv_eq_iterate, Real.iter_deriv_exp, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), pow_zero, mul_one]
  exact (Real.exp_lt_exp.mpr hy).le

end Molecular

/-! ### The part `u = P ∘ ψ` and its weak gradient -/

section Part

variable {ψ : SpaceDHilbertSpace d} (hψ : ψ ∈ Q.kineticSA.domain) (P : PartMap)

/-- `u = P ∘ ψ`. -/
noncomputable def gPart (P : PartMap) (ψ : SpaceDHilbertSpace d) (x : Space d) : ℝ :=
  P.P (ψ x)

/-- The weak gradient of `u`, `Σ_i P(∂_i ψ) e_i`. -/
noncomputable def _root_.QuantumMechanics.SpaceDQuantumSystem.gGrad (x : Space d) : Space d :=
  ∑ i, P.P (Q.sobolevGrad hψ (Space.basis i) x) • Space.basis i

lemma memLp_gPart : MemLp (gPart P ψ) 2 volume := P.P.comp_memLp' (Lp.memLp ψ)

lemma memLp_smul_const {f : Space d → ℝ} (hf : MemLp f 2 volume) (c : Space d) :
    MemLp (fun x => f x • c) 2 volume :=
  (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) c).comp_memLp' hf

lemma _root_.QuantumMechanics.SpaceDQuantumSystem.memLp_gGrad : MemLp (Q.gGrad hψ P) 2 volume := by
  have h : ∀ i, MemLp (fun x => P.P (Q.sobolevGrad hψ (Space.basis i) x) • Space.basis i) 2
      volume := fun i => memLp_smul_const (P.P.comp_memLp' (Lp.memLp _)) _
  have := memLp_finsetSum' Finset.univ fun i _ => h i
  convert this using 1
  funext x
  simp [gGrad, Finset.sum_apply]

lemma memLp_fderiv_schwartz (g : 𝓢(Space d, ℝ)) (v : Space d) :
    MemLp (fun x => fderiv ℝ (⇑g) x v) 2 volume :=
  ((LineDeriv.lineDerivOp v g).memLp 2).congr_norm
    ((LineDeriv.lineDerivOp v g).continuous.aestronglyMeasurable.congr
      (Eventually.of_forall fun x => lineDerivOp_apply_eq_fderiv v g x))
    (Eventually.of_forall fun x => by rw [lineDerivOp_apply_eq_fderiv])

lemma _root_.QuantumMechanics.SpaceDQuantumSystem.inner_gGrad (x w : Space d) :
    ⟪Q.gGrad hψ P x, w⟫_ℝ =
      ∑ i, P.P (Q.sobolevGrad hψ (Space.basis i) x) * ⟪Space.basis i, w⟫_ℝ := by
  simp [gGrad, sum_inner, inner_smul_left]

lemma fderiv_apply_eq_sum (g : Space d → ℝ) (x w : Space d) :
    fderiv ℝ g x w = ∑ i, ⟪Space.basis i, w⟫_ℝ * fderiv ℝ g x (Space.basis i) := by
  conv_lhs => rw [← (Space.basis (d := d)).sum_repr' w]
  simp [map_sum, map_smul]

/-- **Integration by parts in any direction**: `∫ (∂_w g) u = -∫ g ⟪∇u, w⟫`. -/
theorem _root_.QuantumMechanics.SpaceDQuantumSystem.integral_fderiv_mul_gPart (w : Space d) (g : 𝓢(Space d, ℝ)) :
    ∫ x, fderiv ℝ (⇑g) x w * gPart P ψ x = -∫ x, g x * ⟪Q.gGrad hψ P x, w⟫_ℝ := by
  have hu := memLp_gPart (ψ := ψ) P
  have hG : ∀ i, MemLp (fun x => P.P (Q.sobolevGrad hψ (Space.basis i) x)) 2 volume :=
    fun i => P.P.comp_memLp' (Lp.memLp _)
  have e1 : ∫ x, fderiv ℝ (⇑g) x w * gPart P ψ x =
      ∑ i, ⟪Space.basis i, w⟫_ℝ * ∫ x, fderiv ℝ (⇑g) x (Space.basis i) * gPart P ψ x := by
    simp_rw [fderiv_apply_eq_sum (⇑g) _ w, Finset.sum_mul]
    rw [integral_finsetSum _ fun i _ =>
      (((memLp_fderiv_schwartz g (Space.basis i)).integrable_mul hu).const_mul _).congr
        (Eventually.of_forall fun x => by simp only [Pi.mul_apply]; ring)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp only; ring)
  have e2 : ∫ x, g x * ⟪Q.gGrad hψ P x, w⟫_ℝ =
      ∑ i, ⟪Space.basis i, w⟫_ℝ * ∫ x, g x * P.P (Q.sobolevGrad hψ (Space.basis i) x) := by
    simp_rw [inner_gGrad, Finset.mul_sum]
    rw [integral_finsetSum (f := fun i x =>
        g x * (P.P (Q.sobolevGrad hψ (Space.basis i) x) * ⟪Space.basis i, w⟫_ℝ)) _ fun i _ => by
      refine (((g.memLp 2).integrable_mul (hG i)).mul_const ⟪Space.basis i, w⟫_ℝ).congr
        (Eventually.of_forall fun x => ?_)
      simp only [Pi.mul_apply]; ring]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp only; ring)
  rw [e1, e2, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := Q.integral_fderiv_mul_part hψ P (Space.basis i) g
  simp only [gPart]
  rw [this, mul_neg]

end Part

/-! ### Second derivatives along the basis -/

lemma laplacian_eq_sum_basis (f : Space d → ℝ) (x : Space d) :
    (Δ f : Space d → ℝ) x = ∑ i, fderiv ℝ (fderiv ℝ f) x (Space.basis i) (Space.basis i) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f Space.basis]
  simp [iteratedFDeriv_two_apply]

lemma fderiv_fderiv_apply_of_contDiff {f : Space d → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (x v : Space d) :
    fderiv ℝ (fun y => fderiv ℝ f y v) x v = fderiv ℝ (fderiv ℝ f) x v v := by
  rw [fderiv_clm_apply ((hf.fderiv_right (m := 1) (by simp)).differentiable (by simp) x)
    (differentiableAt_const v)]
  simp

lemma differentiable_fderiv_apply {f : Space d → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (v : Space d) :
    Differentiable ℝ fun y => fderiv ℝ f y v :=
  ((hf.fderiv_right (m := 1) (by simp)).differentiable (by simp)).clm_apply
    (differentiable_const v)

/-- The Laplacian of a real Schwartz function is in `L²`. -/
lemma memLp_laplacian_schwartz (g : 𝓢(Space d, ℝ)) :
    MemLp (fun x => (Δ (⇑g : Space d → ℝ)) x) 2 volume := by
  have h : ∀ i : Fin d, MemLp (⇑(LineDeriv.lineDerivOp (Space.basis i)
      (LineDeriv.lineDerivOp (Space.basis i) g) : 𝓢(Space d, ℝ))) 2 volume :=
    fun i => SchwartzMap.memLp (μ := volume) _ 2
  have := memLp_finsetSum' Finset.univ fun i _ => h i
  convert this using 1
  funext x
  rw [laplacian_eq_sum_basis, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lineDerivOp_apply_eq_fderiv]
  have : (⇑(LineDeriv.lineDerivOp (Space.basis i) g) : Space d → ℝ) =
      fun y => fderiv ℝ (⇑g) y (Space.basis i) :=
    funext fun y => lineDerivOp_apply_eq_fderiv _ g y
  rw [this, fderiv_fderiv_apply_of_contDiff (g.smooth ⊤)]

/-! ### The weak gradient of the gauged function -/

/-! ### `-½Δ + λ` on complex Schwartz functions via real and imaginary parts -/

/-- In atomic units, `(-½Δ + λ) η = (-½Δ + λ) Re η + i (-½Δ + λ) Im η`. -/
lemma _root_.QuantumMechanics.SpaceDQuantumSystem.besselOp_apply_eq_re_im (hm : Q.m = (ℏ : ℝ) ^ 2) (lam : ℝ) (η : 𝓢(Space d, ℂ))
    (x : Space d) :
    ForMathlib.besselOp lam η x =
      ((-(1 / 2) * (Δ (⇑(SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.reCLM η) : Space d → ℝ)) x +
        lam * SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.reCLM η x : ℝ) : ℂ) +
      I * ((-(1 / 2) * (Δ (⇑(SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.imCLM η) :
        Space d → ℝ)) x + lam * SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.imCLM η x : ℝ) : ℂ) := by
  set gr := SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.reCLM η
  set gi := SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.imCLM η
  have hη : η = SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM gr +
      I • SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM gi := by
    ext y
    simp only [gr, gi, _root_.add_apply, _root_.smul_apply, postcompCLM_apply,
      Complex.ofRealCLM_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul]
    rw [mul_comm I]; exact (Complex.re_add_im _).symm
  have h := congrArg (fun η => ForMathlib.besselOp lam η x) hη
  rw [h, besselOp_eq_kineticCLM Q hm, _root_.map_add, _root_.map_smul]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul,
    kineticCLM_ofReal_apply Q hm, postcompCLM_apply, Complex.ofRealCLM_apply]
  push_cast
  ring

section Gauge

variable {N K : ℕ} (Q : SpaceDQuantumSystem (N * 3)) (R : Fin K → R3) (Z : Fin K → ℝ)
  {ψ : SpaceDHilbertSpace (N * 3)} (hψ : ψ ∈ Q.kineticSA.domain) (P : PartMap)

lemma contDiff_exp_neg_jastrowReg {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ (⊤ : ℕ∞) fun x : Space (N * 3) => Real.exp (-jastrowReg R Z ε x) :=
  Real.contDiff_exp.comp (contDiff_jastrowReg R Z hε).neg

lemma fderiv_exp_neg_jastrowReg_apply {ε : ℝ} (hε : 0 < ε) (x w : Space (N * 3)) :
    fderiv ℝ (fun x => Real.exp (-jastrowReg R Z ε x)) x w =
      -(Real.exp (-jastrowReg R Z ε x) * fderiv ℝ (jastrowReg R Z ε) x w) := by
  have hd : DifferentiableAt ℝ (jastrowReg (N := N) R Z ε) x :=
    (contDiff_jastrowReg R Z hε).differentiable (by simp) x
  have h : HasFDerivAt (fun x => Real.exp (-jastrowReg R Z ε x)) _ x :=
    (hd.hasFDerivAt.neg).exp
  rw [h.fderiv]
  simp

/-- **The weak gradient at level `ε`**: for smooth compactly supported `ζ`,
`∫ e^{-F_ε} u ∂_w ζ = -∫ ζ e^{-F_ε} (⟪∇u, w⟫ - u ∂_w F_ε)`. -/
theorem _root_.QuantumMechanics.SpaceDQuantumSystem.integral_gauge_eps_fderiv {ε : ℝ} (hε : 0 < ε) {ζ : Space (N * 3) → ℝ}
    (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hζc : HasCompactSupport ζ) (w : Space (N * 3)) :
    ∫ x, Real.exp (-jastrowReg R Z ε x) * gPart P ψ x * fderiv ℝ ζ x w =
      -∫ x, ζ x * (Real.exp (-jastrowReg R Z ε x) *
        (⟪Q.gGrad hψ P x, w⟫_ℝ - gPart P ψ x * fderiv ℝ (jastrowReg R Z ε) x w)) := by
  set m : Space (N * 3) → ℝ := fun x => Real.exp (-jastrowReg R Z ε x)
  have hm := contDiff_exp_neg_jastrowReg (N := N) R Z hε
  have hs : ContDiff ℝ (⊤ : ℕ∞) fun x => m x * ζ x := hm.mul hζ
  have hsc : HasCompactSupport fun x => m x * ζ x := hζc.mul_left
  set gS : 𝓢(Space (N * 3), ℝ) := hsc.toSchwartzMap hs
  have hgS : ∀ x, gS x = m x * ζ x := fun x => rfl
  have hIBP := Q.integral_fderiv_mul_gPart hψ P w gS
  have hgS' : (⇑gS : Space (N * 3) → ℝ) = fun x => m x * ζ x := funext hgS
  have hfd : ∀ x, fderiv ℝ (⇑gS) x w = m x * fderiv ℝ ζ x w -
      ζ x * (m x * fderiv ℝ (jastrowReg R Z ε) x w) := fun x => by
    have h : HasFDerivAt (fun y => m y * ζ y) _ x :=
      ((hm.differentiable (by simp) x).hasFDerivAt.mul (hζ.differentiable (by simp) x).hasFDerivAt)
    rw [hgS', h.fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul,
      fderiv_exp_neg_jastrowReg_apply R Z hε, m]
    ring
  -- integrability
  have hu := memLp_gPart (ψ := ψ) P
  have hDw : MemLp (fun x => ⟪Q.gGrad hψ P x, w⟫_ℝ) 2 volume := by
    have h1 : (fun x => ⟪Q.gGrad hψ P x, w⟫_ℝ) = (innerSL ℝ w) ∘ Q.gGrad hψ P :=
      funext fun x => by simp [real_inner_comm]
    rw [h1]; exact (innerSL ℝ w).comp_memLp' (Q.memLp_gGrad hψ P)
  have hmc : Continuous m := hm.continuous
  have hDζ : Continuous fun x => fderiv ℝ ζ x w :=
    (hζ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hDF : Continuous fun x => fderiv ℝ (jastrowReg R Z ε) x w :=
    ((contDiff_jastrowReg (N := N) R Z hε).continuous_fderiv (by simp)).clm_apply continuous_const
  have hA : Integrable fun x => m x * fderiv ℝ ζ x w * gPart P ψ x :=
    (((hmc.mul hDζ).memLp_of_hasCompactSupport (p := 2) (μ := volume)
      ((hζc.fderiv (𝕜 := ℝ)).comp_left (g := fun L : Space (N * 3) →L[ℝ] ℝ => L w)
        (by simp) |>.mul_left)).integrable_mul hu)
  have hB : Integrable fun x => ζ x * (m x * fderiv ℝ (jastrowReg R Z ε) x w) * gPart P ψ x :=
    ((hζ.continuous.mul (hmc.mul hDF)).memLp_of_hasCompactSupport (p := 2) (μ := volume)
      hζc.mul_right).integrable_mul hu
  have hC : Integrable fun x => m x * ζ x * ⟪Q.gGrad hψ P x, w⟫_ℝ :=
    ((hmc.mul hζ.continuous).memLp_of_hasCompactSupport (p := 2) (μ := volume)
      hζc.mul_left).integrable_mul hDw
  have e1 : ∫ x, fderiv ℝ (⇑gS) x w * gPart P ψ x =
      (∫ x, m x * fderiv ℝ ζ x w * gPart P ψ x) -
        ∫ x, ζ x * (m x * fderiv ℝ (jastrowReg R Z ε) x w) * gPart P ψ x := by
    rw [← integral_sub hA hB]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [hfd]; ring
  have e2 : ∫ x, gS x * ⟪Q.gGrad hψ P x, w⟫_ℝ = ∫ x, m x * ζ x * ⟪Q.gGrad hψ P x, w⟫_ℝ :=
    integral_congr_ae (Eventually.of_forall fun x => by simp only [hgS])
  have e3 : ∫ x, ζ x * (m x * (⟪Q.gGrad hψ P x, w⟫_ℝ -
      gPart P ψ x * fderiv ℝ (jastrowReg R Z ε) x w)) =
      (∫ x, m x * ζ x * ⟪Q.gGrad hψ P x, w⟫_ℝ) -
        ∫ x, ζ x * (m x * fderiv ℝ (jastrowReg R Z ε) x w) * gPart P ψ x := by
    rw [← integral_sub hC hB]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only; ring
  have e4 : ∫ x, Real.exp (-jastrowReg R Z ε x) * gPart P ψ x * fderiv ℝ ζ x w =
      ∫ x, m x * fderiv ℝ ζ x w * gPart P ψ x :=
    integral_congr_ae (Eventually.of_forall fun x => by simp only [m]; ring)
  rw [e1, e2] at hIBP
  rw [e3, e4]
  linarith

lemma coulombSize_molTerms (x : Space (N * 3)) :
    coulombSize (molTerms R Z) x = (∑ i, ∑ k, 1 / ‖pos i x - R k‖) +
      ∑ p : ElecPair N, 1 / ‖pos p.1.1 x - pos p.1.2 x‖ := by
  simp only [coulombSize, Fintype.sum_sum_type, Fintype.sum_prod_type, molTerms_dist_inr]
  rfl

/-- `|V| ≤ C · Σ_q 1/r_q`. -/
lemma abs_molecularPotential_le (x : Space (N * 3)) :
    |molecularPotential R (fun (_ : Fin N) k => -Z k) (fun _ _ => (1 : ℝ)) x| ≤
      ((∑ k, |Z k|) + 1) * coulombSize (molTerms R Z) x := by
  have hZ : ∀ k, |Z k| ≤ (∑ k, |Z k|) + 1 := fun k => by
    have := Finset.single_le_sum (f := fun k => |Z k|) (fun k _ => abs_nonneg _)
      (Finset.mem_univ k)
    linarith
  have h1 : (1 : ℝ) ≤ (∑ k, |Z k|) + 1 := by
    have := Finset.sum_nonneg (fun k (_ : k ∈ Finset.univ) => abs_nonneg (Z k))
    linarith
  rw [coulombSize_molTerms, mul_add, molecularPotential]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [abs_div, abs_neg, abs_of_nonneg (norm_nonneg _), div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_right (hZ k) (by positivity)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [abs_div, abs_one, abs_of_nonneg (norm_nonneg _)]
    calc 1 / ‖pos p.1.1 x - pos p.1.2 x‖ = 1 * (1 / ‖pos p.1.1 x - pos p.1.2 x‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 (by positivity)

lemma tendsto_jastrowReg (x : Space (N * 3)) :
    Tendsto (fun ε => jastrowReg R Z ε x) (𝓝[>] 0) (𝓝 (jastrowCut R Z x)) := by
  obtain ⟨C, hC⟩ := exists_abs_jastrowReg_sub_le (N := N) R Z
  have h0 : Tendsto (fun ε : ℝ => |C| * ε) (𝓝[>] 0) (𝓝 0) := by
    have h := ((tendsto_id (x := 𝓝 (0 : ℝ))).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))).const_mul |C|
    simpa using h
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ =>
    norm_nonneg _) ?_ h0)
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [Real.norm_eq_abs]
  exact (hC ε hε x).trans (mul_le_mul_of_nonneg_right (le_abs_self C) hε.le)

lemma fderiv_eq_inner_gradient (f : Space (N * 3) → ℝ) (x w : Space (N * 3)) :
    fderiv ℝ f x w = ⟪gradient f x, w⟫_ℝ := by
  simp [gradient]

/-- **The weak gradient of `φ = e^{-F_c} u`**: for smooth compactly supported `ζ`,
`∫ φ ∂_w ζ = -∫ ζ e^{-F_c} (⟪∇u, w⟫ - u ⟪∇F_c, w⟫)`. -/
theorem _root_.QuantumMechanics.SpaceDQuantumSystem.integral_gauge_fderiv {ζ : Space (N * 3) → ℝ} (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ)
    (hζc : HasCompactSupport ζ) (w : Space (N * 3)) :
    ∫ x, Real.exp (-jastrowCut R Z x) * gPart P ψ x * fderiv ℝ ζ x w =
      -∫ x, ζ x * (Real.exp (-jastrowCut R Z x) *
        (⟪Q.gGrad hψ P x, w⟫_ℝ - gPart P ψ x * ⟪gradient (jastrowCut R Z) x, w⟫_ℝ)) := by
  set B := 2 * ∑ q, |(molTerms (N := N) R Z q).coef|
  obtain ⟨Cg, hCg⟩ := exists_bound_gradient_jastrowCut (N := N) R Z
  have hu := memLp_gPart (ψ := ψ) P
  have hDw : MemLp (fun x => ⟪Q.gGrad hψ P x, w⟫_ℝ) 2 volume := by
    have h1 : (fun x => ⟪Q.gGrad hψ P x, w⟫_ℝ) = (innerSL ℝ w) ∘ Q.gGrad hψ P :=
      funext fun x => by simp [real_inner_comm]
    rw [h1]; exact (innerSL ℝ w).comp_memLp' (Q.memLp_gGrad hψ P)
  have hDζ : Continuous fun x => fderiv ℝ ζ x w :=
    (hζ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hDζs : HasCompactSupport fun x => fderiv ℝ ζ x w :=
    (hζc.fderiv (𝕜 := ℝ)).comp_left (g := fun L : Space (N * 3) →L[ℝ] ℝ => L w) (by simp)
  have hexp : ∀ ε x, Real.exp (-jastrowReg R Z ε x) ≤ Real.exp B := fun ε x => by
    have h1 := abs_jastrowReg_le (N := N) R Z ε x
    have h2 := neg_abs_le (jastrowReg R Z ε x)
    exact Real.exp_le_exp.mpr (by linarith)
  -- the left side
  have hL : Tendsto (fun ε => ∫ x, Real.exp (-jastrowReg R Z ε x) * gPart P ψ x *
      fderiv ℝ ζ x w) (𝓝[>] 0)
      (𝓝 (∫ x, Real.exp (-jastrowCut R Z x) * gPart P ψ x * fderiv ℝ ζ x w)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x => Real.exp B * (|gPart P ψ x| * |fderiv ℝ ζ x w|)) ?_ ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      exact ((contDiff_exp_neg_jastrowReg (N := N) R Z hε).continuous.aestronglyMeasurable.mul
        hu.aestronglyMeasurable).mul hDζ.aestronglyMeasurable
    · exact Eventually.of_forall fun ε => Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), mul_assoc]
        exact mul_le_mul_of_nonneg_right (hexp ε x) (by positivity)
    · exact ((hu.norm.integrable_mul ((hDζ.memLp_of_hasCompactSupport (p := 2) (μ := volume)
        hDζs).norm)).congr (Eventually.of_forall fun x => by
          simp [Real.norm_eq_abs])).const_mul _
    · exact Eventually.of_forall fun x => (((Real.continuous_exp.tendsto _).comp
        (tendsto_jastrowReg R Z x).neg).mul_const _).mul_const _
  -- the right side
  have hR : Tendsto (fun ε => ∫ x, ζ x * (Real.exp (-jastrowReg R Z ε x) *
      (⟪Q.gGrad hψ P x, w⟫_ℝ - gPart P ψ x * fderiv ℝ (jastrowReg R Z ε) x w))) (𝓝[>] 0)
      (𝓝 (∫ x, ζ x * (Real.exp (-jastrowCut R Z x) *
        (⟪Q.gGrad hψ P x, w⟫_ℝ - gPart P ψ x * ⟪gradient (jastrowCut R Z) x, w⟫_ℝ)))) := by
    have hζm : MemLp ζ 2 volume := hζ.continuous.memLp_of_hasCompactSupport hζc
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x => Real.exp B * (|ζ x| * |⟪Q.gGrad hψ P x, w⟫_ℝ| +
        |ζ x| * |gPart P ψ x| * (Cg * ‖w‖))) ?_ ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      have hDF : Continuous fun x => fderiv ℝ (jastrowReg R Z ε) x w :=
        ((contDiff_jastrowReg (N := N) R Z hε).continuous_fderiv (by simp)).clm_apply
          continuous_const
      exact hζ.continuous.aestronglyMeasurable.mul
        ((contDiff_exp_neg_jastrowReg (N := N) R Z hε).continuous.aestronglyMeasurable.mul
          (hDw.aestronglyMeasurable.sub (hu.aestronglyMeasurable.mul hDF.aestronglyMeasurable)))
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      refine Eventually.of_forall fun x => ?_
      have hg : |fderiv ℝ (jastrowReg R Z ε) x w| ≤ Cg * ‖w‖ := by
        rw [fderiv_eq_inner_gradient]
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right ((hCg x).2 ε hε) (norm_nonneg _))
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      have h1 : |⟪Q.gGrad hψ P x, w⟫_ℝ - gPart P ψ x * fderiv ℝ (jastrowReg R Z ε) x w| ≤
          |⟪Q.gGrad hψ P x, w⟫_ℝ| + |gPart P ψ x| * (Cg * ‖w‖) := by
        refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hg (abs_nonneg _)
      have h2 := hexp ε x
      have := abs_nonneg (ζ x)
      calc |ζ x| * (Real.exp (-jastrowReg R Z ε x) * |⟪Q.gGrad hψ P x, w⟫_ℝ -
            gPart P ψ x * fderiv ℝ (jastrowReg R Z ε) x w|)
          ≤ |ζ x| * (Real.exp B * (|⟪Q.gGrad hψ P x, w⟫_ℝ| + |gPart P ψ x| * (Cg * ‖w‖))) := by
            gcongr
        _ = _ := by ring
    · have h1 : Integrable (fun x => |ζ x| * |⟪Q.gGrad hψ P x, w⟫_ℝ|) :=
        (hζm.norm.integrable_mul hDw.norm).congr (Eventually.of_forall fun x => by
          simp only [Pi.mul_apply, Real.norm_eq_abs])
      have h2 : Integrable (fun x => |ζ x| * |gPart P ψ x| * (Cg * ‖w‖)) :=
        ((hζm.norm.integrable_mul hu.norm).mul_const (Cg * ‖w‖)).congr
          (Eventually.of_forall fun x => by simp only [Pi.mul_apply, Real.norm_eq_abs])
      exact (h1.add h2).const_mul _
    · filter_upwards [ae_regPt_molTerms (N := N) R Z] with x hx
      have hg := tendsto_gradient_jastrowReg R Z hx
      have hgw : Tendsto (fun ε => fderiv ℝ (jastrowReg R Z ε) x w) (𝓝[>] 0)
          (𝓝 ⟪gradient (jastrowCut R Z) x, w⟫_ℝ) := by
        simp_rw [fderiv_eq_inner_gradient]
        exact hg.inner tendsto_const_nhds
      exact tendsto_const_nhds.mul (((Real.continuous_exp.tendsto _).comp
        (tendsto_jastrowReg R Z x).neg).mul (tendsto_const_nhds.sub
          (tendsto_const_nhds.mul hgw)))
  have hkey : (fun ε => ∫ x, Real.exp (-jastrowReg R Z ε x) * gPart P ψ x * fderiv ℝ ζ x w)
      =ᶠ[𝓝[>] 0] fun ε => -∫ x, ζ x * (Real.exp (-jastrowReg R Z ε x) *
        (⟪Q.gGrad hψ P x, w⟫_ℝ - gPart P ψ x * fderiv ℝ (jastrowReg R Z ε) x w)) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact Q.integral_gauge_eps_fderiv R Z hψ P hε hζ hζc w
  exact tendsto_nhds_unique (hL.congr' hkey) hR.neg

end Gauge

end QM.Schrodinger.Kato
