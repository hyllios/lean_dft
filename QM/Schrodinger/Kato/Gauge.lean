/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import ForMathlib.Analysis.Sobolev.BesselRegularity
import ForMathlib.Analysis.LaplacianCalculus
import QM.Schrodinger.Kato.GaugeGradient

/-!
# The weak gauge equation (K2.2)

The first-order identities are in `QM.Schrodinger.Kato.GaugeGradient`. This module proves
the weak second-order equation and applies Bessel regularity.

Stage K2.2 of the Kato regularity proposal (`git show
8f005a9:docs/proposals/kato-regularity-2026-11.md`). Let `ψ` be an eigenfunction of the
molecular Hamiltonian (atomic units). For `u = Re ψ` or `u = Im ψ` and the cut-off Jastrow
factor `F = F_c`, the gauged function `φ = e^{-F} u` has weak gradient
`v = e^{-F} (∇u - u ∇F)` and solves `(-½Δ + λ) φ = f₀` weakly, with
`f₀ = ⟪∇F, v⟫ + (E + λ + ½‖∇F‖² + ½ΔF - V) φ`. The proofs regularise `F` by `F_ε` (smooth),
compute with test functions, and let `ε → 0⁺` by dominated convergence.

## Main results

* `integral_eigen_part`, `integral_fderiv_mul_part`: the eigenvalue equation and integration by
  parts for `u = P ∘ ψ` (`P = Re, Im`) against real Schwartz functions.
* `integral_gauge_fderiv`, `integral_gauge_eq`: the weak gradient and the weak equation of `φ`
  against real test functions, obtained as `ε → 0⁺` limits of the `F_ε` identities.
* `gaugePhi`, `gaugeV`, `gaugeSource`: `φ`, `v` and `f₀`, with `memLp_gaugePhi`,
  `memLp_gaugeV`, `memLp_gaugeSource` and the bound `exists_ae_abs_gaugeSource_le`
  (`|f₀| ≤ A (|φ| + ‖v‖)` a.e.).
* `integral_gaugePhi_fderiv`, `integral_besselOp_gaugePhi`: the weak gradient and the weak
  equation in the forms used by `ForMathlib.WeakRn` and `ForMathlib.bessel_regularity`.
* `gauge_ae_eq_conv`: `φ = f₀ ⋆ G_λ` and `v = f₀ ⋆ ∇G_λ` almost everywhere (K3.3).
* `exists_contDiff_gaugePhi`: `e^{-F_c} Re ψ` and `e^{-F_c} Im ψ` have `C¹` representatives with
  gradient Hölder continuous of every order `α < 1` (K5).
-/

open QuantumMechanics QuantumMechanics.SpaceDQuantumSystem

namespace QM.Schrodinger.Kato

open MeasureTheory SchwartzMap SpaceDHilbertSpace Complex Constants Filter Topology
open scoped FourierTransform InnerProductSpace Laplacian Convolution ComplexConjugate

variable {d : ℕ} (Q : SpaceDQuantumSystem d)

section Gauge

variable {N K : ℕ} (Q : SpaceDQuantumSystem (N * 3)) (R : Fin K → R3) (Z : Fin K → ℝ)
  {ψ : SpaceDHilbertSpace (N * 3)} (hψ : ψ ∈ Q.kineticSA.domain) (P : PartMap)

/-! ### The weak equation at level `ε` -/

lemma inner_gradient_eq_sum (f g : Space (N * 3) → ℝ) (x : Space (N * 3)) :
    ⟪gradient f x, gradient g x⟫_ℝ =
      ∑ i, fderiv ℝ f x (Space.basis i) * fderiv ℝ g x (Space.basis i) := by
  rw [← (Space.basis (d := N * 3)).sum_inner_mul_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fderiv_eq_inner_gradient f, fderiv_eq_inner_gradient g, real_inner_comm (Space.basis i),
    real_inner_comm (Space.basis i) (gradient g x)]

lemma gradient_neg_fun (f : Space (N * 3) → ℝ) (x : Space (N * 3)) :
    gradient (fun y => -f y) x = -gradient f x := by
  simp [gradient]

/-- `Δ e^{-F_ε} = e^{-F_ε} (‖∇F_ε‖² - ΔF_ε)`. -/
lemma laplacian_exp_neg_jastrowReg {ε : ℝ} (hε : 0 < ε) (x : Space (N * 3)) :
    (Δ (fun y => Real.exp (-jastrowReg R Z ε y)) : Space (N * 3) → ℝ) x =
      Real.exp (-jastrowReg R Z ε x) * (‖gradient (jastrowReg R Z ε) x‖ ^ 2 -
        (Δ (jastrowReg R Z ε) : Space (N * 3) → ℝ) x) := by
  have hF : ContDiffAt ℝ 2 (fun y => -jastrowReg (N := N) R Z ε y) x :=
    ((contDiff_jastrowReg R Z hε).neg.of_le (by simp)).contDiffAt
  rw [ForMathlib.laplacian_exp_comp hF, gradient_neg_fun, norm_neg]
  have h : (fun y => -jastrowReg (N := N) R Z ε y) = -jastrowReg R Z ε := rfl
  rw [h, InnerProductSpace.laplacian_neg]
  simp only [Pi.neg_apply]
  ring

/-- `Σ_i ∂_i F · P(∂_i ψ) = ⟪∇F, ∇u⟫`. -/
lemma _root_.QuantumMechanics.SpaceDQuantumSystem.sum_fderiv_mul_gGrad (f : Space (N * 3) → ℝ) (x : Space (N * 3)) :
    ∑ i, fderiv ℝ f x (Space.basis i) * P.P (Q.sobolevGrad hψ (Space.basis i) x) =
      ⟪gradient f x, Q.gGrad hψ P x⟫_ℝ := by
  rw [real_inner_comm, inner_gGrad]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fderiv_eq_inner_gradient, real_inner_comm, mul_comm]

lemma coulombSize_nonneg (x : Space (N * 3)) : 0 ≤ coulombSize (molTerms R Z) x :=
  Finset.sum_nonneg fun q _ => by unfold RTerm.dist; positivity

/-- A domination criterion: `|f| ≤ C |g| (1 + Σ 1/r_q) |h|` with `g` Schwartz and `h ∈ L²`. -/
lemma integrable_of_le_coulombSize {f : Space (N * 3) → ℝ} (hf : AEStronglyMeasurable f volume)
    (g : 𝓢(Space (N * 3), ℝ)) {h : Space (N * 3) → ℝ} (hh : MemLp h 2 volume) {C : ℝ}
    (hb : ∀ᵐ x, |f x| ≤ C * (|g x| * (1 + coulombSize (molTerms R Z) x) * |h x|)) :
    Integrable f := by
  have h1 : Integrable fun x => |g x| * |h x| :=
    ((g.memLp (μ := volume) 2).norm.integrable_mul hh.norm).congr
      (Eventually.of_forall fun x => by simp only [Pi.mul_apply, Real.norm_eq_abs])
  have h2 : Integrable fun x => |coulombSize (molTerms R Z) x • g x| * |h x| :=
    ((memLp_coulombSize_smul R Z g).norm.integrable_mul hh.norm).congr
      (Eventually.of_forall fun x => by simp only [Pi.mul_apply, Real.norm_eq_abs])
  refine ((h1.add h2).const_mul C).mono' hf (hb.mono fun x hx => ?_)
  rw [Real.norm_eq_abs]
  refine hx.trans (le_of_eq ?_)
  simp only [Pi.add_apply, smul_eq_mul, abs_mul, abs_of_nonneg (coulombSize_nonneg R Z x)]
  ring

lemma continuous_laplacian_of_contDiff {f : Space (N * 3) → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) : Continuous (Δ f : Space (N * 3) → ℝ) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  exact continuous_finsetSum _ fun i _ =>
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Space (N * 3)) ℝ _).continuous.comp
      (hf.continuous_iteratedFDeriv (m := 2) (by simp))

lemma continuous_gradient_of_contDiff {f : Space (N * 3) → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) : Continuous (gradient f) :=
  (InnerProductSpace.toDual ℝ (Space (N * 3))).symm.continuous.comp
    (hf.continuous_fderiv (by simp))

lemma integrable_coulombWeight (g : 𝓢(Space (N * 3), ℝ)) {h : Space (N * 3) → ℝ}
    (hh : MemLp h 2 volume) :
    Integrable fun x => |g x| * (1 + coulombSize (molTerms R Z) x) * |h x| := by
  have h1 : Integrable fun x => |g x| * |h x| :=
    ((g.memLp (μ := volume) 2).norm.integrable_mul hh.norm).congr
      (Eventually.of_forall fun x => by simp only [Pi.mul_apply, Real.norm_eq_abs])
  have h2 : Integrable fun x => |coulombSize (molTerms R Z) x • g x| * |h x| :=
    ((memLp_coulombSize_smul R Z g).norm.integrable_mul hh.norm).congr
      (Eventually.of_forall fun x => by simp only [Pi.mul_apply, Real.norm_eq_abs])
  refine (h1.add h2).congr (Eventually.of_forall fun x => ?_)
  simp only [Pi.add_apply, smul_eq_mul, abs_mul, abs_of_nonneg (coulombSize_nonneg R Z x)]
  ring

/-- **The weak gauge equation at level `ε`**: for real Schwartz `g`,
`∫ (-½Δg + λg) e^{-F_ε} u = ∫ g e^{-F_ε} ((E + λ - V) u + ⟪∇F_ε, ∇u⟫ - ½ ‖∇F_ε‖² u
+ ½ ΔF_ε u)`. -/
theorem _root_.QuantumMechanics.SpaceDQuantumSystem.integral_gauge_eps_eq (hm : Q.m = (ℏ : ℝ) ^ 2)
    (hQ : Q.potential = molecularPotential R (fun (_ : Fin N) k => -Z k) (fun _ _ => (1 : ℝ)))
    (hψH : ψ ∈ Q.hamiltonianOperator.closure.domain) {E : ℝ}
    (hE : Q.hamiltonianOperator.closure ⟨ψ, hψH⟩ = (E : ℂ) • ψ) (lam : ℝ) {ε : ℝ} (hε : 0 < ε)
    (g : 𝓢(Space (N * 3), ℝ)) :
    ∫ x, (-(1 / 2) * (Δ (⇑g : Space (N * 3) → ℝ)) x + lam * g x) *
        (Real.exp (-jastrowReg R Z ε x) * gPart P ψ x) =
      ∫ x, g x * (Real.exp (-jastrowReg R Z ε x) *
        ((E + lam - Q.potential x) * gPart P ψ x +
          ⟪gradient (jastrowReg R Z ε) x, Q.gGrad hψ P x⟫_ℝ -
          (1 / 2) * ‖gradient (jastrowReg R Z ε) x‖ ^ 2 * gPart P ψ x +
          (1 / 2) * (Δ (jastrowReg R Z ε) : Space (N * 3) → ℝ) x * gPart P ψ x)) := by
  set m : Space (N * 3) → ℝ := fun x => Real.exp (-jastrowReg R Z ε x) with hmdef
  set u := gPart P ψ
  set b := Space.basis (d := N * 3)
  have hms : ContDiff ℝ (⊤ : ℕ∞) m := contDiff_exp_neg_jastrowReg (N := N) R Z hε
  have hmT : m.HasTemperateGrowth := hasTemperateGrowth_exp_neg_jastrowReg R Z hε
  set gS : 𝓢(Space (N * 3), ℝ) := smulLeftCLM ℝ m g
  have hgS : ∀ x, gS x = m x * g x := fun x => by
    rw [smulLeftCLM_apply_apply hmT, smul_eq_mul]
  have hgS' : (⇑gS : Space (N * 3) → ℝ) = fun x => m x * g x := funext hgS
  set T := molecularTerms R (fun (_ : Fin N) k => -Z k) (fun _ _ => (1 : ℝ))
  have hQs : Q.potential = coulombSum T := hQ.trans (molecularPotential_eq _ _ _)
  have heig := Q.integral_eigen_part T hm hQs hψH hE P gS
  -- the test functions `h_i = ∂_i m · g`
  set hS : Fin (N * 3) → 𝓢(Space (N * 3), ℝ) := fun i =>
    LineDeriv.lineDerivOp (b i) gS - smulLeftCLM ℝ m (LineDeriv.lineDerivOp (b i) g)
  have hm1 : ∀ x, DifferentiableAt ℝ m x := fun x => hms.differentiable (by simp) x
  have hhS : ∀ i x, hS i x = fderiv ℝ m x (b i) * g x := fun i x => by
    simp only [hS, sub_apply, lineDerivOp_apply_eq_fderiv, smulLeftCLM_apply_apply hmT,
      smul_eq_mul, hgS']
    have h : HasFDerivAt (fun y => m y * g y) _ x :=
      (hm1 x).hasFDerivAt.mul (g.differentiableAt (x := x)).hasFDerivAt
    rw [h.fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
    ring
  have hhS' : ∀ i, (⇑(hS i) : Space (N * 3) → ℝ) = fun x => fderiv ℝ m x (b i) * g x :=
    fun i => funext (hhS i)
  have hfdh : ∀ i x, fderiv ℝ (⇑(hS i)) x (b i) =
      fderiv ℝ (fderiv ℝ m) x (b i) (b i) * g x + fderiv ℝ m x (b i) * fderiv ℝ g x (b i) :=
    fun i x => by
      rw [hhS' i]
      have h : HasFDerivAt (fun y => fderiv ℝ m y (b i) * g y) _ x :=
        ((differentiable_fderiv_apply hms (b i)) x).hasFDerivAt.mul
          (g.differentiableAt (x := x)).hasFDerivAt
      rw [h.fderiv]
      simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul,
        fderiv_fderiv_apply_of_contDiff hms]
      ring
  have hIBP : ∀ i, ∫ x, fderiv ℝ (⇑(hS i)) x (b i) * u x =
      -∫ x, hS i x * P.P (Q.sobolevGrad hψ (b i) x) :=
    fun i => Q.integral_fderiv_mul_part hψ P (b i) (hS i)
  -- pointwise identities
  set Lm : Space (N * 3) → ℝ := fun x => (Δ m : Space (N * 3) → ℝ) x
  have hP1 : ∀ x, (Δ (⇑gS : Space (N * 3) → ℝ)) x = m x * (Δ (⇑g : Space (N * 3) → ℝ)) x +
      2 * ∑ i, fderiv ℝ m x (b i) * fderiv ℝ g x (b i) + g x * Lm x := fun x => by
    rw [hgS', ForMathlib.laplacian_mul ((hms.of_le (by simp)).contDiffAt)
      (((g.smooth ⊤).of_le (by simp)).contDiffAt), inner_gradient_eq_sum]
  have hP2 : ∀ x, Lm x = ∑ i, fderiv ℝ (fderiv ℝ m) x (b i) (b i) := fun x =>
    laplacian_eq_sum_basis m x
  have hLap : ∀ x, Lm x = m x * (‖gradient (jastrowReg R Z ε) x‖ ^ 2 -
      (Δ (jastrowReg R Z ε) : Space (N * 3) → ℝ) x) := fun x =>
    laplacian_exp_neg_jastrowReg R Z hε x
  have hsumG : ∀ x, ∑ i, hS i x * P.P (Q.sobolevGrad hψ (b i) x) =
      -(g x * m x * ⟪gradient (jastrowReg R Z ε) x, Q.gGrad hψ P x⟫_ℝ) := fun x => by
    rw [← sum_fderiv_mul_gGrad, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hhS, show fderiv ℝ m x (b i) = -(m x * fderiv ℝ (jastrowReg R Z ε) x (b i)) from
      fderiv_exp_neg_jastrowReg_apply R Z hε x (b i)]
    ring
  set V := Q.potential
  have hL : ∀ x, (-(1 / 2) * (Δ (⇑g : Space (N * 3) → ℝ)) x + lam * g x) * (m x * u x) =
      (-(1 / 2) * (Δ (⇑gS : Space (N * 3) → ℝ)) x + V x * gS x) * u x - V x * gS x * u x +
        ∑ i, fderiv ℝ (⇑(hS i)) x (b i) * u x - (1 / 2) * (g x * Lm x * u x) +
          lam * (gS x * u x) := fun x => by
    have hsum3 : ∑ i, fderiv ℝ (⇑(hS i)) x (b i) =
        Lm x * g x + ∑ i, fderiv ℝ m x (b i) * fderiv ℝ g x (b i) := by
      simp only [hfdh, Finset.sum_add_distrib, ← Finset.sum_mul, hP2]
    rw [← Finset.sum_mul, hsum3, hP1, hgS]
    ring
  have hR : ∀ x, g x * (m x * ((E + lam - V x) * u x +
      ⟪gradient (jastrowReg R Z ε) x, Q.gGrad hψ P x⟫_ℝ -
      (1 / 2) * ‖gradient (jastrowReg R Z ε) x‖ ^ 2 * u x +
      (1 / 2) * (Δ (jastrowReg R Z ε) : Space (N * 3) → ℝ) x * u x)) =
      (E + lam) * (gS x * u x) - V x * gS x * u x -
        ∑ i, hS i x * P.P (Q.sobolevGrad hψ (b i) x) - (1 / 2) * (g x * Lm x * u x) :=
    fun x => by
      rw [hsumG, hLap, hgS]
      ring
  -- bounds
  obtain ⟨Cg, hCg⟩ := exists_bound_gradient_jastrowCut (N := N) R Z
  obtain ⟨CL, hCL⟩ := exists_abs_laplacian_jastrowReg_le (N := N) R Z
  set B := 2 * ∑ q, |(molTerms (N := N) R Z q).coef|
  have hmB : ∀ x, m x ≤ Real.exp B := fun x => by
    have h1 := abs_jastrowReg_le (N := N) R Z ε x
    have h2 := neg_abs_le (jastrowReg R Z ε x)
    exact Real.exp_le_exp.mpr (by linarith)
  have hm0 : ∀ x, 0 < m x := fun x => Real.exp_pos _
  have hu : MemLp u 2 volume := memLp_gPart P
  have hVm : Measurable V := by rw [hQs]; exact measurable_coulombSum T
  set CV := (∑ k, |Z k|) + 1
  have hVb : ∀ x, |V x| ≤ CV * coulombSize (molTerms R Z) x := fun x => by
    have h := abs_molecularPotential_le R Z x
    rw [← hQ] at h
    exact h
  have hcs := coulombSize_nonneg (N := N) R Z
  -- integrability
  have iA1 : Integrable fun x =>
      (-(1 / 2) * (Δ (⇑gS : Space (N * 3) → ℝ)) x + V x * gS x) * u x := by
    have h := Q.memLp_eigenTest T hm hQs gS
    have hre : MemLp (fun x => -(1 / 2) * (Δ (⇑gS : Space (N * 3) → ℝ)) x + V x * gS x)
        2 volume :=
      (Complex.reCLM.comp_memLp' h).ae_eq (Eventually.of_forall fun x => by simp [V])
    exact hre.integrable_mul hu
  have iA5 : Integrable fun x => gS x * u x := (gS.memLp 2).integrable_mul hu
  have iA2 : Integrable fun x => V x * gS x * u x := by
    refine integrable_of_le_coulombSize R Z
      ((hVm.aestronglyMeasurable.mul gS.continuous.aestronglyMeasurable).mul
        hu.aestronglyMeasurable) g hu (C := CV * Real.exp B) (Eventually.of_forall fun x => ?_)
    rw [abs_mul, abs_mul, hgS, abs_mul, abs_of_pos (hm0 x)]
    have hCV : 0 ≤ CV := by positivity
    have h1 : |V x| * (m x * |g x|) * |u x| ≤
        (CV * coulombSize (molTerms R Z) x) * (Real.exp B * |g x|) * |u x| :=
      mul_le_mul_of_nonneg_right (mul_le_mul (hVb x)
        (mul_le_mul_of_nonneg_right (hmB x) (abs_nonneg _)) (by positivity)
        (mul_nonneg hCV (hcs x))) (abs_nonneg _)
    refine h1.trans (le_of_eq_of_le rfl ?_)
    nlinarith [hcs x, abs_nonneg (g x), abs_nonneg (u x), Real.exp_pos B,
      mul_nonneg (mul_nonneg hCV (Real.exp_pos B).le) (mul_nonneg (abs_nonneg (g x))
        (abs_nonneg (u x)))]
  have iA3 : ∀ i, Integrable fun x => fderiv ℝ (⇑(hS i)) x (b i) * u x := fun i =>
    (memLp_fderiv_schwartz (hS i) (b i)).integrable_mul hu
  have iB : ∀ i, Integrable fun x => hS i x * P.P (Q.sobolevGrad hψ (b i) x) := fun i =>
    ((hS i).memLp (μ := volume) 2).integrable_mul (P.P.comp_memLp' (Lp.memLp _))
  have iA4 : Integrable fun x => g x * Lm x * u x := by
    set CL' := max CL 0
    refine integrable_of_le_coulombSize R Z
      ((g.continuous.aestronglyMeasurable.mul
        (continuous_laplacian_of_contDiff hms).aestronglyMeasurable).mul hu.aestronglyMeasurable)
      g hu (C := Real.exp B * (Cg ^ 2 + CL')) ?_
    filter_upwards [ae_regPt_molTerms (N := N) R Z] with x hx
    have hL1 := hCL ε hε x hx
    have hg1 := (hCg x).2 ε hε
    rw [abs_mul, abs_mul, hLap, abs_mul, abs_of_pos (hm0 x)]
    have hgn : ‖gradient (jastrowReg R Z ε) x‖ ^ 2 ≤ Cg ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hg1 2
    have hdiff : |‖gradient (jastrowReg R Z ε) x‖ ^ 2 -
        (Δ (jastrowReg R Z ε) : Space (N * 3) → ℝ) x| ≤
        (Cg ^ 2 + CL') * (1 + coulombSize (molTerms R Z) x) := by
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (by positivity)]
      have := hcs x
      have hCL' : CL ≤ CL' := le_max_left _ _
      have hCL0 : 0 ≤ CL' := le_max_right _ _
      nlinarith
    calc |g x| * (m x * |‖gradient (jastrowReg R Z ε) x‖ ^ 2 -
          (Δ (jastrowReg R Z ε) : Space (N * 3) → ℝ) x|) * |u x|
        ≤ |g x| * (Real.exp B * ((Cg ^ 2 + CL') * (1 + coulombSize (molTerms R Z) x))) *
            |u x| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul (hmB x) hdiff
            (abs_nonneg _) (Real.exp_pos _).le) (abs_nonneg _)) (abs_nonneg _)
      _ = _ := by ring
  -- integrate
  have I3 : Integrable fun x => ∑ i, fderiv ℝ (⇑(hS i)) x (b i) * u x :=
    integrable_finsetSum Finset.univ fun i _ => iA3 i
  have IB : Integrable fun x => ∑ i, hS i x * P.P (Q.sobolevGrad hψ (b i) x) :=
    integrable_finsetSum Finset.univ fun i _ => iB i
  have I12 : Integrable fun x =>
      (-(1 / 2) * (Δ (⇑gS : Space (N * 3) → ℝ)) x + V x * gS x) * u x - V x * gS x * u x :=
    iA1.sub iA2
  have I123 : Integrable fun x =>
      (-(1 / 2) * (Δ (⇑gS : Space (N * 3) → ℝ)) x + V x * gS x) * u x - V x * gS x * u x +
        ∑ i, fderiv ℝ (⇑(hS i)) x (b i) * u x := I12.add I3
  have I4c : Integrable fun x => (1 / 2) * (g x * Lm x * u x) := iA4.const_mul _
  have I1234 : Integrable fun x =>
      (-(1 / 2) * (Δ (⇑gS : Space (N * 3) → ℝ)) x + V x * gS x) * u x - V x * gS x * u x +
        ∑ i, fderiv ℝ (⇑(hS i)) x (b i) * u x - (1 / 2) * (g x * Lm x * u x) := I123.sub I4c
  have I5c : Integrable fun x => lam * (gS x * u x) := iA5.const_mul _
  have J5c : Integrable fun x => (E + lam) * (gS x * u x) := iA5.const_mul _
  have J52 : Integrable fun x => (E + lam) * (gS x * u x) - V x * gS x * u x := J5c.sub iA2
  have J52B : Integrable fun x => (E + lam) * (gS x * u x) - V x * gS x * u x -
      ∑ i, hS i x * P.P (Q.sobolevGrad hψ (b i) x) := J52.sub IB
  have heig' : ∫ x, (-(1 / 2) * (Δ (⇑gS : Space (N * 3) → ℝ)) x + V x * gS x) * u x =
      E * ∫ x, gS x * u x := heig
  rw [integral_congr_ae (Eventually.of_forall hL), integral_congr_ae (Eventually.of_forall hR)]
  rw [integral_add I1234 I5c, integral_sub I123 I4c, integral_add I12 I3, integral_sub iA1 iA2,
    integral_sub J52B I4c, integral_sub J52 IB, integral_sub J5c iA2,
    integral_finsetSum _ fun i _ => iA3 i, integral_finsetSum _ fun i _ => iB i,
    integral_const_mul, integral_const_mul, integral_const_mul, heig']
  simp only [hIBP, Finset.sum_neg_distrib]
  ring

/-- **The weak gauge equation**: for real Schwartz `g`,
`∫ (-½Δg + λg) e^{-F_c} u = ∫ g e^{-F_c} ((E + λ - V) u + ⟪∇F_c, ∇u⟫ - ½ ‖∇F_c‖² u
+ ½ ΔF_c u)`. -/
theorem _root_.QuantumMechanics.SpaceDQuantumSystem.integral_gauge_eq (hm : Q.m = (ℏ : ℝ) ^ 2)
    (hQ : Q.potential = molecularPotential R (fun (_ : Fin N) k => -Z k) (fun _ _ => (1 : ℝ)))
    (hψH : ψ ∈ Q.hamiltonianOperator.closure.domain) {E : ℝ}
    (hE : Q.hamiltonianOperator.closure ⟨ψ, hψH⟩ = (E : ℂ) • ψ) (lam : ℝ)
    (g : 𝓢(Space (N * 3), ℝ)) :
    ∫ x, (-(1 / 2) * (Δ (⇑g : Space (N * 3) → ℝ)) x + lam * g x) *
        (Real.exp (-jastrowCut R Z x) * gPart P ψ x) =
      ∫ x, g x * (Real.exp (-jastrowCut R Z x) *
        ((E + lam - Q.potential x) * gPart P ψ x +
          ⟪gradient (jastrowCut R Z) x, Q.gGrad hψ P x⟫_ℝ -
          (1 / 2) * ‖gradient (jastrowCut R Z) x‖ ^ 2 * gPart P ψ x +
          (1 / 2) * (Δ (jastrowCut R Z) : Space (N * 3) → ℝ) x * gPart P ψ x)) := by
  set u := gPart P ψ
  obtain ⟨Cg, hCg⟩ := exists_bound_gradient_jastrowCut (N := N) R Z
  obtain ⟨CL, hCL⟩ := exists_abs_laplacian_jastrowReg_le (N := N) R Z
  set CL' := max CL 0
  set B := 2 * ∑ q, |(molTerms (N := N) R Z q).coef|
  have hmB : ∀ ε x, Real.exp (-jastrowReg R Z ε x) ≤ Real.exp B := fun ε x => by
    have h1 := abs_jastrowReg_le (N := N) R Z ε x
    have h2 := neg_abs_le (jastrowReg R Z ε x)
    exact Real.exp_le_exp.mpr (by linarith)
  have hu : MemLp u 2 volume := memLp_gPart P
  have hDu : MemLp (fun x => ‖Q.gGrad hψ P x‖) 2 volume := (Q.memLp_gGrad hψ P).norm
  set T := molecularTerms R (fun (_ : Fin N) k => -Z k) (fun _ _ => (1 : ℝ))
  have hQs : Q.potential = coulombSum T := hQ.trans (molecularPotential_eq _ _ _)
  have hVm : Measurable Q.potential := by rw [hQs]; exact measurable_coulombSum T
  set CV := (∑ k, |Z k|) + 1
  have hCV : 0 ≤ CV := by positivity
  have hVb : ∀ x, |Q.potential x| ≤ CV * coulombSize (molTerms R Z) x := fun x => by
    rw [hQ]; exact abs_molecularPotential_le R Z x
  have hcs := coulombSize_nonneg (N := N) R Z
  set Lg : Space (N * 3) → ℝ := fun x => -(1 / 2) * (Δ (⇑g : Space (N * 3) → ℝ)) x + lam * g x
  have hLg : MemLp Lg 2 volume :=
    ((memLp_laplacian_schwartz g).const_mul _).add ((g.memLp 2).const_mul _)
  -- the left side
  have hL : Tendsto (fun ε => ∫ x, Lg x * (Real.exp (-jastrowReg R Z ε x) * u x)) (𝓝[>] 0)
      (𝓝 (∫ x, Lg x * (Real.exp (-jastrowCut R Z x) * u x))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x => Real.exp B * (|Lg x| * |u x|)) ?_ ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      exact hLg.aestronglyMeasurable.mul
        ((contDiff_exp_neg_jastrowReg (N := N) R Z hε).continuous.aestronglyMeasurable.mul
          hu.aestronglyMeasurable)
    · refine Eventually.of_forall fun ε => Eventually.of_forall fun x => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      have := hmB ε x
      have h0 := abs_nonneg (Lg x)
      have h1 := abs_nonneg (u x)
      nlinarith [mul_nonneg h0 h1]
    · exact ((hLg.norm.integrable_mul hu.norm).congr (Eventually.of_forall fun x => by
        simp only [Pi.mul_apply, Real.norm_eq_abs])).const_mul _
    · exact Eventually.of_forall fun x => tendsto_const_nhds.mul
        (((Real.continuous_exp.tendsto _).comp (tendsto_jastrowReg R Z x).neg).mul_const _)
  -- the right side
  set A := |E| + |lam| + CV + (1 / 2) * Cg ^ 2 + (1 / 2) * CL'
  have hR : Tendsto (fun ε => ∫ x, g x * (Real.exp (-jastrowReg R Z ε x) *
      ((E + lam - Q.potential x) * u x + ⟪gradient (jastrowReg R Z ε) x, Q.gGrad hψ P x⟫_ℝ -
        (1 / 2) * ‖gradient (jastrowReg R Z ε) x‖ ^ 2 * u x +
        (1 / 2) * (Δ (jastrowReg R Z ε) : Space (N * 3) → ℝ) x * u x))) (𝓝[>] 0)
      (𝓝 (∫ x, g x * (Real.exp (-jastrowCut R Z x) *
        ((E + lam - Q.potential x) * u x + ⟪gradient (jastrowCut R Z) x, Q.gGrad hψ P x⟫_ℝ -
          (1 / 2) * ‖gradient (jastrowCut R Z) x‖ ^ 2 * u x +
          (1 / 2) * (Δ (jastrowCut R Z) : Space (N * 3) → ℝ) x * u x)))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x => Real.exp B * (A * (|g x| * (1 + coulombSize (molTerms R Z) x) * |u x|) +
        Cg * (|g x| * ‖Q.gGrad hψ P x‖))) ?_ ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      have hc := contDiff_jastrowReg (N := N) R Z hε
      refine g.continuous.aestronglyMeasurable.mul
        ((contDiff_exp_neg_jastrowReg (N := N) R Z hε).continuous.aestronglyMeasurable.mul ?_)
      refine (((((aestronglyMeasurable_const.sub hVm.aestronglyMeasurable).mul
        hu.aestronglyMeasurable).add
        (((continuous_gradient_of_contDiff hc).aestronglyMeasurable).inner
          (Q.memLp_gGrad hψ P).aestronglyMeasurable)).sub
        ((aestronglyMeasurable_const.mul
          ((continuous_gradient_of_contDiff hc).norm.aestronglyMeasurable.pow 2)).mul
          hu.aestronglyMeasurable)).add
        ((aestronglyMeasurable_const.mul
          (continuous_laplacian_of_contDiff hc).aestronglyMeasurable).mul
          hu.aestronglyMeasurable))
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      filter_upwards [ae_regPt_molTerms (N := N) R Z] with x hx
      have hL1 := hCL ε hε x hx
      have hg1 := (hCg x).2 ε hε
      have hgn : ‖gradient (jastrowReg R Z ε) x‖ ^ 2 ≤ Cg ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hg1 2
      have hin : |⟪gradient (jastrowReg R Z ε) x, Q.gGrad hψ P x⟫_ℝ| ≤
          Cg * ‖Q.gGrad hψ P x‖ :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hg1 (norm_nonneg _))
      have hLb : |(Δ (jastrowReg R Z ε) : Space (N * 3) → ℝ) x| ≤
          CL' * (1 + coulombSize (molTerms R Z) x) :=
        hL1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith [hcs x]))
      have hCL0 : 0 ≤ CL' := le_max_right _ _
      set c := coulombSize (molTerms R Z) x
      have hc0 : 0 ≤ c := hcs x
      have hbr : |(E + lam - Q.potential x) * u x + ⟪gradient (jastrowReg R Z ε) x,
          Q.gGrad hψ P x⟫_ℝ - (1 / 2) * ‖gradient (jastrowReg R Z ε) x‖ ^ 2 * u x +
          (1 / 2) * (Δ (jastrowReg R Z ε) : Space (N * 3) → ℝ) x * u x| ≤
          A * ((1 + c) * |u x|) + Cg * ‖Q.gGrad hψ P x‖ := by
        have e1 : |(E + lam - Q.potential x) * u x| ≤ (|E| + |lam| + CV * c) * |u x| := by
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          calc |E + lam - Q.potential x| ≤ |E| + |lam| + |Q.potential x| := by
                refine (abs_sub _ _).trans ?_
                linarith [abs_add_le E lam]
            _ ≤ _ := by linarith [hVb x]
        have e2 : |(1 / 2) * ‖gradient (jastrowReg R Z ε) x‖ ^ 2 * u x| ≤
            (1 / 2) * Cg ^ 2 * |u x| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 1 / 2),
            abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgn (by norm_num))
            (abs_nonneg _)
        have e3 : |(1 / 2) * (Δ (jastrowReg R Z ε) : Space (N * 3) → ℝ) x * u x| ≤
            (1 / 2) * (CL' * (1 + c)) * |u x| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 1 / 2)]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLb (by norm_num))
            (abs_nonneg _)
        have hua := abs_nonneg (u x)
        calc _ ≤ |(E + lam - Q.potential x) * u x| +
              |⟪gradient (jastrowReg R Z ε) x, Q.gGrad hψ P x⟫_ℝ| +
              |(1 / 2) * ‖gradient (jastrowReg R Z ε) x‖ ^ 2 * u x| +
              |(1 / 2) * (Δ (jastrowReg R Z ε) : Space (N * 3) → ℝ) x * u x| := by
              refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
              refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
              exact abs_add_le _ _
          _ ≤ (|E| + |lam| + CV * c) * |u x| + Cg * ‖Q.gGrad hψ P x‖ +
              (1 / 2) * Cg ^ 2 * |u x| + (1 / 2) * (CL' * (1 + c)) * |u x| := by
              gcongr
          _ ≤ _ := by
              have h1 : (|E| + |lam| + CV * c) ≤ (|E| + |lam| + CV) * (1 + c) := by
                nlinarith [abs_nonneg E, abs_nonneg lam]
              have h2 : (1 / 2) * Cg ^ 2 ≤ (1 / 2) * Cg ^ 2 * (1 + c) := by
                nlinarith [sq_nonneg Cg]
              have k1 := mul_le_mul_of_nonneg_right h1 hua
              have k2 := mul_le_mul_of_nonneg_right h2 hua
              have hA : A * ((1 + c) * |u x|) = (|E| + |lam| + CV) * (1 + c) * |u x| +
                  (1 / 2) * Cg ^ 2 * (1 + c) * |u x| + (1 / 2) * (CL' * (1 + c)) * |u x| := by
                simp only [A]; ring
              rw [hA]
              linarith
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hga := abs_nonneg (g x)
      have hfin := mul_le_mul_of_nonneg_left (mul_le_mul (hmB ε x) hbr (abs_nonneg _)
        (Real.exp_pos _).le) hga
      refine hfin.trans (le_of_eq ?_)
      ring
    · have i1 : Integrable fun x =>
          |g x| * (1 + coulombSize (molTerms R Z) x) * |u x| := integrable_coulombWeight R Z g hu
      have i2 : Integrable fun x => |g x| * ‖Q.gGrad hψ P x‖ :=
        ((g.memLp (μ := volume) 2).norm.integrable_mul hDu).congr
          (Eventually.of_forall fun x => by simp only [Pi.mul_apply, Real.norm_eq_abs])
      exact ((i1.const_mul A).add (i2.const_mul Cg)).const_mul _
    · filter_upwards [ae_regPt_molTerms (N := N) R Z] with x hx
      have hg := tendsto_gradient_jastrowReg R Z hx
      have hl := tendsto_laplacian_jastrowReg R Z hx
      exact tendsto_const_nhds.mul (((Real.continuous_exp.tendsto _).comp
        (tendsto_jastrowReg R Z x).neg).mul ((((tendsto_const_nhds.add
          (hg.inner tendsto_const_nhds)).sub
          ((tendsto_const_nhds.mul (hg.norm.pow 2)).mul tendsto_const_nhds)).add
          ((tendsto_const_nhds.mul hl).mul tendsto_const_nhds))))
  have hkey : (fun ε => ∫ x, Lg x * (Real.exp (-jastrowReg R Z ε x) * u x)) =ᶠ[𝓝[>] 0]
      fun ε => ∫ x, g x * (Real.exp (-jastrowReg R Z ε x) *
        ((E + lam - Q.potential x) * u x + ⟪gradient (jastrowReg R Z ε) x, Q.gGrad hψ P x⟫_ℝ -
          (1 / 2) * ‖gradient (jastrowReg R Z ε) x‖ ^ 2 * u x +
          (1 / 2) * (Δ (jastrowReg R Z ε) : Space (N * 3) → ℝ) x * u x)) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact Q.integral_gauge_eps_eq R Z hψ P hm hQ hψH hE lam hε g
  exact tendsto_nhds_unique (hL.congr' hkey) hR

/-! ### Assembly: the gauged function, its gradient and its source -/

/-- `φ = e^{-F_c} u`. -/
noncomputable def gaugePhi (x : Space (N * 3)) : ℝ :=
  Real.exp (-jastrowCut R Z x) * gPart P ψ x

/-- `v = e^{-F_c} (∇u - u ∇F_c)`, the weak gradient of `φ`. -/
noncomputable def _root_.QuantumMechanics.SpaceDQuantumSystem.gaugeV (x : Space (N * 3)) : Space (N * 3) :=
  Real.exp (-jastrowCut R Z x) • (Q.gGrad hψ P x - gPart P ψ x • gradient (jastrowCut R Z) x)

/-- The source `f₀ = e^{-F_c} ((E + λ - V) u + ⟪∇F_c, ∇u⟫ - ½ ‖∇F_c‖² u + ½ ΔF_c u)`. -/
noncomputable def _root_.QuantumMechanics.SpaceDQuantumSystem.gaugeSource (E lam : ℝ) (x : Space (N * 3)) : ℝ :=
  Real.exp (-jastrowCut R Z x) * ((E + lam - Q.potential x) * gPart P ψ x +
    ⟪gradient (jastrowCut R Z) x, Q.gGrad hψ P x⟫_ℝ -
    (1 / 2) * ‖gradient (jastrowCut R Z) x‖ ^ 2 * gPart P ψ x +
    (1 / 2) * (Δ (jastrowCut R Z) : Space (N * 3) → ℝ) x * gPart P ψ x)

lemma continuous_jastrowCut : Continuous (jastrowCut (N := N) R Z) := by
  unfold jastrowCut termSum
  exact continuous_finsetSum _ fun q _ => continuous_const.mul
    ((contDiff_cutProfile (n := 0)).continuous.comp (molTerms R Z q).continuous_dist)

lemma measurable_gradient_any (f : Space (N * 3) → ℝ) : Measurable (gradient f) :=
  (InnerProductSpace.toDual ℝ (Space (N * 3))).symm.continuous.measurable.comp
    (measurable_fderiv ℝ f)

lemma measurable_laplacian_any (f : Space (N * 3) → ℝ) :
    Measurable (Δ f : Space (N * 3) → ℝ) := by
  have h : (Δ f : Space (N * 3) → ℝ) = fun x =>
      ∑ i, fderiv ℝ (fderiv ℝ f) x (Space.basis i) (Space.basis i) :=
    funext fun x => laplacian_eq_sum_basis f x
  rw [h]
  refine Finset.measurable_sum _ fun i _ => ?_
  exact (ContinuousLinearMap.apply ℝ ℝ (Space.basis i)).continuous.measurable.comp
    ((ContinuousLinearMap.apply ℝ (Space (N * 3) →L[ℝ] ℝ)
      (Space.basis i)).continuous.measurable.comp (measurable_fderiv ℝ (fderiv ℝ f)))

lemma exp_neg_jastrowCut_le (x : Space (N * 3)) :
    Real.exp (-jastrowCut R Z x) ≤ Real.exp (2 * ∑ q, |(molTerms (N := N) R Z q).coef|) := by
  have h1 := abs_jastrowCut_le (N := N) R Z x
  have h2 := neg_abs_le (jastrowCut R Z x)
  exact Real.exp_le_exp.mpr (by linarith)

lemma memLp_gaugePhi : MemLp (gaugePhi R Z P (ψ := ψ)) 2 volume := by
  have hu := memLp_gPart (ψ := ψ) P
  refine (hu.const_mul (Real.exp (2 * ∑ q, |(molTerms (N := N) R Z q).coef|))).mono
    (((Real.continuous_exp.comp (continuous_jastrowCut R Z).neg).aestronglyMeasurable).mul
      hu.aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
  simp only [gaugePhi, norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right (exp_neg_jastrowCut_le R Z x) (abs_nonneg _)

lemma _root_.QuantumMechanics.SpaceDQuantumSystem.memLp_gaugeV : MemLp (Q.gaugeV R Z hψ P) 2 volume := by
  obtain ⟨Cg, hCg⟩ := exists_bound_gradient_jastrowCut (N := N) R Z
  have hu := memLp_gPart (ψ := ψ) P
  have hD := Q.memLp_gGrad hψ P
  set eB := Real.exp (2 * ∑ q, |(molTerms (N := N) R Z q).coef|)
  have hmeas : AEStronglyMeasurable (Q.gaugeV R Z hψ P) volume :=
    ((Real.continuous_exp.comp (continuous_jastrowCut R Z).neg).aestronglyMeasurable).smul
      (hD.aestronglyMeasurable.sub (hu.aestronglyMeasurable.smul
        (measurable_gradient_any _).aestronglyMeasurable))
  refine ((hD.norm.add (hu.norm.const_mul |Cg|)).const_mul eB).mono hmeas
    (Eventually.of_forall fun x => ?_)
  have hrhs : 0 ≤ eB * (‖Q.gGrad hψ P x‖ + |Cg| * ‖gPart P ψ x‖) := by positivity
  have hn : ‖Q.gGrad hψ P x - gPart P ψ x • gradient (jastrowCut R Z) x‖ ≤
      ‖Q.gGrad hψ P x‖ + |Cg| * ‖gPart P ψ x‖ := by
    refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right (((hCg x).1).trans (le_abs_self _)) (norm_nonneg _)
  calc ‖Q.gaugeV R Z hψ P x‖ = Real.exp (-jastrowCut R Z x) *
        ‖Q.gGrad hψ P x - gPart P ψ x • gradient (jastrowCut R Z) x‖ := by
        rw [gaugeV, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    _ ≤ eB * (‖Q.gGrad hψ P x‖ + |Cg| * ‖gPart P ψ x‖) :=
        mul_le_mul (exp_neg_jastrowCut_le R Z x) hn (norm_nonneg _) (Real.exp_pos _).le
    _ = ‖eB * (‖Q.gGrad hψ P x‖ + |Cg| * ‖gPart P ψ x‖)‖ :=
        (Real.norm_of_nonneg hrhs).symm

lemma _root_.QuantumMechanics.SpaceDQuantumSystem.gaugeSource_eq (E lam : ℝ) (x : Space (N * 3)) :
    Q.gaugeSource R Z hψ P E lam x = ⟪gradient (jastrowCut R Z) x, Q.gaugeV R Z hψ P x⟫_ℝ +
      (E + lam + (1 / 2) * ‖gradient (jastrowCut R Z) x‖ ^ 2 +
        ((1 / 2) * (Δ (jastrowCut R Z) : Space (N * 3) → ℝ) x - Q.potential x)) *
        gaugePhi R Z P (ψ := ψ) x := by
  simp only [gaugeSource, gaugeV, gaugePhi, inner_smul_right, inner_sub_right,
    real_inner_self_eq_norm_sq]
  ring

lemma _root_.QuantumMechanics.SpaceDQuantumSystem.aestronglyMeasurable_gaugeSource
    (hQ : Q.potential = molecularPotential R (fun (_ : Fin N) k => -Z k) (fun _ _ => (1 : ℝ)))
    (E lam : ℝ) : AEStronglyMeasurable (Q.gaugeSource R Z hψ P E lam) volume := by
  have hVm : Measurable Q.potential := by
    rw [hQ.trans (molecularPotential_eq _ _ _)]; exact measurable_coulombSum _
  have hu := (memLp_gPart (ψ := ψ) P).aestronglyMeasurable
  have hG := (measurable_gradient_any (jastrowCut (N := N) R Z)).aestronglyMeasurable (μ := volume)
  have hL := (measurable_laplacian_any (jastrowCut (N := N) R Z)).aestronglyMeasurable (μ := volume)
  exact ((Real.continuous_exp.comp (continuous_jastrowCut R Z).neg).aestronglyMeasurable).mul
    (((((aestronglyMeasurable_const.sub hVm.aestronglyMeasurable).mul hu).add
      (hG.inner (Q.memLp_gGrad hψ P).aestronglyMeasurable)).sub
      ((aestronglyMeasurable_const.mul (hG.norm.pow 2)).mul hu)).add
      ((aestronglyMeasurable_const.mul hL).mul hu))

/-- **The source is bounded by the data**, `|f₀| ≤ A (|φ| + ‖v‖)` a.e. -/
lemma _root_.QuantumMechanics.SpaceDQuantumSystem.exists_ae_abs_gaugeSource_le
    (hQ : Q.potential = molecularPotential R (fun (_ : Fin N) k => -Z k) (fun _ _ => (1 : ℝ)))
    (E lam : ℝ) : ∃ A, ∀ᵐ x, ‖Q.gaugeSource R Z hψ P E lam x‖ ≤
      A * (‖gaugePhi R Z P (ψ := ψ) x‖ + ‖Q.gaugeV R Z hψ P x‖) := by
  obtain ⟨Cg, hCg⟩ := exists_bound_gradient_jastrowCut (N := N) R Z
  obtain ⟨Cb, hCb⟩ := exists_abs_half_laplacian_jastrowCut_sub_le (N := N) R Z
  refine ⟨|Cg| + (|E| + |lam| + (1 / 2) * Cg ^ 2 + |Cb|), ?_⟩
  filter_upwards [ae_regPt_molTerms (N := N) R Z] with x hx
  have hb := hCb x hx
  rw [← hQ] at hb
  rw [gaugeSource_eq, Real.norm_eq_abs, Real.norm_eq_abs]
  have hg := (hCg x).1
  have h1 : |⟪gradient (jastrowCut R Z) x, Q.gaugeV R Z hψ P x⟫_ℝ| ≤
      |Cg| * ‖Q.gaugeV R Z hψ P x‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hg.trans (le_abs_self _))
      (norm_nonneg _))
  have hgn : ‖gradient (jastrowCut R Z) x‖ ^ 2 ≤ Cg ^ 2 := by
    have := norm_nonneg (gradient (jastrowCut (N := N) R Z) x)
    nlinarith
  have h2 : |E + lam + (1 / 2) * ‖gradient (jastrowCut R Z) x‖ ^ 2 +
      ((1 / 2) * (Δ (jastrowCut R Z) : Space (N * 3) → ℝ) x - Q.potential x)| ≤
      |E| + |lam| + (1 / 2) * Cg ^ 2 + |Cb| := by
    have := abs_add_le E lam
    have := abs_nonneg (‖gradient (jastrowCut (N := N) R Z) x‖ ^ 2)
    refine (abs_add_le _ _).trans ?_
    refine add_le_add ?_ (hb.trans (le_abs_self _))
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2) * ‖gradient (jastrowCut R Z) x‖ ^ 2)]
    linarith
  have hφ := abs_nonneg (gaugePhi R Z P (ψ := ψ) x)
  have hv := norm_nonneg (Q.gaugeV R Z hψ P x)
  calc _ ≤ |⟪gradient (jastrowCut R Z) x, Q.gaugeV R Z hψ P x⟫_ℝ| +
        |E + lam + (1 / 2) * ‖gradient (jastrowCut R Z) x‖ ^ 2 +
          ((1 / 2) * (Δ (jastrowCut R Z) : Space (N * 3) → ℝ) x - Q.potential x)| *
          |gaugePhi R Z P (ψ := ψ) x| := by
        rw [← abs_mul]; exact abs_add_le _ _
    _ ≤ |Cg| * ‖Q.gaugeV R Z hψ P x‖ +
        (|E| + |lam| + (1 / 2) * Cg ^ 2 + |Cb|) * |gaugePhi R Z P (ψ := ψ) x| :=
        add_le_add h1 (mul_le_mul_of_nonneg_right h2 hφ)
    _ ≤ _ := by
        have := abs_nonneg Cg
        have : 0 ≤ |E| + |lam| + (1 / 2) * Cg ^ 2 + |Cb| := by positivity
        nlinarith

lemma _root_.QuantumMechanics.SpaceDQuantumSystem.memLp_gaugeSource
    (hQ : Q.potential = molecularPotential R (fun (_ : Fin N) k => -Z k) (fun _ _ => (1 : ℝ)))
    (E lam : ℝ) : MemLp (Q.gaugeSource R Z hψ P E lam) 2 volume := by
  obtain ⟨A, hA⟩ := Q.exists_ae_abs_gaugeSource_le R Z hψ P hQ E lam
  have hg : MemLp (fun x => A * (‖gaugePhi R Z P (ψ := ψ) x‖ + ‖Q.gaugeV R Z hψ P x‖)) 2 volume :=
    ((memLp_gaugePhi R Z P).norm.add (Q.memLp_gaugeV R Z hψ P).norm).const_mul A
  refine hg.mono (Q.aestronglyMeasurable_gaugeSource R Z hψ P hQ E lam) ?_
  filter_upwards [hA] with x hx
  exact hx.trans ((le_abs_self _).trans (Real.norm_eq_abs _).symm.le)

/-- **Weak gradient of `φ`** in the form used by `ForMathlib.bessel_regularity`. -/
theorem _root_.QuantumMechanics.SpaceDQuantumSystem.integral_gaugePhi_fderiv {ζ : Space (N * 3) → ℝ} (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ)
    (hζc : HasCompactSupport ζ) (w : Space (N * 3)) :
    ∫ x, gaugePhi R Z P (ψ := ψ) x * fderiv ℝ ζ x w =
      -∫ x, ζ x * ⟪Q.gaugeV R Z hψ P x, w⟫_ℝ := by
  refine (Q.integral_gauge_fderiv R Z hψ P hζ hζc w).trans ?_
  congr 2
  funext x
  simp only [gaugeV, real_inner_smul_left, inner_sub_left]

/-- **The weak equation** `(-½Δ + λ) φ = f₀`, tested against complex Schwartz functions. -/
theorem _root_.QuantumMechanics.SpaceDQuantumSystem.integral_besselOp_gaugePhi (hm : Q.m = (ℏ : ℝ) ^ 2)
    (hQ : Q.potential = molecularPotential R (fun (_ : Fin N) k => -Z k) (fun _ _ => (1 : ℝ)))
    (hψH : ψ ∈ Q.hamiltonianOperator.closure.domain) {E : ℝ}
    (hE : Q.hamiltonianOperator.closure ⟨ψ, hψH⟩ = (E : ℂ) • ψ) (lam : ℝ)
    (η : 𝓢(Space (N * 3), ℂ)) :
    ∫ x, conj (ForMathlib.besselOp lam η x) * (gaugePhi R Z P (ψ := ψ) x : ℂ) =
      ∫ x, conj (η x) * (Q.gaugeSource R Z hψ P E lam x : ℂ) := by
  set gr := SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.reCLM η
  set gi := SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.imCLM η
  set φ := gaugePhi R Z P (ψ := ψ)
  set f := Q.gaugeSource R Z hψ P E lam
  have hφ : MemLp φ 2 volume := memLp_gaugePhi R Z P
  have hf : MemLp f 2 volume := Q.memLp_gaugeSource R Z hψ P hQ E lam
  set L : 𝓢(Space (N * 3), ℝ) → Space (N * 3) → ℝ := fun g x =>
    -(1 / 2) * (Δ (⇑g : Space (N * 3) → ℝ)) x + lam * g x
  have hL : ∀ g, MemLp (L g) 2 volume := fun g =>
    ((memLp_laplacian_schwartz g).const_mul _).add ((g.memLp 2).const_mul lam)
  have key : ∀ g : 𝓢(Space (N * 3), ℝ), ∫ x, L g x * φ x = ∫ x, g x * f x := fun g =>
    Q.integral_gauge_eq R Z hψ P hm hQ hψH hE lam g
  have hI1 : ∀ g, Integrable (fun x => L g x * φ x) := fun g => (hL g).integrable_mul hφ
  have hI2 : ∀ g : 𝓢(Space (N * 3), ℝ), Integrable (fun x => g x * f x) := fun g =>
    (g.memLp 2).integrable_mul hf
  have hlhs : ∀ x, conj (ForMathlib.besselOp lam η x) * (φ x : ℂ) =
      ((L gr x * φ x : ℝ) : ℂ) - I * ((L gi x * φ x : ℝ) : ℂ) := fun x => by
    rw [besselOp_apply_eq_re_im (Q := Q) hm]
    simp only [L, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring
  have hrhs : ∀ x, conj (η x) * (f x : ℂ) =
      ((gr x * f x : ℝ) : ℂ) - I * ((gi x * f x : ℝ) : ℂ) := fun x => by
    have hx : η x = (gr x : ℂ) + I * (gi x : ℂ) := by
      simp only [gr, gi, postcompCLM_apply, Complex.reCLM_apply, Complex.imCLM_apply]
      rw [mul_comm I]; exact (Complex.re_add_im _).symm
    rw [hx]
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring
  simp_rw [hlhs, hrhs]
  have hsplit : ∀ a b : Space (N * 3) → ℝ, Integrable a → Integrable b →
      ∫ x, (((a x : ℝ) : ℂ) - I * ((b x : ℝ) : ℂ)) =
        ((∫ x, a x : ℝ) : ℂ) - I * ((∫ x, b x : ℝ) : ℂ) := fun a b ha hb => by
    have ha' : Integrable (fun x => ((a x : ℝ) : ℂ)) := ha.ofReal
    have hb' : Integrable (fun x => I * ((b x : ℝ) : ℂ)) := hb.ofReal.const_mul I
    rw [integral_sub ha' hb', integral_const_mul, integral_complex_ofReal,
      integral_complex_ofReal]
  rw [hsplit _ _ (hI1 gr) (hI1 gi), hsplit _ _ (hI2 gr) (hI2 gi), key, key]

end Gauge

/-! ### Regularity of the gauged eigenfunction -/

section Final

variable {N K : ℕ} (Q : SpaceDQuantumSystem (N * 3)) (R : Fin K → R3) (Z : Fin K → ℝ)
  {ψ : SpaceDHilbertSpace (N * 3)} (P : PartMap)

lemma _root_.QuantumMechanics.SpaceDQuantumSystem.mem_kineticSA_domain_of_closure
    (hQ : Q.potential = molecularPotential R (fun (_ : Fin N) k => -Z k) (fun _ _ => (1 : ℝ)))
    (hψH : ψ ∈ Q.hamiltonianOperator.closure.domain) : ψ ∈ Q.kineticSA.domain := by
  rw [Q.kineticSA_domain]
  rwa [Q.molecularHamiltonian_closure_domain hQ] at hψH

/-- **K3.3, integral representation.** The gauged eigenfunction `φ = e^{-F_c} (P ∘ ψ)` and its
weak gradient `v` are Bessel potentials `φ = f₀ ⋆ G_λ`, `v = f₀ ⋆ ∇G_λ` of the source `f₀`. -/
theorem _root_.QuantumMechanics.SpaceDQuantumSystem.gauge_ae_eq_conv (hN : 1 ≤ N) (hm : Q.m = (ℏ : ℝ) ^ 2)
    (hQ : Q.potential = molecularPotential R (fun (_ : Fin N) k => -Z k) (fun _ _ => (1 : ℝ)))
    (hψ : ψ ∈ Q.kineticSA.domain) (hψH : ψ ∈ Q.hamiltonianOperator.closure.domain) {E : ℝ}
    (hE : Q.hamiltonianOperator.closure ⟨ψ, hψH⟩ = (E : ℂ) • ψ) {lam : ℝ} (hlam : 0 < lam) :
    gaugePhi R Z P (ψ := ψ) =ᵐ[volume]
        (Q.gaugeSource R Z hψ P E lam ⋆[ContinuousLinearMap.lsmul ℝ ℝ]
          ForMathlib.besselKernel lam) ∧
      Q.gaugeV R Z hψ P =ᵐ[volume] (Q.gaugeSource R Z hψ P E lam ⋆[(ContinuousLinearMap.lsmul ℝ ℝ :
          ℝ →L[ℝ] Space (N * 3) →L[ℝ] Space (N * 3))] ForMathlib.besselGrad lam) := by
  have hn : 3 ≤ Module.finrank ℝ (Space (N * 3)) := by rw [Space.finrank_eq_dim]; omega
  have hφ := memLp_gaugePhi R Z P (ψ := ψ)
  have hf := Q.memLp_gaugeSource R Z hψ P hQ E lam
  have hv := Q.memLp_gaugeV R Z hψ P
  have hw := Q.integral_besselOp_gaugePhi R Z hψ P hm hQ hψH hE lam
  refine ⟨ForMathlib.ae_eq_conv_besselKernel_of_weak hlam hφ hf hw, ?_⟩
  have hD : ∀ w, LocallyIntegrable fun x => innerSL ℝ (Q.gaugeV R Z hψ P x) w := fun w => by
    have h1 : (fun x => innerSL ℝ (Q.gaugeV R Z hψ P x) w) =
        (innerSL ℝ w) ∘ Q.gaugeV R Z hψ P := funext fun x => by simp [real_inner_comm]
    rw [h1]; exact ((innerSL ℝ w).comp_memLp' hv).locallyIntegrable (by norm_num)
  have h := ForMathlib.ae_eq_conv_besselGrad_of_weak hlam hn hφ hf hw hD
    (fun ζ hζ hζc w => by
      simpa only [innerSL_apply_apply] using Q.integral_gaugePhi_fderiv R Z hψ P hζ hζc w)
  refine (EventuallyEq.of_eq (funext fun x => ?_)).trans h
  have hx : innerSL ℝ (Q.gaugeV R Z hψ P x) =
      InnerProductSpace.toDual ℝ (Space (N * 3)) (Q.gaugeV R Z hψ P x) :=
    ContinuousLinearMap.ext fun y => by simp
  rw [hx, LinearIsometryEquiv.symm_apply_apply]

/-- **K3.3/K5.** For an eigenfunction `ψ` of the molecular Hamiltonian (atomic units) and
`P = Re` or `Im`, the gauged function `e^{-F_c} (P ∘ ψ)` has a `C¹` representative whose
gradient is Hölder continuous of every order `α < 1`. -/
theorem _root_.QuantumMechanics.SpaceDQuantumSystem.exists_contDiff_gaugePhi (hN : 1 ≤ N) (hm : Q.m = (ℏ : ℝ) ^ 2)
    (hQ : Q.potential = molecularPotential R (fun (_ : Fin N) k => -Z k) (fun _ _ => (1 : ℝ)))
    (hψH : ψ ∈ Q.hamiltonianOperator.closure.domain) {E : ℝ}
    (hE : Q.hamiltonianOperator.closure ⟨ψ, hψH⟩ = (E : ℂ) • ψ) :
    ∃ φ : Space (N * 3) → ℝ, ContDiff ℝ 1 φ ∧
      φ =ᵐ[volume] (fun x => Real.exp (-jastrowCut R Z x) * P.P (ψ x)) ∧
      ∀ α : ℝ, 0 < α → α < 1 → ∃ C, ∀ x x',
        ‖fderiv ℝ φ x - fderiv ℝ φ x'‖ ≤ C * ‖x - x'‖ ^ α := by
  have hψ := Q.mem_kineticSA_domain_of_closure R Z hQ hψH
  have hn : 3 ≤ Module.finrank ℝ (Space (N * 3)) := by rw [Space.finrank_eq_dim]; omega
  obtain ⟨A, hA⟩ := Q.exists_ae_abs_gaugeSource_le R Z hψ P hQ E 1
  obtain ⟨hφG, hvG⟩ := Q.gauge_ae_eq_conv R Z P hN hm hQ hψ hψH hE one_pos
  obtain ⟨hC1, hfd, hH⟩ := ForMathlib.bessel_regularity hn one_pos (memLp_gaugePhi R Z P)
    (Q.memLp_gaugeV R Z hψ P) (Q.aestronglyMeasurable_gaugeSource R Z hψ P hQ E 1) hA hφG hvG
    (fun ζ hζ hζc w => Q.integral_gaugePhi_fderiv R Z hψ P hζ hζc w)
  refine ⟨_, hC1, hφG.symm, fun α hα0 hα1 => ?_⟩
  obtain ⟨C, hC⟩ := hH α hα0 hα1
  refine ⟨C, fun x x' => ?_⟩
  rw [hfd, hfd, ← map_sub, innerSL_apply_norm]
  exact hC x x'

end Final

end QM.Schrodinger.Kato
