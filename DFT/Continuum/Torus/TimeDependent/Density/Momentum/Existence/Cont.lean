/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Momentum.Existence.Limit
import Mathlib.Analysis.Normed.Group.Tannery
import DFT.Continuum.Torus.TimeDependent.Density.Momentum.Regularity.Continuity
import ForMathlib.Analysis.Calculus.Deriv.IntervalBound
import ForMathlib.Analysis.SpecialFunctions.Inequalities

/-!
# `H²` continuity of the limit (Lemma 3.9) by a linear restart

The paper proves `Ψ ∈ C⁰([0,T']; H²)` with the Duhamel formula for `e^{-iH₀t}`, which is not
available here. We use instead a *linear restart*: for a time `s`, let `φ_k` solve the linear
truncated equation with the potential `W_k(t)` of the `k`-th regularized solution and
`φ_k(s) = P_k Ψ(s)`. Then

* `nx_restart`: such `φ_k` exists (the solution map `x₀ ↦ φ(s)` of the linear equation is an
  injective linear endomorphism of `ℂ^{S_k}`, hence surjective), and is (anti)symmetric;
* `nx_lin_norm_sub`: two solutions of the same linear equation stay at constant distance, so
  `φ_k(t)` converges to `Ψ(t)` whenever the regularized solutions do;
* `nx_logG_le`: with `G̃_k = ‖P_k(H₀+K)φ_k‖²`, `log(1 + G̃_k)` grows at most like
  `μ B + (2 C B + μ B + 8 C²/μ)|t - s|`, for every `μ > 0`, using the dissipation of the
  regularized energy `E_k` (`(log(1+G̃) ± μ E)' ≤ 2CB + μB + 8C²/μ`); no time integrals.

The limit argument (`DensityData`-free) is in `nx_contHsN_two`: lower semicontinuity of
`‖(H₀+K)·‖²` under coefficientwise convergence gives `limsup_{t→s} ‖(H₀+K)Ψ(t)‖² ≤
‖(H₀+K)Ψ(s)‖²`, and with weak continuity this is norm continuity (`rg_radon_riesz`).

All statements here are *pending approval* (`docs/AGENTS.md` §4).
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Complex Filter Set Topology Metric
open scoped ComplexConjugate

variable {D N : ℕ} [NeZero N] {Vee : Fn D}

/-! ## The linear truncated equation -/

omit [NeZero N] in
/-- `x ↦ -i P H_W x` is additive. -/
theorem nx_lin_sub (hVee : VeeAssumption Vee) (S : Finset (Fin N → Mom D)) {W : Fn D}
    (hW : MemL2 W) (x y : NxE S) : nxLin Vee S W (x - y) = nxLin Vee S W x - nxLin Vee S W y := by
  rw [nxLin, nxLin, nxLin, nxExt_sub, hamAct_sub hVee.summable_sq hW (nx_supp_ext x).memL2N
    (nx_supp_ext y).memL2N, smul_sub, nxRes_sub]

omit [NeZero N] in
theorem nx_lin_add (hVee : VeeAssumption Vee) (S : Finset (Fin N → Mom D)) {W : Fn D}
    (hW : MemL2 W) (x y : NxE S) : nxLin Vee S W (x + y) = nxLin Vee S W x + nxLin Vee S W y := by
  have h := nx_lin_sub hVee S hW (x + y) y
  rw [add_sub_cancel_right] at h
  rw [h]; abel

/-- **Two solutions of the same linear equation stay at constant distance.** -/
theorem nx_lin_norm_sub (hD : D ≤ 3) (hVee : VeeAssumption Vee) {S : Finset (Fin N → Mom D)}
    {W : ℝ → Fn D} (hWm : ∀ t, MemHs 2 (W t)) (hWr : ∀ t, IsReal (W t)) {T : ℝ}
    {φ ψ : ℝ → NxE S}
    (hφ : ∀ t ∈ Icc 0 T, HasDerivWithinAt φ (nxLin Vee S (W t) (φ t)) (Icc 0 T) t)
    (hψ : ∀ t ∈ Icc 0 T, HasDerivWithinAt ψ (nxLin Vee S (W t) (ψ t)) (Icc 0 T) t) :
    ∀ t ∈ Icc 0 T, ‖φ t - ψ t‖ ^ 2 = ‖φ 0 - ψ 0‖ ^ 2 := by
  have hd : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun u => φ u - ψ u)
      (nxLin Vee S (W t) (φ t - ψ t)) (Icc 0 T) t := fun t ht => by
    rw [nx_lin_sub hVee S (hWm t).memL2]; exact (hφ t ht).sub (hψ t ht)
  exact ForMathlib.norm_sq_const_of_norm_preserving
    (F := fun t x => nxLin Vee S (W t) x)
    (fun t x => nx_re_inner_lin hD hVee (hWr t) (hWm t) x) hd

/-- **The linear restart**: a symmetric solution of the linear truncated equation through a
prescribed symmetric value at a time `s ∈ [0,T]`. -/
theorem nx_restart (hD : D ≤ 3) (hVee : VeeAssumption Vee) {S : Finset (Fin N → Mom D)}
    (hS : NxPermInv S) {W : ℝ → Fn D} (hWm : ∀ t, MemHs 2 (W t)) (hWr : ∀ t, IsReal (W t))
    {T : ℝ}
    (hlin : ∀ x₀ : NxE S, ∃ φ : ℝ → NxE S, φ 0 = x₀ ∧
      (∀ t ∈ Icc 0 T, HasDerivWithinAt φ (nxLin Vee S (W t) (φ t)) (Icc 0 T) t) ∧
      ∀ φ' : ℝ → NxE S, φ' 0 = x₀ →
        (∀ t ∈ Icc 0 T, HasDerivWithinAt φ' (nxLin Vee S (W t) (φ' t)) (Icc 0 T) t) →
        ∀ t ∈ Icc 0 T, φ' t = φ t)
    {s : ℝ} (hs : s ∈ Icc 0 T) {fermionic : Bool} {z : NxE S}
    (hz : IsSymm fermionic (nxExt S z)) :
    ∃ φ : ℝ → NxE S, φ s = z ∧
      (∀ t ∈ Icc 0 T, HasDerivWithinAt φ (nxLin Vee S (W t) (φ t)) (Icc 0 T) t) ∧
      ∀ t ∈ Icc 0 T, IsSymm fermionic (nxExt S (φ t)) := by
  choose sol hsol0 hsold hsolu using hlin
  have hadd : ∀ x y, ∀ t ∈ Icc 0 T, sol (x + y) t = sol x t + sol y t := fun x y => by
    refine fun t ht => (hsolu (x + y) (fun u => sol x u + sol y u) (by rw [hsol0, hsol0])
      (fun u hu => ?_) t ht).symm
    rw [nx_lin_add hVee S (hWm u).memL2]
    exact (hsold x u hu).add (hsold y u hu)
  have hsmul : ∀ (c : ℂ) x, ∀ t ∈ Icc 0 T, sol (c • x) t = c • sol x t := fun c x => by
    refine fun t ht =>
      (hsolu (c • x) (fun u => c • sol x u) (by rw [hsol0]) (fun u hu => ?_) t ht).symm
    rw [nx_lin_smul]
    exact (hsold x u hu).const_smul c
  let Fs : NxE S →ₗ[ℂ] NxE S :=
    { toFun := fun x => sol x s
      map_add' := fun x y => hadd x y s hs
      map_smul' := fun c x => hsmul c x s hs }
  have hFs : ∀ x, Fs x = sol x s := fun _ => rfl
  have hnorm : ∀ x, ‖sol x s‖ ^ 2 = ‖x‖ ^ 2 := fun x => by
    have := ForMathlib.norm_sq_const_of_norm_preserving
      (F := fun t x => nxLin Vee S (W t) x)
      (fun t x => nx_re_inner_lin hD hVee (hWr t) (hWm t) x) (hsold x) s hs
    rw [this, hsol0]
  have hinj : Function.Injective Fs := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    rw [hFs] at hx
    have := hnorm x
    rw [hx, norm_zero, zero_pow two_ne_zero] at this
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this.symm)
  obtain ⟨x₀, hx₀⟩ := (LinearMap.injective_iff_surjective.1 hinj) z
  rw [hFs] at hx₀
  refine ⟨sol x₀, hx₀, hsold x₀, ?_⟩
  have hext_inj : Function.Injective (nxExt S) := fun x y h => by
    rw [← nxRes_ext x, ← nxRes_ext y, h]
  -- the initial value is (anti)symmetric, by injectivity of the solution map
  have h0 : IsSymm fermionic (nxExt S x₀) := by
    intro σ p
    set ε : ℂ := if fermionic then ((Equiv.Perm.sign σ : ℤ) : ℂ) else 1 with hε
    have hzσ : nxPermL S σ z = ε • z := by
      apply hext_inj
      rw [nx_ext_permL hS, nxExt_smul]
      funext r; simp only [permWf, Pi.smul_apply, smul_eq_mul]; exact hz σ r
    set Lσ := LinearMap.toContinuousLinearMap (nxPermL S σ)
    have hφ : ∀ u ∈ Icc 0 T, HasDerivWithinAt (fun u => nxPermL S σ (sol x₀ u))
        (nxLin Vee S (W u) (nxPermL S σ (sol x₀ u))) (Icc 0 T) u := by
      intro u hu
      have h : HasDerivWithinAt (fun u => nxPermL S σ (sol x₀ u))
          (nxPermL S σ (nxLin Vee S (W u) (sol x₀ u))) (Icc 0 T) u :=
        ((Lσ.restrictScalars ℝ).hasFDerivAt).comp_hasDerivWithinAt u (hsold x₀ u hu)
      rwa [nx_permL_lin hS hVee] at h
    have h1 := hsolu (nxPermL S σ x₀) _ (by rw [hsol0]) hφ s hs
    have h2 : Fs (nxPermL S σ x₀) = Fs (ε • x₀) := by
      rw [hFs, hFs, ← h1, hsmul ε x₀ s hs, hx₀, hzσ]
    have h3 := congrFun (congrArg (nxExt S) (hinj h2)) p
    rw [nx_ext_permL hS, nxExt_smul] at h3
    simpa [permWf] using h3
  exact nx_isSymm_of_unique hS hVee (hsold x₀)
    (fun φ' h0' hd' u hu => hsolu x₀ φ' (by rw [h0', hsol0]) hd' u hu)
    (by rw [hsol0]; exact h0)

/-! ## Growth of `log(1 + G̃)` along the restart -/

/-- **Growth of `log(1 + G̃)`** along a symmetric solution of the linear truncated equation whose
potential is controlled by a dissipated energy `E` (see the module docstring). -/
theorem nx_logG_le (hD : D ≤ 3) (hVee : VeeAssumption Vee) (K : ℝ) :
    ∃ CG ≥ 0, ∀ (S : Finset (Fin N → Mom D)) (_ : NxPermInv S) (W : ℝ → Fn D),
      (∀ t, MemHs 2 (W t)) → (∀ t, IsReal (W t)) → ∀ (T T' : ℝ) (φ : ℝ → NxE S) (fermionic : Bool),
      T' ≤ T → (∀ t ∈ Icc 0 T, HasDerivWithinAt φ (nxLin Vee S (W t) (φ t)) (Icc 0 T) t) →
      (∀ t ∈ Icc 0 T, IsSymm fermionic (nxExt S (φ t))) → (∀ t ∈ Icc 0 T, ‖φ t‖ ^ 2 ≤ 1) →
      ∀ (E E' X : ℝ → ℝ) (B : ℝ), (∀ t ∈ Icc 0 T, HasDerivWithinAt E (E' t) (Icc 0 T) t) →
      (∀ t ∈ Icc 0 T', 0 ≤ E t ∧ E t ≤ B) → (∀ t ∈ Icc 0 T', E' t + X t ^ 2 / 2 ≤ B) →
      (∀ t ∈ Icc 0 T', 0 ≤ X t ∧ √(normHsSq 2 (W t)) ≤ B + 2 * X t) →
      ∀ μ > 0, ∀ s ∈ Icc 0 T', ∀ t ∈ Icc 0 T',
        Real.log (1 + ‖nxHK hVee S K (φ t)‖ ^ 2) ≤ Real.log (1 + ‖nxHK hVee S K (φ s)‖ ^ 2)
          + μ * B + (2 * CG * B + μ * B + 8 * CG ^ 2 / μ) * |t - s| := by
  obtain ⟨CG, hCG, hGr⟩ := nx_G_rate (N := N) hD hVee K
  refine ⟨CG, hCG, fun S hS W hWm hWr T T' φ fermionic hT' hφ hsym hl E E' X B hE hEB hdis hW
    μ hμ s hs t ht => ?_⟩
  have hGd := nx_G_deriv hD hVee K hS hWm hWr hφ hsym
  set g : ℝ → ℝ := fun u => ‖nxHK hVee S K (φ u)‖ ^ 2 with hg
  set G' : ℝ → ℝ := fun u => 2 * (nxGR Vee S K (W u) (nxExt S (φ u))).im with hG'
  set c : ℝ := 2 * CG * B + μ * B + 8 * CG ^ 2 / μ with hc
  have hsub : Icc 0 T' ⊆ Icc 0 T := Icc_subset_Icc le_rfl hT'
  have hg0 : ∀ u, 0 ≤ g u := fun u => sq_nonneg _
  have hpos : ∀ u, 0 < 1 + g u := fun u => by linarith [hg0 u]
  -- the rate of `G̃`
  have hrate : ∀ u ∈ Icc 0 T', |G' u| / (1 + g u) ≤ 2 * CG * (B + 2 * X u) := by
    intro u hu
    have hb := hGr S (W u) (nxExt S (φ u)) (nx_supp_ext _) (hWm u)
    have hgu : g u = normL2SqN (nxProj S (hamK Vee K (nxExt S (φ u)))) := nx_norm_sq_res _
    have hlu : normL2SqN (nxExt S (φ u)) ≤ 1 := by rw [← nx_norm_sq]; exact hl u (hsub hu)
    rw [← hgu] at hb
    have h1 : |G' u| ≤ 2 * (CG * √(normHsSq 2 (W u)) * (g u + 1)) := by
      rw [hG', abs_mul, abs_two]
      have := mul_le_mul_of_nonneg_left (by linarith : g u + normL2SqN (nxExt S (φ u)) ≤ g u + 1)
        (mul_nonneg hCG (Real.sqrt_nonneg (normHsSq 2 (W u))))
      linarith
    have h2 : CG * √(normHsSq 2 (W u)) * (g u + 1) ≤ CG * (B + 2 * X u) * (g u + 1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hW u hu).2 hCG) (by linarith [hg0 u])
    rw [div_le_iff₀ (hpos u)]
    have e : 2 * CG * (B + 2 * X u) * (1 + g u) = 2 * (CG * (B + 2 * X u) * (g u + 1)) := by ring
    linarith
  have hyg : ∀ u ∈ Icc 0 T', 2 * CG * (B + 2 * X u) + μ * E' u ≤ c := by
    intro u hu
    have h1 := nx_young hμ (4 * CG) (X u)
    have h2 := mul_le_mul_of_nonneg_left (hdis u hu) hμ.le
    have e : (4 * CG) ^ 2 / (2 * μ) = 8 * CG ^ 2 / μ := by field_simp; ring
    rw [hc]; nlinarith
  have hlogd : ∀ u ∈ Icc 0 T, HasDerivWithinAt (fun u => Real.log (1 + g u))
      (G' u / (1 + g u)) (Icc 0 T) u := fun u hu =>
    ((hGd u hu).const_add 1).log (hpos u).ne'
  have hEB' := hEB s hs
  have hEB'' := hEB t ht
  rcases le_total s t with hst | hts
  · have hFd : ∀ u ∈ Icc 0 T, HasDerivWithinAt (fun u => Real.log (1 + g u) + μ * E u)
        (G' u / (1 + g u) + μ * E' u) (Icc 0 T) u := fun u hu =>
      (hlogd u hu).add ((hE u hu).const_mul μ)
    have hFb : ∀ u ∈ Icc 0 T', G' u / (1 + g u) + μ * E' u ≤ c := fun u hu => by
      have := (le_abs_self (G' u)).trans_eq rfl
      have h1 : G' u / (1 + g u) ≤ |G' u| / (1 + g u) :=
        div_le_div_of_nonneg_right (le_abs_self _) (hpos u).le
      linarith [hrate u hu, hyg u hu]
    have := nx_le_of_deriv_le hT' hFd hFb hs ht hst
    rw [abs_of_nonneg (by linarith)]
    have h3 : μ * E s ≤ μ * B := mul_le_mul_of_nonneg_left hEB'.2 hμ.le
    have h4 : 0 ≤ μ * E t := mul_nonneg hμ.le hEB''.1
    linarith
  · have hFd : ∀ u ∈ Icc 0 T, HasDerivWithinAt (fun u => -Real.log (1 + g u) + μ * E u)
        (-(G' u / (1 + g u)) + μ * E' u) (Icc 0 T) u := fun u hu =>
      (hlogd u hu).neg.add ((hE u hu).const_mul μ)
    have hFb : ∀ u ∈ Icc 0 T', -(G' u / (1 + g u)) + μ * E' u ≤ c := fun u hu => by
      have h1 : -(G' u / (1 + g u)) ≤ |G' u| / (1 + g u) := by
        rw [neg_div']; exact div_le_div_of_nonneg_right (neg_le_abs _) (hpos u).le
      linarith [hrate u hu, hyg u hu]
    have := nx_le_of_deriv_le hT' hFd hFb ht hs hts
    rw [abs_of_nonpos (by linarith)]
    have h3 : μ * E t ≤ μ * B := mul_le_mul_of_nonneg_left hEB''.2 hμ.le
    have h4 : 0 ≤ μ * E s := mul_nonneg hμ.le hEB'.1
    linarith

/-! ## Helpers for the limit -/

omit [NeZero N] in
/-- `‖a‖² ≤ (1 + η) ‖b‖² + (1 + 1/η) ‖a - b‖²` in `L²`. -/
theorem nx_normL2SqN_le_eta {a b : Wf N D} (ha : MemL2N a) (hb : MemL2N b) {η : ℝ}
    (hη : 0 < η) :
    normL2SqN a ≤ (1 + η) * normL2SqN b + (1 + 1 / η) * normL2SqN (a - b) := by
  have hab := MemL2N.sub ha hb
  have hle : ∀ p, ‖a p‖ ^ 2 ≤ (1 + η) * ‖b p‖ ^ 2 + (1 + 1 / η) * ‖(a - b) p‖ ^ 2 := by
    intro p
    have h1 : ‖a p‖ ≤ ‖b p‖ + ‖(a - b) p‖ := by
      have := norm_add_le (b p) ((a - b) p)
      simpa using this
    set u := ‖b p‖; set v := ‖(a - b) p‖
    have hu : 0 ≤ u := norm_nonneg _
    have hv : 0 ≤ v := norm_nonneg _
    have h2 : 2 * u * v ≤ η * u ^ 2 + 1 / η * v ^ 2 := by
      have e : η * u ^ 2 + 1 / η * v ^ 2 - 2 * u * v = (η * u - v) ^ 2 / η := by
        field_simp; ring
      have : 0 ≤ (η * u - v) ^ 2 / η := by positivity
      linarith
    have h3 : ‖a p‖ ^ 2 ≤ (u + v) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith
  rw [normL2SqN, normL2SqN, normL2SqN, ← tsum_mul_left, ← tsum_mul_left,
    ← (hb.mul_left _).tsum_add (hab.mul_left _)]
  exact Summable.tsum_le_tsum hle ha ((hb.mul_left _).add (hab.mul_left _))

omit [NeZero N] in
/-- One coefficient of `(H₀+K)a - (H₀+K)b`. -/
theorem nx_hamK_coeff_le (hVee : VeeAssumption Vee) (K : ℝ) {a b : Wf N D} (ha : MemL2N a)
    (hb : MemL2N b) (p : Fin N → Mom D) :
    ‖hamK Vee K a p - hamK Vee K b p‖
      ≤ (kSqN p + |K| + N * N * √(∑' q, ‖Vee q‖ ^ 2)) * √(normL2SqN (a - b)) := by
  have h0 : MemL2 (0 : Fn D) := by simp [MemL2]
  have h := nx_coeff_ham_le hVee h0 h0 ha hb p
  have hz : normL2Sq ((0 : Fn D) - 0) = 0 := by simp [normL2Sq]
  have hz' : normL2Sq (0 : Fn D) = 0 := by simp [normL2Sq]
  rw [hz, hz', Real.sqrt_zero] at h
  have hab := MemL2N.sub ha hb
  have hK : ‖(K : ℂ) * a p - (K : ℂ) * b p‖ ≤ |K| * √(normL2SqN (a - b)) := by
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (nx_norm_coeff_le _ hab p))
      (abs_nonneg K)
  have e : hamK Vee K a p - hamK Vee K b p
      = (hamAct Vee 0 a p - hamAct Vee 0 b p) + ((K : ℂ) * a p - (K : ℂ) * b p) := by
    simp only [hamK, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have := Real.sqrt_nonneg (normL2SqN (a - b))
  nlinarith

omit [NeZero N] in
/-- The cutoff converges in `H²`: `‖P_k Ψ - Ψ‖_{H²} → 0` when the `S_k` exhaust the momenta. -/
theorem nx_proj_tendsto {S : ℕ → Finset (Fin N → Mom D)} (hS : ∀ p, ∀ᶠ k in atTop, p ∈ S k)
    {Ψ : Wf N D} (hΨ : MemHsN 2 Ψ) :
    Tendsto (fun k => normHsSqN 2 (nxProj (S k) Ψ - Ψ)) atTop (𝓝 0) := by
  have h := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
    (f := fun k p => (1 + kSqN p ^ 2) * ‖(nxProj (S k) Ψ - Ψ) p‖ ^ 2) (g := fun _ => (0 : ℝ))
    (bound := fun p => (1 + kSqN p ^ 2) * ‖Ψ p‖ ^ 2) hΨ (fun p => ?_) ?_
  · simpa [normHsSqN] using h
  · refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [hS p] with k hk
    simp [nxProj, hk]
  · refine Eventually.of_forall fun k p => ?_
    have hw : 0 ≤ 1 + kSqN p ^ 2 := by have := sq_nonneg (kSqN p); linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ hw
    by_cases hp : p ∈ S k <;> simp [nxProj, hp]

omit [NeZero N] in
/-- `‖Φ‖²₂ ≤ ‖Φ‖²_{H¹}`. -/
theorem nx_L2_le_H1 {Φ : Wf N D} (h : MemHsN 1 Φ) : normL2SqN Φ ≤ normHsSqN 1 Φ := by
  have hle : ∀ p, ‖Φ p‖ ^ 2 ≤ (1 + kSqN p ^ 1) * ‖Φ p‖ ^ 2 := fun p =>
    le_mul_of_one_le_left (sq_nonneg _) (by have := kSqN_nonneg p; simp only [pow_one]; linarith)
  exact Summable.tsum_le_tsum hle (Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hle h) h

/-! ## `H²` continuity of the limit -/

/-- **`Ψ ∈ C⁰([0,T']; H²)`** for a limit of regularized solutions (abstract form): `ψ_k` solve
the linear truncated equations with potentials `W_k`, controlled by dissipated energies `E_k`,
and converge to `Ψ` in `L²` at each time; `Ψ` is bounded in `H²`, (anti)symmetric, `‖Ψ‖₂ ≤ 1`
and continuous in `H¹`. -/
theorem nx_contHsN_two (hD : D ≤ 3) (hVee : VeeAssumption Vee) (K : ℝ) {T T' : ℝ}
    (hT' : T' ≤ T) {fermionic : Bool} {S : ℕ → Finset (Fin N → Mom D)}
    (hS : ∀ k, NxPermInv (S k)) (hSp : ∀ p, ∀ᶠ k in atTop, p ∈ S k)
    {W : ℕ → ℝ → Fn D} (hWm : ∀ k t, MemHs 2 (W k t)) (hWr : ∀ k t, IsReal (W k t))
    {ψ : ∀ k, ℝ → NxE (S k)}
    (hψ : ∀ k, ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (ψ k) (nxLin Vee (S k) (W k t) (ψ k t)) (Icc 0 T) t)
    (hlin : ∀ k, ∀ x₀ : NxE (S k), ∃ φ : ℝ → NxE (S k), φ 0 = x₀ ∧
      (∀ t ∈ Icc 0 T, HasDerivWithinAt φ (nxLin Vee (S k) (W k t) (φ t)) (Icc 0 T) t) ∧
      ∀ φ' : ℝ → NxE (S k), φ' 0 = x₀ →
        (∀ t ∈ Icc 0 T, HasDerivWithinAt φ' (nxLin Vee (S k) (W k t) (φ' t)) (Icc 0 T) t) →
        ∀ t ∈ Icc 0 T, φ' t = φ t)
    {E E' X : ℕ → ℝ → ℝ} {B : ℝ}
    (hE : ∀ k, ∀ t ∈ Icc 0 T, HasDerivWithinAt (E k) (E' k t) (Icc 0 T) t)
    (hEB : ∀ k, ∀ t ∈ Icc 0 T', 0 ≤ E k t ∧ E k t ≤ B)
    (hdis : ∀ k, ∀ t ∈ Icc 0 T', E' k t + X k t ^ 2 / 2 ≤ B)
    (hX : ∀ k, ∀ t ∈ Icc 0 T', 0 ≤ X k t ∧ √(normHsSq 2 (W k t)) ≤ B + 2 * X k t)
    {Ψ : ℝ → Wf N D} (hΨ2 : ∀ t ∈ Icc 0 T', MemHsN 2 (Ψ t))
    (hΨs : ∀ t ∈ Icc 0 T', IsSymm fermionic (Ψ t)) (hΨl : ∀ t ∈ Icc 0 T', normL2SqN (Ψ t) ≤ 1)
    (hconv : ∀ t ∈ Icc 0 T',
      Tendsto (fun k => normL2SqN (nxExt (S k) (ψ k t) - Ψ t)) atTop (𝓝 0))
    (hΨc : ∀ t ∈ Icc 0 T',
      Tendsto (fun t' => normHsSqN 1 (Ψ t' - Ψ t)) (𝓝[Icc 0 T'] t) (𝓝 0)) :
    ContHsN 2 Ψ T' := by
  obtain ⟨CG, hCG, hlog⟩ := nx_logG_le (N := N) hD hVee K
  obtain ⟨CH, hCH, hHK⟩ := rg_hamK_bound (N := N) hVee K
  obtain ⟨Cv, hCv, hv⟩ := ne_veeAct_bound (N := N) hVee
  have hsub : Icc 0 T' ⊆ Icc 0 T := Icc_subset_Icc le_rfl hT'
  set Gf : ℝ → ℝ := fun u => normL2SqN (hamK Vee K (Ψ u)) with hGf
  have hGf0 : ∀ u, 0 ≤ Gf u := fun u => ne_normL2SqN_nonneg _
  -- coefficients of `(H₀+K)Ψ(t)` are continuous in `t`
  have hcoefT : ∀ s ∈ Icc 0 T', ∀ p, Tendsto (fun t => hamK Vee K (Ψ t) p) (𝓝[Icc 0 T'] s)
      (𝓝 (hamK Vee K (Ψ s) p)) := by
    intro s hs p
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hL : Tendsto (fun t => (kSqN p + |K| + N * N * √(∑' q, ‖Vee q‖ ^ 2))
        * √(normL2SqN (Ψ t - Ψ s))) (𝓝[Icc 0 T'] s) (𝓝 0) := by
      have h1 : Tendsto (fun t => normL2SqN (Ψ t - Ψ s)) (𝓝[Icc 0 T'] s) (𝓝 0) :=
        squeeze_zero' (Eventually.of_forall fun _ => ne_normL2SqN_nonneg _)
          (eventually_nhdsWithin_of_forall fun t ht =>
            nx_L2_le_H1 (ne_memHsN_one (ne_memHsN_sub (hΨ2 t ht) (hΨ2 s hs))).1) (hΨc s hs)
      simpa using (h1.sqrt).const_mul (kSqN p + |K| + N * N * √(∑' q, ‖Vee q‖ ^ 2))
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (eventually_nhdsWithin_of_forall fun t ht => ?_) hL
    exact nx_hamK_coeff_le hVee K (hΨ2 t ht).memL2N (hΨ2 s hs).memL2N p
  -- Step 1: the restart bound
  have hstep : ∀ s ∈ Icc 0 T', ∀ t ∈ Icc 0 T', ∀ μ > 0, 1 + Gf t
      ≤ (1 + Gf s) * Real.exp (μ * B + (2 * CG * B + μ * B + 8 * CG ^ 2 / μ) * |t - s|) := by
    intro s hs t ht μ hμ
    set A := Real.exp (μ * B + (2 * CG * B + μ * B + 8 * CG ^ 2 / μ) * |t - s|) with hA
    have hA0 : 0 < A := Real.exp_pos _
    have hres : ∀ k, ∃ φ : ℝ → NxE (S k), φ s = nxRes (S k) (Ψ s) ∧
        (∀ u ∈ Icc 0 T, HasDerivWithinAt φ (nxLin Vee (S k) (W k u) (φ u)) (Icc 0 T) u) ∧
        ∀ u ∈ Icc 0 T, IsSymm fermionic (nxExt (S k) (φ u)) := fun k =>
      nx_restart hD hVee (hS k) (hWm k) (hWr k) (hlin k) (hsub hs)
        (by rw [nxExt_res]; exact nx_isSymm_proj (hS k) (hΨs s hs))
    choose φ hφs hφd hφsym using hres
    have hφn : ∀ k, ∀ u ∈ Icc 0 T, ‖φ k u‖ ^ 2 ≤ 1 := by
      intro k u hu
      have h0 := ForMathlib.norm_sq_const_of_norm_preserving
        (F := fun t x => nxLin Vee (S k) (W k t) x)
        (fun t x => nx_re_inner_lin hD hVee (hWr k t) (hWm k t) x) (hφd k)
      rw [h0 u hu, ← h0 s (hsub hs), hφs, nx_norm_sq_res]
      exact (nx_normL2SqN_proj_le _ (hΨ2 s hs).memL2N).trans (hΨl s hs)
    have hlk : ∀ k, 1 + ‖nxHK hVee (S k) K (φ k t)‖ ^ 2
        ≤ (1 + ‖nxHK hVee (S k) K (φ k s)‖ ^ 2) * A := by
      intro k
      have h := hlog (S k) (hS k) (W k) (hWm k) (hWr k) T T' (φ k) fermionic hT' (hφd k)
        (hφsym k) (hφn k) (E k) (E' k) (X k) B (hE k) (hEB k) (hdis k) (hX k) μ hμ s hs t ht
      have hp1 : 0 < 1 + ‖nxHK hVee (S k) K (φ k t)‖ ^ 2 := by positivity
      have hp2 : 0 < 1 + ‖nxHK hVee (S k) K (φ k s)‖ ^ 2 := by positivity
      have h2 := Real.exp_le_exp.2 h
      have e : Real.exp (Real.log (1 + ‖nxHK hVee (S k) K (φ k s)‖ ^ 2) + μ * B
          + (2 * CG * B + μ * B + 8 * CG ^ 2 / μ) * |t - s|)
          = (1 + ‖nxHK hVee (S k) K (φ k s)‖ ^ 2) * A := by
        rw [hA, add_assoc, Real.exp_add, Real.exp_log hp2]
      rwa [e, Real.exp_log hp1] at h2
    -- `G̃_k(s)` is eventually at most `G(s) + ε`
    have hGs : ∀ ε > 0, ∀ᶠ k in atTop, ‖nxHK hVee (S k) K (φ k s)‖ ^ 2 ≤ Gf s + ε := by
      intro ε hε
      set η : ℝ := ε / (2 * (Gf s + 1)) with hη
      have hη0 : 0 < η := by have := hGf0 s; positivity
      have hηG : η * Gf s ≤ ε / 2 := by
        rw [hη, div_mul_eq_mul_div, div_le_div_iff₀ (by have := hGf0 s; positivity) two_pos]
        nlinarith [hGf0 s]
      have hd := ((nx_proj_tendsto hSp (hΨ2 s hs)).const_mul ((1 + 1 / η) * CH))
      rw [mul_zero] at hd
      filter_upwards [hd.eventually (gt_mem_nhds (half_pos hε))] with k hk
      have hPs : NxSupp (S k) (nxProj (S k) (Ψ s)) := nx_supp_proj _ _
      have e1 : ‖nxHK hVee (S k) K (φ k s)‖ ^ 2
          = normL2SqN (nxProj (S k) (hamK Vee K (nxProj (S k) (Ψ s)))) := by
        rw [hφs, ← nxExt_res]; exact nx_norm_sq_res _
      have hd2 := ne_memHsN_sub (hPs.memHsN 2) (hΨ2 s hs)
      have h1 := nx_normL2SqN_proj_le (S k) (hHK _ (hPs.memHsN 2)).1
      have h2 := nx_normL2SqN_le_eta (hHK _ (hPs.memHsN 2)).1 (hHK _ (hΨ2 s hs)).1 hη0
      rw [← rg_hamK_sub hVee K (hPs.memHsN 2) (hΨ2 s hs)] at h2
      have h3 := (hHK _ hd2).2
      have h4 : (1 + 1 / η) * normL2SqN (hamK Vee K (nxProj (S k) (Ψ s) - Ψ s))
          ≤ (1 + 1 / η) * CH * normHsSqN 2 (nxProj (S k) (Ψ s) - Ψ s) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h3 (by positivity)
      rw [e1]
      have e2 : (1 + η) * normL2SqN (hamK Vee K (Ψ s)) = Gf s + η * Gf s := by ring
      linarith
    -- `ext φ_k(t) → Ψ(t)` in `L²`
    have hφL : Tendsto (fun k => normL2SqN (nxExt (S k) (φ k t) - Ψ t)) atTop (𝓝 0) := by
      have hb : ∀ k, normL2SqN (nxExt (S k) (φ k t) - Ψ t)
          ≤ 2 * normL2SqN (nxExt (S k) (ψ k s) - Ψ s)
            + 2 * normL2SqN (nxExt (S k) (ψ k t) - Ψ t) := by
        intro k
        have hn := nx_lin_norm_sub hD hVee (hWm k) (hWr k) (hφd k) (hψ k)
        have hts : ‖φ k t - ψ k t‖ ^ 2 = ‖φ k s - ψ k s‖ ^ 2 := by
          rw [hn t (hsub ht), hn s (hsub hs)]
        have e1 : normL2SqN (nxExt (S k) (φ k t) - nxExt (S k) (ψ k t))
            = ‖φ k t - ψ k t‖ ^ 2 := by
          rw [← nxExt_sub, ← nx_norm_sq]
        have e2 : ‖φ k s - ψ k s‖ ^ 2
            = normL2SqN (nxProj (S k) (Ψ s - nxExt (S k) (ψ k s))) := by
          rw [nx_norm_sq, nxExt_sub, hφs, nxExt_res]
          congr 1; funext p; by_cases hp : p ∈ S k
          · simp [nxProj, hp]
          · simp [nxProj, hp, nx_supp_ext (ψ k s) p hp]
        have hsupp := (nx_supp_ext (ψ k s)).memL2N
        have h3 := nx_normL2SqN_proj_le (S k) (MemL2N.sub (hΨ2 s hs).memL2N hsupp)
        have e3 : normL2SqN (Ψ s - nxExt (S k) (ψ k s))
            = normL2SqN (nxExt (S k) (ψ k s) - Ψ s) := by
          simp only [normL2SqN, Pi.sub_apply]; congr 1; funext pv; rw [norm_sub_rev]
        have hsplit : nxExt (S k) (φ k t) - Ψ t
            = (nxExt (S k) (φ k t) - nxExt (S k) (ψ k t)) + (nxExt (S k) (ψ k t) - Ψ t) := by abel
        rw [hsplit]
        have h4 := normL2SqN_add_le (MemL2N.sub (nx_supp_ext (φ k t)).memL2N
          (nx_supp_ext (ψ k t)).memL2N) (MemL2N.sub (nx_supp_ext (ψ k t)).memL2N
          (hΨ2 t ht).memL2N)
        linarith
      have hlim := ((hconv s hs).const_mul 2).add ((hconv t ht).const_mul 2)
      rw [mul_zero, add_zero] at hlim
      exact squeeze_zero (fun _ => ne_normL2SqN_nonneg _) hb hlim
    have hcoef : ∀ p, Tendsto (fun k => nxProj (S k) (hamK Vee K (nxExt (S k) (φ k t))) p)
        atTop (𝓝 (hamK Vee K (Ψ t) p)) := by
      intro p
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hL : Tendsto (fun k => (kSqN p + |K| + N * N * √(∑' q, ‖Vee q‖ ^ 2))
          * √(normL2SqN (nxExt (S k) (φ k t) - Ψ t))) atTop (𝓝 0) := by
        simpa using (hφL.sqrt).const_mul (kSqN p + |K| + N * N * √(∑' q, ‖Vee q‖ ^ 2))
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hL
      filter_upwards [hSp p] with k hk
      simp only [nxProj, hk, ite_true]
      exact nx_hamK_coeff_le hVee K (nx_supp_ext _).memL2N (hΨ2 t ht).memL2N p
    -- conclusion of step 1
    have hεb : ∀ ε > 0, Gf t ≤ (1 + Gf s + ε) * A - 1 := by
      intro ε hε
      refine (hHK _ (hΨ2 t ht)).1.tsum_le_of_sum_le fun F => ?_
      have hT := tendsto_finsetSum F fun p _ => ((hcoef p).norm).pow 2
      refine le_of_tendsto hT ?_
      filter_upwards [hGs ε hε] with k hk
      have h1 : ∑ p ∈ F, ‖nxProj (S k) (hamK Vee K (nxExt (S k) (φ k t))) p‖ ^ 2
          ≤ ‖nxHK hVee (S k) K (φ k t)‖ ^ 2 := by
        rw [show ‖nxHK hVee (S k) K (φ k t)‖ ^ 2
            = normL2SqN (nxProj (S k) (hamK Vee K (nxExt (S k) (φ k t)))) from nx_norm_sq_res _]
        exact Summable.sum_le_tsum F (fun _ _ => sq_nonneg _) (nx_supp_proj _ _).memL2N
      have h2 := hlk k
      have h3 : (1 + ‖nxHK hVee (S k) K (φ k s)‖ ^ 2) * A ≤ (1 + Gf s + ε) * A :=
        mul_le_mul_of_nonneg_right (by linarith) hA0.le
      linarith
    have hc : Tendsto (fun ε : ℝ => (1 + Gf s + ε) * A - 1) (𝓝[>] 0)
        (𝓝 ((1 + Gf s) * A - 1)) := by
      have h : Continuous fun ε : ℝ => (1 + Gf s + ε) * A - 1 := by fun_prop
      simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
    have := ge_of_tendsto hc (eventually_nhdsWithin_of_forall fun ε hε => hεb ε hε)
    linarith
  -- Step 2: `G(Ψ(t)) → G(Ψ(s))`
  have hGlim : ∀ s ∈ Icc 0 T', Tendsto Gf (𝓝[Icc 0 T'] s) (𝓝 (Gf s)) := by
    intro s hs
    have hB0 : 0 ≤ B := (hEB 0 s hs).1.trans (hEB 0 s hs).2
    rw [tendsto_order]
    refine ⟨fun a ha => ?_, fun a ha => ?_⟩
    · have hsum := (hHK _ (hΨ2 s hs)).1
      obtain ⟨F, hF⟩ := (hsum.hasSum.eventually (lt_mem_nhds ha)).exists
      have hFt := tendsto_finsetSum F fun p _ => ((hcoefT s hs p).norm).pow 2
      filter_upwards [hFt.eventually (lt_mem_nhds hF), self_mem_nhdsWithin] with t h1 h2
      exact h1.trans_le (Summable.sum_le_tsum F (fun _ _ => sq_nonneg _) (hHK _ (hΨ2 t h2)).1)
    · have hc : Tendsto (fun θ : ℝ => (1 + Gf s) * Real.exp θ) (𝓝 0) (𝓝 (1 + Gf s)) := by
        have h : Continuous fun θ : ℝ => (1 + Gf s) * Real.exp θ := by fun_prop
        simpa using h.tendsto 0
      obtain ⟨θ, hθ0, hθ⟩ :=
        (hc.eventually (gt_mem_nhds (by linarith : 1 + Gf s < 1 + a))).exists_gt
      set μ : ℝ := θ / (2 * (B + 1)) with hμ
      have hμ0 : 0 < μ := by positivity
      have hμB : μ * B ≤ θ / 2 := by
        rw [hμ, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]; nlinarith
      set c := 2 * CG * B + μ * B + 8 * CG ^ 2 / μ with hc'
      have hc0 : 0 ≤ c := by positivity
      set δ : ℝ := θ / (2 * (c + 1)) with hδ
      have hδ0 : 0 < δ := by positivity
      have hcδ : c * δ ≤ θ / 2 := by
        rw [hδ, mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]; nlinarith
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds s hδ0)]
        with t ht htb
      have hd : |t - s| < δ := by rw [← Real.dist_eq]; exact htb
      have h1 := hstep s hs t ht μ hμ0
      have h2 : μ * B + c * |t - s| ≤ θ := by
        have := mul_le_mul_of_nonneg_left hd.le hc0; linarith
      have h3 : (1 + Gf s) * Real.exp (μ * B + c * |t - s|) ≤ (1 + Gf s) * Real.exp θ :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h2) (by linarith [hGf0 s])
      linarith
  -- Step 3: Radon–Riesz, then `H²`
  refine ⟨hΨ2, fun s hs => ?_⟩
  have hRR := rg_radon_riesz (w := fun _ : Fin N → Mom D => (1 : ℝ)) (fun _ => zero_le_one)
    (F := 𝓝[Icc 0 T'] s) (x := fun t => hamK Vee K (Ψ t)) (x₀ := hamK Vee K (Ψ s))
    (eventually_nhdsWithin_of_forall fun t ht =>
      (hHK _ (hΨ2 t ht)).1.congr fun _ => (one_mul _).symm)
    ((hHK _ (hΨ2 s hs)).1.congr fun _ => (one_mul _).symm) (hcoefT s hs)
    (by simpa [Gf, normL2SqN] using hGlim s hs)
  simp only [one_mul] at hRR
  have hL2 : Tendsto (fun t => normL2SqN (Ψ t - Ψ s)) (𝓝[Icc 0 T'] s) (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ => ne_normL2SqN_nonneg _)
      (eventually_nhdsWithin_of_forall fun t ht =>
        nx_L2_le_H1 (ne_memHsN_one (ne_memHsN_sub (hΨ2 t ht) (hΨ2 s hs))).1) (hΨc s hs)
  have hlim : Tendsto (fun t => normL2SqN (Ψ t - Ψ s) + 3 * (normL2SqN (fun i =>
      (hamK Vee K (Ψ t) - hamK Vee K (Ψ s)) i) + Cv * normHsSqN 1 (Ψ t - Ψ s)
        + K ^ 2 * normL2SqN (Ψ t - Ψ s))) (𝓝[Icc 0 T'] s) (𝓝 0) := by
    have h := hL2.add ((((show Tendsto (fun t => normL2SqN (fun i =>
      (hamK Vee K (Ψ t) - hamK Vee K (Ψ s)) i)) (𝓝[Icc 0 T'] s) (𝓝 0) from hRR).add
      ((hΨc s hs).const_mul Cv)).add (hL2.const_mul (K ^ 2))).const_mul 3)
    simpa using h
  refine squeeze_zero' (Eventually.of_forall fun _ => ne_normHsSqN_nonneg _ _)
    (eventually_nhdsWithin_of_forall fun t ht => ?_) hlim
  set Dl := Ψ t - Ψ s with hDl
  have hD2 : MemHsN 2 Dl := ne_memHsN_sub (hΨ2 t ht) (hΨ2 s hs)
  obtain ⟨hk, hkeq⟩ := nx_H2_eq' hD2
  obtain ⟨hvm, hvle⟩ := hv Dl (ne_memHsN_one hD2).1
  have hKm : MemL2N ((K : ℂ) • Dl) := by
    refine (hD2.memL2N.mul_left (K ^ 2)).congr fun p => ?_
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
      sq_abs]
  have hHD := (hHK _ hD2).1
  have ekin : kinAct Dl = hamK Vee K Dl - veeAct Vee Dl - (K : ℂ) • Dl := by
    rw [rg_hamK_eq]; abel
  have h3 := (nx_normL2SqN_three hHD hvm hKm).2
  rw [← ekin, nx_normL2SqN_smul_real, rg_hamK_sub hVee K (hΨ2 t ht) (hΨ2 s hs)] at h3
  rw [hkeq]
  have : normL2SqN (fun i => (hamK Vee K (Ψ t) - hamK Vee K (Ψ s)) i)
      = normL2SqN (hamK Vee K (Ψ t) - hamK Vee K (Ψ s)) := rfl
  nlinarith

end DFT.Continuum.Torus.TimeDependent.Density
