/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import QM.ManyBody.Torus.ContinuityEq
import Mathlib.Analysis.Calculus.MeanValue
import ForMathlib.GroupTheory.Perm.FinPairs
import ForMathlib.Analysis.Fourier.TorusMomenta

/-!
# Toward the force balance: uniqueness, exchange symmetry and the commutator with `H_W`

For a solution `Ψ ∈ C⁰([0,T]; H²) ∩ C¹([0,T]; L²)` of `i∂ₜΨ = H_W Ψ` with `W(t)` real in `L²`, from
an (anti)symmetric initial state, the coefficient `-∇·j_Ψ(t)(k)` is differentiable in `t` with
derivative `-Δ²ρ_Ψ(k) - 2K_{ρ_Ψ}W(k) + Q_Ψ(k)` ([LLO26a, Prop. 5.1], as used in Lemma 3.10 and
Sec. 3.7 of arXiv:2611.22942). Needs `D ≤ 3` and `V_ee` as in Assumption 2.1.

The proof has three parts.
1. *Uniqueness and exchange symmetry.* Two solutions with the same data coincide: for the
   difference `δ`, `∂ₜ‖δ‖² = ⟨δ', δ⟩ + ⟨δ, δ'⟩ = 0` because the multiplication operators are
   symmetric (`shiftSymm_pot_vee` with shift `0`) and the kinetic energy is real. `H_W` commutes
   with relabelling the particles, so the relabelled solution, which equals `±Ψ` at `t = 0`,
   equals `±Ψ` for all `t`. The formula for `Q_Ψ` uses only the pair `(1, 2)`; this is where the
   symmetry enters.
2. *Product rule.* `-∇·j_Ψ(k) = iN ⟨Ψ, JΨ⟩` with `(JΦ)(p⃗) = g(p⃗) Φ̂(p⃗ + k e₁)`,
   `g(p⃗) = |p₁|² - |p₁ + k|²`. `J` is first order, so `‖JΦ‖ ≲ ‖Φ‖_{H²}`, and the difference
   quotient is controlled by `Ψ ∈ C⁰H²` and `Ψ ∈ C¹L²`, without moving `H` onto `JΨ`.
3. *The commutator.* Inserting `Ψ' = -iH_WΨ` gives
   `N ∑ g (conj Ψ̂ (H_WΨ)^∘S - conj (H_WΨ)^ Ψ̂∘S)`. The kinetic part is
   `-|k|⁴ρ̂ + (first term of Q_Ψ)` since `g² = |k|⁴ + 4(k·p₁)(k·(p₁+k))`. For a multiplication
   operator `∑_q V̂(q) Ψ̂(p⃗ - L q)`, substituting `(p⃗, q) ↦ (p⃗ - L q, -q)` in one of two
   absolutely convergent double series leaves `g(p⃗) - g(p⃗ - L q) = -2 k·(L q)₁`: this gives
   `-2K_{ρ_Ψ}W` for `W` and the second term of `Q_Ψ` for `V_ee`. Absolute convergence uses the
   weight trick of `summable_convTriple` with `JΨ, GΨ ∈ ℓ²` (`G` multiplication by `g`).

## Main results

* `IsSolution.unique`: uniqueness of solutions of the linear equation.
* `IsSolution.isSymm`: (anti)symmetry is preserved.
* `hasDerivWithinAt_pairG`: the product rule for `⟨Ψ, JΨ⟩`.
* `hasSum_commG_kin`, `hasSum_commG_mul`: the commutator, term by term.

In `DFT/Continuum/Torus/TimeDependent/Density/Momentum/Basic/`, `NonlinearPotential.lean` defines `K_ρ` and
`ForceBalance.lean` collects the terms in `fb_W_eq`, `hasSum_commG_ham` and `force_balance_eq`.

All statements here are *pending approval* (`docs/AGENTS.md` §4).
-/

open DFT DFT.Continuum DFT.Continuum.Torus DFT.Continuum.Torus.TDDFT

namespace QM.ManyBody.Torus

open Complex Filter Set Topology
open scoped ComplexConjugate

variable {D N : ℕ}

/-! ## Linearity of the Hamiltonian -/

/-- A slice `q ↦ V̂(q) Ψ̂(f q)` along an injective `f` is summable for `V̂ ∈ ℓ²`, `Ψ ∈ L²`. -/
theorem fb_summable_slice {V : Fn D} (hV : Summable fun q => ‖V q‖ ^ 2) {Ψ : Wf N D}
    (hΨ : MemL2N Ψ) {f : Mom D → (Fin N → Mom D)} (hf : Function.Injective f) :
    Summable fun q => V q * Ψ (f q) := by
  refine Summable.of_norm_bounded (hV.add (hΨ.comp_injective hf)) fun q => ?_
  simp only [Function.comp_apply, norm_mul]
  nlinarith [norm_nonneg (V q), norm_nonneg (Ψ (f q)), sq_nonneg (‖V q‖ - ‖Ψ (f q)‖)]

theorem potAct_sub {V : Fn D} (hV : Summable fun q => ‖V q‖ ^ 2) {Ψ Φ : Wf N D}
    (hΨ : MemL2N Ψ) (hΦ : MemL2N Φ) : potAct V (Ψ - Φ) = potAct V Ψ - potAct V Φ := by
  funext p
  simp only [potAct, Pi.sub_apply, mul_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hinj : Function.Injective fun q : Mom D => Function.update p j (p j - q) := by
    intro q₁ q₂ h
    have := congrFun h j
    simpa using this
  exact (fb_summable_slice hV hΨ hinj).tsum_sub (fb_summable_slice hV hΦ hinj)

theorem veeAct_sub {Vee : Fn D} (hV : Summable fun q => ‖Vee q‖ ^ 2) {Ψ Φ : Wf N D}
    (hΨ : MemL2N Ψ) (hΦ : MemL2N Φ) : veeAct Vee (Ψ - Φ) = veeAct Vee Ψ - veeAct Vee Φ := by
  funext p
  simp only [veeAct, Pi.sub_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  split_ifs with hjk
  · have hinj : Function.Injective fun q : Mom D =>
        Function.update (Function.update p j (p j - q)) k (p k + q) := by
      intro q₁ q₂ h
      have := congrFun h j
      simpa [Function.update_of_ne (ne_of_lt hjk)] using this
    simp only [mul_sub]
    exact (fb_summable_slice hV hΨ hinj).tsum_sub (fb_summable_slice hV hΦ hinj)
  · simp

/-- `H_V` is additive on `L²` for `V̂, V̂_ee ∈ ℓ²`. -/
theorem hamAct_sub {Vee V : Fn D} (hVee : Summable fun q => ‖Vee q‖ ^ 2)
    (hV : Summable fun q => ‖V q‖ ^ 2) {Ψ Φ : Wf N D} (hΨ : MemL2N Ψ) (hΦ : MemL2N Φ) :
    hamAct Vee V (Ψ - Φ) = hamAct Vee V Ψ - hamAct Vee V Φ := by
  have hk : kinAct (Ψ - Φ) = kinAct Ψ - kinAct Φ := by
    funext p; simp [kinAct, mul_sub]
  simp only [hamAct, hk, potAct_sub hV hΨ hΦ, veeAct_sub hVee hΨ hΦ]
  abel

/-! ## Uniqueness of solutions -/

/-- `‖a - b‖² ≤ 2‖a‖² + 2‖b‖²` in `L²(Λ^N)`. -/
theorem normL2SqN_sub_le {a b : Wf N D} (ha : MemL2N a) (hb : MemL2N b) :
    normL2SqN (a - b) ≤ 2 * normL2SqN a + 2 * normL2SqN b := by
  unfold normL2SqN
  rw [← tsum_mul_left, ← tsum_mul_left, ← (ha.mul_left 2).tsum_add (hb.mul_left 2)]
  exact Summable.tsum_le_tsum (fun p => norm_sub_sq_le (a p) (b p)) (ha.sub hb)
    ((ha.mul_left 2).add (hb.mul_left 2))

theorem fb_eq_zero_of_pairS {a : Wf N D} (ha : MemL2N a) (h : pairS 0 a a = 0) : a = 0 := by
  have h1 : pairS 0 a a = ((normL2SqN a : ℝ) : ℂ) := by
    simp only [pairS, add_zero, normL2SqN, Complex.ofReal_tsum]
    congr 1; funext p
    rw [Complex.conj_mul']
    push_cast; ring
  rw [h1, Complex.ofReal_eq_zero] at h
  have hsum : HasSum (fun p => ‖a p‖ ^ 2) 0 := by
    have := ha.hasSum
    rwa [show ∑' p, ‖a p‖ ^ 2 = 0 from h] at this
  have hz := (hasSum_zero_iff_of_nonneg fun _ => sq_nonneg _).mp hsum
  funext p
  have := congrFun hz p
  simpa using this

/-- The `L²` norm is conserved by `H_V` (real `V ∈ L²`): `⟨δ', δ⟩ + ⟨δ, δ'⟩ = 0` if
`iδ' = H_V δ`, `δ ∈ H²`. -/
theorem fb_pairS_zero_of_ham (hD : D ≤ 3) {Vee : Fn D} (hVee : VeeAssumption Vee) {V : Fn D}
    (hV : IsReal V) (hV2 : MemHs 0 V) {a b : Wf N D} (ha : MemHsN 2 a) (hb : MemL2N b)
    (heq : I • b = hamAct Vee V a) : pairS 0 b a + pairS 0 a b = 0 := by
  have ha2 := ha.memL2N
  have hM := shiftSymm_pot_vee hD hVee hV hV2 ha 0
  have H₁ := (summable_pairS hb ha2 0).hasSum.add (summable_pairS ha2 hb 0).hasSum
  have hbp : ∀ p, b p = -I * hamAct Vee V a p := fun p => by
    rw [← heq]; simp only [Pi.smul_apply, smul_eq_mul]; rw [← mul_assoc]; simp
  have H₂ := hM.mul_left I
  rw [mul_zero] at H₂
  refine H₁.unique (H₂.congr_fun fun p => ?_)
  simp only [hbp, hamAct, kinAct, Pi.add_apply, map_mul, map_add, map_neg, Complex.conj_I,
    Complex.conj_ofReal, add_zero]
  ring

theorem fb_tendsto_sub {F : Filter ℝ} {A B : ℝ → Wf N D} (hA : ∀ᶠ u in F, MemL2N (A u))
    (hB : ∀ᶠ u in F, MemL2N (B u)) (h1 : Tendsto (fun u => normL2SqN (A u)) F (𝓝 0))
    (h2 : Tendsto (fun u => normL2SqN (B u)) F (𝓝 0)) :
    Tendsto (fun u => normL2SqN (A u - B u)) F (𝓝 0) := by
  have hlim : Tendsto (fun u => 2 * normL2SqN (A u) + 2 * normL2SqN (B u)) F (𝓝 0) := by
    simpa using (h1.const_mul 2).add (h2.const_mul 2)
  refine squeeze_zero' (Eventually.of_forall fun _ => tsum_nonneg fun _ => sq_nonneg _) ?_ hlim
  filter_upwards [hA, hB] with u ha hb
  exact normL2SqN_sub_le ha hb

/-- **Uniqueness** of solutions of `i∂ₜΨ = H_W Ψ` in `C⁰([0,T]; H²) ∩ C¹([0,T]; L²)` for `W(t)`
real in `L²` (`D ≤ 3`, `V_ee` as in Assumption 2.1). -/
theorem IsSolution.unique (hD : D ≤ 3) {Vee : Fn D} (hVee : VeeAssumption Vee)
    {W : ℝ → Fn D} {Ψ₀ : Wf N D} {T : ℝ} (hW : ∀ t ∈ Icc 0 T, IsReal (W t) ∧ MemHs 0 (W t))
    {Ψ Φ : ℝ → Wf N D} (hΨ : IsSolution Vee W Ψ₀ T Ψ) (hΦ : IsSolution Vee W Ψ₀ T Φ) :
    ∀ t ∈ Icc 0 T, Ψ t = Φ t := by
  obtain ⟨⟨hΨ2, -⟩, hΨ0, Ψ', ⟨hΨ'L2, hΨd⟩, -, hΨeq⟩ := hΨ
  obtain ⟨⟨hΦ2, -⟩, hΦ0, Φ', ⟨hΦ'L2, hΦd⟩, -, hΦeq⟩ := hΦ
  set δ : ℝ → Wf N D := fun u => Ψ u - Φ u with hδ
  have hw : ∀ pv : Fin N → Mom D, 0 ≤ 1 + kSqN pv ^ 2 :=
    fun pv => by have := pow_nonneg (kSqN_nonneg pv) 2; linarith
  have hδ2 : ∀ u ∈ Icc 0 T, MemHsN 2 (δ u) :=
    fun u hu => summable_weighted_sub hw (hΨ2 u hu) (hΦ2 u hu)
  have hder : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun u => pairS 0 (δ u) (δ u)) 0 (Icc 0 T) t := by
    intro t ht
    have hlim : Tendsto (fun u => normL2SqN ((u - t)⁻¹ • (δ u - δ t) - (Ψ' t - Φ' t)))
        (𝓝[Icc 0 T \ {t}] t) (𝓝 0) := by
      have hmem : ∀ᶠ u in 𝓝[Icc 0 T \ {t}] t, u ∈ Icc 0 T :=
        Filter.mem_of_superset self_mem_nhdsWithin fun u hu => hu.1
      have := fb_tendsto_sub (hmem.mono fun u hu =>
          (((hΨ2 u hu).memL2N.sub (hΨ2 t ht).memL2N).smul _).sub (hΨ'L2 t ht))
        (hmem.mono fun u hu =>
          (((hΦ2 u hu).memL2N.sub (hΦ2 t ht).memL2N).smul _).sub (hΦ'L2 t ht))
        (hΨd t ht) (hΦd t ht)
      refine this.congr fun u => ?_
      congr 1
      simp only [hδ, smul_sub]
      abel
    have h := hasDerivWithinAt_pairS 0 (fun u hu => (hδ2 u hu).memL2N) ht
      ((hΨ'L2 t ht).sub (hΦ'L2 t ht)) hlim
    have heq : I • (Ψ' t - Φ' t) = hamAct Vee (W t) (δ t) := by
      rw [smul_sub, hΨeq t ht, hΦeq t ht, hamAct_sub hVee.summable_sq (hW t ht).2.summable_sq
        (hΨ2 t ht).memL2N (hΦ2 t ht).memL2N]
    rwa [fb_pairS_zero_of_ham hD hVee (hW t ht).1 (hW t ht).2 (hδ2 t ht)
      ((hΨ'L2 t ht).sub (hΦ'L2 t ht)) heq] at h
  have hconst := constant_of_has_deriv_right_zero (f := fun u => pairS 0 (δ u) (δ u))
    (a := 0) (b := T) (fun u hu => (hder u hu).continuousWithinAt) fun x hx =>
      (hder x (Ico_subset_Icc_self hx)).mono_of_mem_nhdsWithin
        (mem_of_superset (Icc_mem_nhdsGE hx.2) (Icc_subset_Icc hx.1 le_rfl))
  intro t ht
  have h0 : pairS 0 (δ t) (δ t) = 0 := by
    rw [hconst t ht]
    simp [hδ, hΨ0, hΦ0, pairS]
  exact sub_eq_zero.mp (fb_eq_zero_of_pairS (hδ2 t ht).memL2N h0)

/-! ## Exchange symmetry is preserved -/

/-- The relabelled wavefunction `p⃗ ↦ Ψ̂(p⃗ ∘ σ)`. -/
def permWf (σ : Equiv.Perm (Fin N)) (Ψ : Wf N D) : Wf N D := fun p => Ψ (p ∘ σ)

theorem kSqN_comp_perm (σ : Equiv.Perm (Fin N)) (p : Fin N → Mom D) : kSqN (p ∘ σ) = kSqN p :=
  Equiv.sum_comp σ (fun j => kSq (p j))

theorem fb_weight_perm (σ : Equiv.Perm (Fin N)) (s : ℕ) (Ψ : Wf N D) :
    (fun p => (1 + kSqN p ^ s) * ‖permWf σ Ψ p‖ ^ 2)
      = (fun p => (1 + kSqN p ^ s) * ‖Ψ p‖ ^ 2) ∘ fbPermEquiv σ := by
  funext p
  simp [permWf, fbPermEquiv, kSqN_comp_perm]

theorem memHsN_permWf (σ : Equiv.Perm (Fin N)) (s : ℕ) (Ψ : Wf N D) :
    MemHsN s (permWf σ Ψ) ↔ MemHsN s Ψ := by
  unfold MemHsN
  rw [fb_weight_perm]
  exact (fbPermEquiv σ).summable_iff (f := fun p => (1 + kSqN p ^ s) * ‖Ψ p‖ ^ 2)

theorem normHsSqN_permWf (σ : Equiv.Perm (Fin N)) (s : ℕ) (Ψ : Wf N D) :
    normHsSqN s (permWf σ Ψ) = normHsSqN s Ψ := by
  unfold normHsSqN
  rw [fb_weight_perm]
  exact (fbPermEquiv σ).tsum_eq (fun p => (1 + kSqN p ^ s) * ‖Ψ p‖ ^ 2)

theorem fb_sq_perm (σ : Equiv.Perm (Fin N)) (Ψ : Wf N D) :
    (fun p => ‖permWf σ Ψ p‖ ^ 2) = (fun p => ‖Ψ p‖ ^ 2) ∘ fbPermEquiv σ := by
  funext p
  simp [permWf, fbPermEquiv]

theorem memL2N_permWf (σ : Equiv.Perm (Fin N)) (Ψ : Wf N D) :
    MemL2N (permWf σ Ψ) ↔ MemL2N Ψ := by
  unfold MemL2N
  rw [fb_sq_perm]
  exact (fbPermEquiv σ).summable_iff (f := fun p => ‖Ψ p‖ ^ 2)

theorem normL2SqN_permWf (σ : Equiv.Perm (Fin N)) (Ψ : Wf N D) :
    normL2SqN (permWf σ Ψ) = normL2SqN Ψ := by
  unfold normL2SqN
  rw [fb_sq_perm]
  exact (fbPermEquiv σ).tsum_eq (fun p => ‖Ψ p‖ ^ 2)

theorem potAct_permWf (σ : Equiv.Perm (Fin N)) (V : Fn D) (Ψ : Wf N D) :
    potAct V (permWf σ Ψ) = permWf σ (potAct V Ψ) := by
  funext p
  simp only [potAct, permWf]
  rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun j _ => tsum_congr fun q => ?_
  rw [Function.update_comp_equiv]
  simp

theorem veeAct_permWf (σ : Equiv.Perm (Fin N)) {Vee : Fn D} (hev : ∀ q, Vee (-q) = Vee q)
    (Ψ : Wf N D) : veeAct Vee (permWf σ Ψ) = permWf σ (veeAct Vee Ψ) := by
  funext p
  simp only [veeAct, permWf]
  set P := p ∘ σ with hP
  set G : Fin N → Fin N → ℂ := fun j k =>
    ∑' q, Vee q * Ψ (Function.update (Function.update P j (P j - q)) k (P k + q)) with hG
  have hGsymm : ∀ j k, j ≠ k → G j k = G k j := by
    intro j k hjk
    simp only [hG]
    rw [← (Equiv.neg (Mom D)).tsum_eq]
    refine tsum_congr fun q => ?_
    simp only [Equiv.neg_apply, hev, sub_neg_eq_add, ← sub_eq_add_neg]
    rw [Function.update_comm hjk]
  have hre : ∀ j k, (∑' q, Vee q * Ψ
      (Function.update (Function.update p (σ j) (p (σ j) - q)) (σ k) (p (σ k) + q) ∘ σ))
      = G j k := by
    intro j k
    simp only [hG]
    refine tsum_congr fun q => ?_
    rw [Function.update_comp_equiv, Function.update_comp_equiv]
    simp [hP]
  have step1 : ∀ F : Fin N → Fin N → ℂ, ∑ j, ∑ k, F j k = ∑ j, ∑ k, F (σ j) (σ k) := fun F =>
    (Equiv.sum_comp σ _).symm.trans (Finset.sum_congr rfl fun j _ => (Equiv.sum_comp σ _).symm)
  refine (step1 _).trans ?_
  simp_rw [hre]
  exact fb_sum_pairs_perm σ G hGsymm

theorem hamAct_permWf (σ : Equiv.Perm (Fin N)) {Vee : Fn D} (hev : ∀ q, Vee (-q) = Vee q)
    (V : Fn D) (Ψ : Wf N D) : hamAct Vee V (permWf σ Ψ) = permWf σ (hamAct Vee V Ψ) := by
  have hk : kinAct (permWf σ Ψ) = permWf σ (kinAct Ψ) := by
    funext p; simp [kinAct, permWf, kSqN_comp_perm]
  simp only [hamAct, hk, potAct_permWf, veeAct_permWf σ hev]
  rfl

theorem IsSolution.perm {Vee : Fn D} (hev : ∀ q, Vee (-q) = Vee q) {W : ℝ → Fn D}
    {Ψ₀ : Wf N D} {T : ℝ} {Ψ : ℝ → Wf N D} (σ : Equiv.Perm (Fin N))
    (hsol : IsSolution Vee W Ψ₀ T Ψ) :
    IsSolution Vee W (permWf σ Ψ₀) T (fun u => permWf σ (Ψ u)) := by
  obtain ⟨⟨hH2, hc⟩, h0, Ψ', ⟨hL2, hd⟩, ⟨hc'L2, hc'⟩, heq⟩ := hsol
  refine ⟨⟨fun t ht => (memHsN_permWf σ 2 _).mpr (hH2 t ht), fun t ht => ?_⟩,
    congrArg (permWf σ) h0,
    fun u => permWf σ (Ψ' u), ⟨fun t ht => (memL2N_permWf σ _).mpr (hL2 t ht), fun t ht => ?_⟩,
    ⟨fun t ht => (memL2N_permWf σ _).mpr (hc'L2 t ht), fun t ht => ?_⟩, fun t ht => ?_⟩
  · exact (hc t ht).congr fun u => (normHsSqN_permWf σ 2 (Ψ u - Ψ t)).symm
  · exact (hd t ht).congr fun u =>
      (normL2SqN_permWf σ ((u - t)⁻¹ • (Ψ u - Ψ t) - Ψ' t)).symm
  · exact (hc' t ht).congr fun u => (normL2SqN_permWf σ (Ψ' u - Ψ' t)).symm
  · rw [hamAct_permWf σ hev, ← heq t ht]
    rfl

theorem fb_norm_smul {c : ℂ} (hc : ‖c‖ = 1) (Ψ : Wf N D) (p : Fin N → Mom D) :
    ‖(c • Ψ) p‖ = ‖Ψ p‖ := by
  simp [hc]

theorem hamAct_smul (Vee V : Fn D) (c : ℂ) (Ψ : Wf N D) :
    hamAct Vee V (c • Ψ) = c • hamAct Vee V Ψ := by
  funext p
  simp only [hamAct, kinAct, potAct, veeAct, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  simp only [mul_left_comm _ c, tsum_mul_left, Finset.mul_sum, mul_add, mul_ite, mul_zero]

theorem IsSolution.smul {Vee : Fn D} {W : ℝ → Fn D} {Ψ₀ : Wf N D} {T : ℝ} {Ψ : ℝ → Wf N D}
    {c : ℂ} (hc : ‖c‖ = 1) (hsol : IsSolution Vee W Ψ₀ T Ψ) :
    IsSolution Vee W (c • Ψ₀) T (fun u => c • Ψ u) := by
  obtain ⟨⟨hH2, hcont⟩, h0, Ψ', ⟨hL2, hd⟩, ⟨hc'L2, hc'⟩, heq⟩ := hsol
  have hHs : ∀ (s : ℕ) (X : Wf N D), MemHsN s (c • X) ↔ MemHsN s X := fun s X => by
    simp only [MemHsN, fb_norm_smul hc]
  have hnHs : ∀ (s : ℕ) (X : Wf N D), normHsSqN s (c • X) = normHsSqN s X := fun s X => by
    simp only [normHsSqN, fb_norm_smul hc]
  have hL : ∀ X : Wf N D, MemL2N (c • X) ↔ MemL2N X := fun X => by
    simp only [MemL2N, fb_norm_smul hc]
  have hnL : ∀ X : Wf N D, normL2SqN (c • X) = normL2SqN X := fun X => by
    simp only [normL2SqN, fb_norm_smul hc]
  refine ⟨⟨fun t ht => (hHs 2 _).mpr (hH2 t ht), fun t ht => ?_⟩, congrArg (c • ·) h0,
    fun u => c • Ψ' u, ⟨fun t ht => (hL _).mpr (hL2 t ht), fun t ht => ?_⟩,
    ⟨fun t ht => (hL _).mpr (hc'L2 t ht), fun t ht => ?_⟩, fun t ht => ?_⟩
  · refine (hcont t ht).congr fun u => ?_
    rw [← smul_sub, hnHs]
  · refine (hd t ht).congr fun u => ?_
    rw [← smul_sub, smul_comm, ← smul_sub, hnL]
  · refine (hc' t ht).congr fun u => ?_
    rw [← smul_sub, hnL]
  · rw [smul_comm, heq t ht, hamAct_smul]

/-- **Exchange symmetry is preserved**: a solution from an (anti)symmetric initial state is
(anti)symmetric at all times. -/
theorem IsSolution.isSymm (hD : D ≤ 3) {Vee : Fn D} (hVee : VeeAssumption Vee)
    {W : ℝ → Fn D} {Ψ₀ : Wf N D} {T : ℝ} (hW : ∀ t ∈ Icc 0 T, IsReal (W t) ∧ MemHs 0 (W t))
    {fermionic : Bool} (h0 : IsSymm fermionic Ψ₀) {Ψ : ℝ → Wf N D}
    (hsol : IsSolution Vee W Ψ₀ T Ψ) :
    ∀ t ∈ Icc 0 T, IsSymm fermionic (Ψ t) := by
  intro t ht σ p
  set ε : ℂ := if fermionic then ((Equiv.Perm.sign σ : ℤ) : ℂ) else 1 with hεdef
  have hε : ‖ε‖ = 1 := by
    rw [hεdef]
    split_ifs
    · rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    · simp
  have h1 := hsol.perm hVee.even σ
  have h2 := hsol.smul hε
  have hinit : permWf σ Ψ₀ = ε • Ψ₀ := by
    funext p
    exact h0 σ p
  rw [hinit] at h1
  exact congrFun (IsSolution.unique hD hVee hW h1 h2 t ht) p

/-! ## The current as a weighted shifted pairing -/

section ForceBalance

variable [NeZero N]

/-- The symbol `g(p⃗) = |p₁|² - |p₁ + k|²` of the current: `-∇·j_Ψ(k) = iN ∑ g Ψ̄ SΨ`. -/
noncomputable def fbG (m : Mom D) (p : Fin N → Mom D) : ℝ := kSq (p 0) - kSq (p 0 + m)

private theorem fb_sq_bound {a b K c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b ≤ 3 * K + 2 * c) : (a - b) ^ 2 ≤ (18 + 8 * c ^ 2) * (1 + K ^ 2) := by
  have hK : 0 ≤ 3 * K + 2 * c := by linarith
  have h1 : (a - b) ^ 2 ≤ (a + b) ^ 2 := by nlinarith [mul_nonneg ha hb]
  have h2 : (a + b) ^ 2 ≤ (3 * K + 2 * c) ^ 2 := pow_le_pow_left₀ (by linarith) hab 2
  nlinarith [sq_nonneg (3 * K - 2 * c), sq_nonneg (c * K)]

theorem fbG_sq_le (m : Mom D) (p : Fin N → Mom D) :
    fbG m p ^ 2 ≤ fbConst m * (1 + kSqN p ^ 2) := by
  have h1 := kSq_le_kSqN p 0
  have h2 := kSq_sub_le (p 0) (-m)
  rw [sub_neg_eq_add, kSq_neg] at h2
  exact fb_sq_bound (kSq_nonneg _) (kSq_nonneg _) (by linarith)

theorem fbG_sq_le_shift (m : Mom D) (p : Fin N → Mom D) :
    fbG m p ^ 2 ≤ fbConst m * (1 + kSqN (p + Pi.single 0 m) ^ 2) := by
  have h1 := kSq_le_kSqN (p + Pi.single 0 m) 0
  have h2 := kSq_sub_le (p 0 + m) m
  simp only [Pi.add_apply, Pi.single_eq_same, add_sub_cancel_right] at h1 h2
  exact fb_sq_bound (kSq_nonneg _) (kSq_nonneg _) (by linarith)

/-- `(JΦ)(p⃗) = g(p⃗) Φ̂(p⃗ + k e₁)`. -/
noncomputable def fbJ (m : Mom D) (b : Wf N D) : Wf N D := fun p =>
  (fbG m p : ℂ) * b (p + Pi.single 0 m)

/-- `(GΦ)(p⃗) = g(p⃗) Φ̂(p⃗)`. -/
noncomputable def fbM (m : Mom D) (a : Wf N D) : Wf N D := fun p => (fbG m p : ℂ) * a p

theorem fb_norm_sq_fbJ (m : Mom D) (b : Wf N D) (p : Fin N → Mom D) :
    ‖fbJ m b p‖ ^ 2 ≤ fbConst m * ((1 + kSqN (p + Pi.single 0 m) ^ 2)
      * ‖b (p + Pi.single 0 m)‖ ^ 2) := by
  simp only [fbJ, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (fbG_sq_le_shift m p) (sq_nonneg _)

theorem fb_norm_sq_fbM (m : Mom D) (a : Wf N D) (p : Fin N → Mom D) :
    ‖fbM m a p‖ ^ 2 ≤ fbConst m * ((1 + kSqN p ^ 2) * ‖a p‖ ^ 2) := by
  simp only [fbM, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (fbG_sq_le m p) (sq_nonneg _)

omit [NeZero N] in
theorem MemHsN.fb_shift {b : Wf N D} (hb : MemHsN 2 b) (s : Fin N → Mom D) :
    Summable fun p => (1 + kSqN (p + s) ^ 2) * ‖b (p + s)‖ ^ 2 :=
  (Equiv.addRight s).summable_iff (f := fun p => (1 + kSqN p ^ 2) * ‖b p‖ ^ 2) |>.mpr hb

theorem memL2N_fbJ (m : Mom D) {b : Wf N D} (hb : MemHsN 2 b) : MemL2N (fbJ m b) :=
  Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fb_norm_sq_fbJ m b)
    ((hb.fb_shift _).mul_left _)

theorem memL2N_fbM (m : Mom D) {a : Wf N D} (ha : MemHsN 2 a) : MemL2N (fbM m a) :=
  Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fb_norm_sq_fbM m a) (ha.mul_left _)

theorem normL2SqN_fbJ_le (m : Mom D) {b : Wf N D} (hb : MemHsN 2 b) :
    normL2SqN (fbJ m b) ≤ fbConst m * normHsSqN 2 b := by
  unfold normL2SqN normHsSqN
  rw [← (Equiv.addRight (Pi.single 0 m : Fin N → Mom D)).tsum_eq
    (fun p => (1 + kSqN p ^ 2) * ‖b p‖ ^ 2), ← tsum_mul_left]
  exact Summable.tsum_le_tsum (fb_norm_sq_fbJ m b) (memL2N_fbJ m hb)
    ((hb.fb_shift _).mul_left _)

theorem normL2SqN_fbM_le (m : Mom D) {a : Wf N D} (ha : MemHsN 2 a) :
    normL2SqN (fbM m a) ≤ fbConst m * normHsSqN 2 a := by
  unfold normL2SqN normHsSqN
  rw [← tsum_mul_left]
  exact Summable.tsum_le_tsum (fb_norm_sq_fbM m a) (memL2N_fbM m ha) (ha.mul_left _)

/-- The weighted shifted pairing `∑_{p⃗} g(p⃗) conj â(p⃗) b̂(p⃗ + k e₁)`. -/
noncomputable def pairG (m : Mom D) (a b : Wf N D) : ℂ :=
  ∑' p, (fbG m p : ℂ) * (conj (a p) * b (p + Pi.single 0 m))

theorem pairG_eq_left (m : Mom D) (a b : Wf N D) : pairG m a b = pairS 0 a (fbJ m b) := by
  simp only [pairG, pairS, fbJ, add_zero]
  congr 1; funext p; ring

theorem pairG_eq_right (m : Mom D) (a b : Wf N D) :
    pairG m a b = pairS (Pi.single 0 m) (fbM m a) b := by
  simp only [pairG, pairS, fbM, map_mul, Complex.conj_ofReal]
  congr 1; funext p; ring

theorem summable_pairG_left (m : Mom D) {a b : Wf N D} (ha : MemL2N a) (hb : MemHsN 2 b) :
    Summable fun p => (fbG m p : ℂ) * (conj (a p) * b (p + Pi.single 0 m)) :=
  (summable_pairS ha (memL2N_fbJ m hb) 0).congr fun p => by simp only [fbJ, add_zero]; ring

theorem summable_pairG_right (m : Mom D) {a b : Wf N D} (ha : MemHsN 2 a) (hb : MemL2N b) :
    Summable fun p => (fbG m p : ℂ) * (conj (a p) * b (p + Pi.single 0 m)) :=
  (summable_pairS (memL2N_fbM m ha) hb _).congr fun p => by
    simp only [fbM, map_mul, Complex.conj_ofReal]; ring

theorem norm_pairG_le_left (m : Mom D) {a b : Wf N D} (ha : MemL2N a) (hb : MemHsN 2 b) :
    ‖pairG m a b‖ ≤ √(normL2SqN a) * √(fbConst m * normHsSqN 2 b) := by
  rw [pairG_eq_left]
  exact (norm_pairS_le ha (memL2N_fbJ m hb) 0).trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (normL2SqN_fbJ_le m hb)) (Real.sqrt_nonneg _))

theorem norm_pairG_le_right (m : Mom D) {a b : Wf N D} (ha : MemHsN 2 a) (hb : MemL2N b) :
    ‖pairG m a b‖ ≤ √(fbConst m * normHsSqN 2 a) * √(normL2SqN b) := by
  rw [pairG_eq_right]
  exact (norm_pairS_le (memL2N_fbM m ha) hb _).trans (mul_le_mul_of_nonneg_right
    (Real.sqrt_le_sqrt (normL2SqN_fbM_le m ha)) (Real.sqrt_nonneg _))

/-- `-∇·j_Φ(k) = iN ∑_{p⃗} g(p⃗) conj Φ̂(p⃗) Φ̂(p⃗ + k e₁)` for `Φ ∈ H²`. -/
theorem neg_divCurrent_eq_pairG (m : Mom D) {Φ : Wf N D} (hΦ : MemHsN 2 Φ) :
    -divCurrent Φ m = I * N * pairG m Φ Φ := by
  have hΦ2 := hΦ.memL2N
  have hK := (summable_pairS hΦ2 hΦ.lapOne (Pi.single 0 m)).hasSum.sub
    (summable_pairS hΦ.lapOne hΦ2 (Pi.single 0 m)).hasSum
  have hval : pairS (Pi.single 0 m) Φ (lapOne Φ) - pairS (Pi.single 0 m) (lapOne Φ) Φ
      = pairG m Φ Φ := by
    refine hK.tsum_eq.symm.trans (tsum_congr fun p => ?_)
    simp only [QM.ManyBody.Torus.lapOne, fbG, Pi.add_apply, Pi.single_eq_same, map_mul, map_neg,
      Complex.conj_ofReal, Complex.ofReal_sub]
    ring
  simp only [divCurrent, rhoBil, update_zero_add, ← hval, pairS]
  ring

/-! ## The product rule for the weighted pairing -/

/-- The algebra of the difference quotient of `⟨Ψ, JΨ⟩`: with `d = h⁻¹(b - a)` and `e = d - a'`,
`h⁻¹(⟨b, Jb⟩ - ⟨a, Ja⟩) - (⟨a', Ja⟩ + ⟨a, Ja'⟩)`
`= ⟨e, Ja⟩ + ⟨e, J(b - a)⟩ + ⟨a', J(b - a)⟩ + ⟨a, Je⟩`. Every pairing has one factor in `H²`. -/
theorem pairG_slope_eq (m : Mom D) {a b a' d e : Wf N D} (ha : MemHsN 2 a) (hb : MemHsN 2 b)
    (ha' : MemL2N a') {h : ℝ} (hh : h ≠ 0) (hd : d = h⁻¹ • (b - a)) (he : e = d - a') :
    h⁻¹ • (pairG m b b - pairG m a a) - (pairG m a' a + pairG m a a')
      = pairG m e a + pairG m e (b - a) + pairG m a' (b - a) + pairG m a e := by
  have hw : ∀ pv : Fin N → Mom D, 0 ≤ 1 + kSqN pv ^ 2 := fun pv => by positivity
  have hba : MemHsN 2 (b - a) := summable_weighted_sub hw hb ha
  have hdm : MemL2N d := hd ▸ hba.memL2N.smul _
  have hem : MemL2N e := he ▸ hdm.sub ha'
  have H1 := (((summable_pairG_left m hb.memL2N hb).hasSum.sub
    (summable_pairG_left m ha.memL2N ha).hasSum).const_smul h⁻¹).sub
    ((summable_pairG_left m ha' ha).hasSum.add (summable_pairG_right m ha ha').hasSum)
  have H2 := (((summable_pairG_left m hem ha).hasSum.add
    (summable_pairG_left m hem hba).hasSum).add (summable_pairG_left m ha' hba).hasSum).add
    (summable_pairG_right m ha hem).hasSum
  refine H1.unique (H2.congr_fun fun p => ?_)
  subst hd he
  simp only [Pi.sub_apply, Pi.smul_apply, Complex.real_smul, map_sub, map_mul,
    Complex.ofReal_inv, map_inv₀, Complex.conj_ofReal]
  have hh' : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
  field_simp
  ring

/-- **Product rule** for `t ↦ ⟨Ψ(t), JΨ(t)⟩` with the unbounded first-order `J`, for
`Ψ ∈ C⁰H²` differentiable in `L²` at `t`. -/
theorem hasDerivWithinAt_pairG (m : Mom D) {Ψ : ℝ → Wf N D} {Ψ' : Wf N D} {S : Set ℝ} {t : ℝ}
    (hΨ : ∀ u ∈ S, MemHsN 2 (Ψ u)) (ht : t ∈ S) (hΨ' : MemL2N Ψ')
    (hc : Tendsto (fun u => normHsSqN 2 (Ψ u - Ψ t)) (𝓝[S] t) (𝓝 0))
    (hd : Tendsto (fun u => normL2SqN ((u - t)⁻¹ • (Ψ u - Ψ t) - Ψ')) (𝓝[S \ {t}] t) (𝓝 0)) :
    HasDerivWithinAt (fun u => pairG m (Ψ u) (Ψ u)) (pairG m Ψ' (Ψ t) + pairG m (Ψ t) Ψ')
      S t := by
  rw [hasDerivWithinAt_iff_tendsto_slope, tendsto_iff_norm_sub_tendsto_zero]
  set C := fbConst m
  set Ne : ℝ → ℝ := fun u => normL2SqN ((u - t)⁻¹ • (Ψ u - Ψ t) - Ψ') with hNe
  set Δ : ℝ → ℝ := fun u => normHsSqN 2 (Ψ u - Ψ t) with hΔ
  have hw : ∀ pv : Fin N → Mom D, 0 ≤ 1 + kSqN pv ^ 2 := fun pv => by positivity
  have hbound : ∀ᶠ u in 𝓝[S \ {t}] t,
      ‖slope (fun u => pairG m (Ψ u) (Ψ u)) t u - (pairG m Ψ' (Ψ t) + pairG m (Ψ t) Ψ')‖
        ≤ √(Ne u) * √(C * normHsSqN 2 (Ψ t)) + √(Ne u) * √(C * Δ u)
          + √(normL2SqN Ψ') * √(C * Δ u) + √(C * normHsSqN 2 (Ψ t)) * √(Ne u) := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hh : u - t ≠ 0 := sub_ne_zero.mpr hu.2
    have hat := hΨ t ht
    have hau := hΨ u hu.1
    have hba : MemHsN 2 (Ψ u - Ψ t) := summable_weighted_sub hw hau hat
    have hdm : MemL2N ((u - t)⁻¹ • (Ψ u - Ψ t)) := hba.memL2N.smul _
    have hem : MemL2N ((u - t)⁻¹ • (Ψ u - Ψ t) - Ψ') := hdm.sub hΨ'
    rw [slope_def_module, pairG_slope_eq m hat hau hΨ' hh rfl rfl]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) ?_)
    · exact norm_pairG_le_left m hem hat
    · exact norm_pairG_le_left m hem hba
    · exact norm_pairG_le_left m hΨ' hba
    · exact norm_pairG_le_right m hat hem
  have hsq : ∀ {f : ℝ → ℝ}, Tendsto f (𝓝[S \ {t}] t) (𝓝 0) →
      Tendsto (fun u => √(f u)) (𝓝[S \ {t}] t) (𝓝 0) := fun hf => by
    have := (Real.continuous_sqrt.tendsto 0).comp hf
    rwa [Real.sqrt_zero] at this
  have hΔ' : Tendsto Δ (𝓝[S \ {t}] t) (𝓝 0) := hc.mono_left (nhdsWithin_mono _ sdiff_subset)
  have h1 := hsq hd
  have h2 : Tendsto (fun u => √(C * Δ u)) (𝓝[S \ {t}] t) (𝓝 0) := by
    refine hsq ?_
    have := hΔ'.const_mul C
    rwa [mul_zero] at this
  have hlim : Tendsto (fun u => √(Ne u) * √(C * normHsSqN 2 (Ψ t)) + √(Ne u) * √(C * Δ u)
      + √(normL2SqN Ψ') * √(C * Δ u) + √(C * normHsSqN 2 (Ψ t)) * √(Ne u))
      (𝓝[S \ {t}] t) (𝓝 0) := by
    simpa using (((h1.mul_const _).add (h1.mul h2)).add (h2.const_mul _)).add (h1.const_mul _)
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hbound hlim

/-! ## The commutator with `H_W`, term by term -/

/-- The summand `g(p⃗) (conj Ψ̂(p⃗) Φ̂(p⃗ + k e₁) - conj Φ̂(p⃗) Ψ̂(p⃗ + k e₁))` of the commutator of
`J` with the operator `Ψ ↦ Φ`. -/
noncomputable def commG (m : Mom D) (Ψ Φ : Wf N D) (p : Fin N → Mom D) : ℂ :=
  (fbG m p : ℂ) * (conj (Ψ p) * Φ (p + Pi.single 0 m) - conj (Φ p) * Ψ (p + Pi.single 0 m))

theorem commG_add (m : Mom D) (Ψ Φ₁ Φ₂ : Wf N D) (p : Fin N → Mom D) :
    commG m Ψ (Φ₁ + Φ₂) p = commG m Ψ Φ₁ p + commG m Ψ Φ₂ p := by
  simp only [commG, Pi.add_apply, map_add]; ring

theorem commG_sum {ι : Type*} (I : Finset ι) (m : Mom D) (Ψ : Wf N D) (Φ : ι → Wf N D)
    (p : Fin N → Mom D) : commG m Ψ (∑ i ∈ I, Φ i) p = ∑ i ∈ I, commG m Ψ (Φ i) p := by
  simp only [commG, Finset.sum_apply, map_sum, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_sub_distrib]

theorem commG_zero (m : Mom D) (Ψ : Wf N D) (p : Fin N → Mom D) : commG m Ψ 0 p = 0 := by
  simp [commG]

theorem fbG_sub (m : Mom D) (p p' : Fin N → Mom D) :
    fbG m p - fbG m p' = -2 * kDot m (p 0 - p' 0) := by
  simp only [fbG, kSq_add]
  rw [← fb_kDot_sub]
  ring

/-- `g² = |k|⁴ + 4 (k·p₁)(k·(p₁ + k))`. -/
theorem fbG_sq (m : Mom D) (p : Fin N → Mom D) :
    fbG m p ^ 2 = kSq m ^ 2 + 4 * (kDot m (p 0) * kDot m (p 0 + m)) := by
  have h := kSq_add_sub (p 0) m
  have h2 := fb_kDot_add_self (p 0) m
  have : fbG m p = -(kDot m (p 0) + kDot m (p 0 + m)) := by unfold fbG; linarith
  rw [this, h2]
  ring

/-- **Kinetic part**: `∑ g (conj Ψ̂ (H₀Ψ)^∘S - conj (H₀Ψ)^ Ψ̂∘S)`
`= -|k|⁴ ∑ Ψ̄ SΨ - 4 ∑ (k·p₁)(k·(p₁+k)) Ψ̄ SΨ`. -/
theorem hasSum_commG_kin (m : Mom D) {Ψ : Wf N D} (hΨ : MemHsN 2 Ψ) :
    HasSum (commG m Ψ (kinAct Ψ))
      (-((kSq m ^ 2 : ℝ) : ℂ) * ∑' p, conj (Ψ p) * Ψ (p + Pi.single 0 m)
        - 4 * ∑' p, ((kDot m (p 0) * kDot m (p 0 + m) : ℝ) : ℂ)
          * (conj (Ψ p) * Ψ (p + Pi.single 0 m))) := by
  have hX := summable_pairS hΨ.memL2N hΨ.memL2N (Pi.single 0 m)
  have hZ := summable_pairS (memL2N_fbM m hΨ) (memL2N_fbJ m hΨ) 0
  have hY : Summable fun p => ((kDot m (p 0) * kDot m (p 0 + m) : ℝ) : ℂ)
      * (conj (Ψ p) * Ψ (p + Pi.single 0 m)) := by
    refine ((hZ.sub (hX.mul_left ((kSq m ^ 2 : ℝ) : ℂ))).mul_left (1 / 4)).congr fun p => ?_
    simp only [fbM, fbJ, add_zero, map_mul, Complex.conj_ofReal]
    have hg := fbG_sq m p
    have hg' : ((fbG m p : ℝ) : ℂ) * (fbG m p : ℂ) = ((kSq m ^ 2 : ℝ) : ℂ)
        + 4 * ((kDot m (p 0) * kDot m (p 0 + m) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← sq, hg]; push_cast; ring
    linear_combination (1 / 4 * (conj (Ψ p) * Ψ (p + Pi.single 0 m))) * hg'
  refine ((hX.hasSum.mul_left _).sub (hY.hasSum.mul_left 4)).congr_fun fun p => ?_
  simp only [commG, kinAct, kSqN_add_single, map_mul, Complex.conj_ofReal]
  have hg := fbG_sq m p
  have hg' : ((fbG m p : ℝ) : ℂ) * (fbG m p : ℂ) = ((kSq m ^ 2 : ℝ) : ℂ)
      + 4 * ((kDot m (p 0) * kDot m (p 0 + m) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← sq, hg]; push_cast; ring
  have hk : ((kSqN p + (kSq (p 0 + m) - kSq (p 0)) : ℝ) : ℂ) - (kSqN p : ℂ)
      = -(fbG m p : ℂ) := by
    simp only [fbG]; push_cast; ring
  linear_combination (-(conj (Ψ p) * Ψ (p + Pi.single 0 m))) * hg'
    + ((fbG m p : ℂ) * (conj (Ψ p) * Ψ (p + Pi.single 0 m))) * hk

omit [NeZero N] in
/-- **Absolute convergence** of `∑_{p⃗,q} |V̂(q)| |Â(p⃗ - L q)| |Ĉ(p⃗)|` for `V̂ ∈ ℓ²`, `Ĉ ∈ ℓ²` and
`∑ ⟨p_j⟩⁴ |Â|² < ∞` (`D ≤ 3`), by the weight trick of `summable_convTriple`. -/
theorem fb_summable_triple (hD : D ≤ 3) {V : Fn D} (hV2 : Summable fun q => ‖V q‖ ^ 2)
    {A C : Wf N D} (j : Fin N) (hw : Summable fun p => (1 + kSq (p j)) ^ 2 * ‖A p‖ ^ 2)
    (hC : MemL2N C) (L : Mom D → (Fin N → Mom D)) (hL : ∀ q, L q j = q) :
    Summable fun x : (Fin N → Mom D) × Mom D => ‖V x.2‖ * ‖A (x.1 - L x.2)‖ * ‖C x.1‖ := by
  have hDr : (D : ℝ) < 2 * 2 := by
    have : (D : ℝ) ≤ 3 := by exact_mod_cast hD
    linarith
  have hsg₁ : Summable fun x : (Fin N → Mom D) × Mom D =>
      (1 + kSq (x.1 j)) ^ 2 * ‖A x.1‖ ^ 2 * ‖V x.2‖ ^ 2 :=
    Summable.mul_of_nonneg (f := fun p => (1 + kSq (p j)) ^ 2 * ‖A p‖ ^ 2)
      (g := fun q => ‖V q‖ ^ 2) hw hV2
      (fun p => mul_nonneg (sq_nonneg _) (sq_nonneg _)) (fun _ => sq_nonneg _)
  have hsg₂ : Summable fun x : (Fin N → Mom D) × Mom D =>
      ‖C x.1‖ ^ 2 * (1 + kSq x.2) ^ (-(2 : ℝ)) :=
    Summable.mul_of_nonneg (f := fun p => ‖C p‖ ^ 2)
      (g := fun q : Mom D => (1 + kSq q) ^ (-(2 : ℝ))) hC
      (summable_bracket_rpow_neg hDr)
      (fun _ => sq_nonneg _) (fun q => Real.rpow_nonneg (bracket_pos q).le _)
  have hG₁ := (shearEquiv L).summable_iff.mpr hsg₁
  have hG₂ := (diagEquiv j).summable_iff.mpr hsg₂
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun x => ?_) (hG₁.add hG₂)
  obtain ⟨p, q⟩ := x
  have hj : (p - L q) j = p j - q := by simp [hL]
  have hω : 0 < (1 + kSq (p j - q)) ^ 2 := by have := bracket_pos (p j - q); positivity
  have hrp : (1 + kSq (p j - q)) ^ (-(2 : ℝ)) = 1 / (1 + kSq (p j - q)) ^ 2 := by
    rw [Real.rpow_neg (bracket_pos _).le, Real.rpow_two, one_div]
  have key := mul_le_weighted hω (mul_nonneg (norm_nonneg (V q))
    (norm_nonneg (A (p - L q)))) (norm_nonneg (C p))
  simp only [Function.comp_apply, shearEquiv_apply, diagEquiv_apply, hj, hrp]
  calc ‖V q‖ * ‖A (p - L q)‖ * ‖C p‖
      ≤ (1 + kSq (p j - q)) ^ 2 * (‖V q‖ * ‖A (p - L q)‖) ^ 2
        + ‖C p‖ ^ 2 / (1 + kSq (p j - q)) ^ 2 := key
    _ = _ := by ring

/-- The summand `-2 (k·(Lq)₁) V̂(q) conj Ψ̂(p⃗) Ψ̂(p⃗ + k e₁ - L q)` of the commutator of `J` with a
multiplication operator. -/
noncomputable def fbMulTerm (m : Mom D) (V : Fn D) (Ψ : Wf N D) (L : Mom D → (Fin N → Mom D))
    (x : (Fin N → Mom D) × Mom D) : ℂ :=
  ((-2 * kDot m (L x.2 0) : ℝ) : ℂ) * (V x.2 * (conj (Ψ x.1) * Ψ (x.1 + Pi.single 0 m - L x.2)))

/-- **The commutator with a multiplication operator**: for `(MΨ)(p⃗) = ∑_q V̂(q) Ψ̂(p⃗ - L q)`
with `V` real in `L²`, `L` odd with `(L q)_j = q`, and `Ψ ∈ H²` (`D ≤ 3`),
`∑ g (conj Ψ̂ (MΨ)^∘S - conj (MΨ)^ Ψ̂∘S)`
`= ∑_{p⃗,q} -2 (k·(Lq)₁) V̂(q) conj Ψ̂(p⃗) Ψ̂(p⃗ + k e₁ - L q)`, an absolutely convergent double
series. -/
theorem hasSum_commG_mul (hD : D ≤ 3) (m : Mom D) {V : Fn D} (hV : ∀ q, V (-q) = conj (V q))
    (hV2 : Summable fun q => ‖V q‖ ^ 2) {Ψ : Wf N D} (hΨ : MemHsN 2 Ψ) (j : Fin N)
    (L : Mom D → (Fin N → Mom D)) (hLneg : ∀ q, L (-q) = -L q) (hL : ∀ q, L q j = q) :
    Summable (fbMulTerm m V Ψ L) ∧
      HasSum (commG m Ψ (fun p => ∑' q, V q * Ψ (p - L q))) (∑' x, fbMulTerm m V Ψ L x) := by
  set s : Fin N → Mom D := Pi.single 0 m with hs
  set GX : (Fin N → Mom D) × Mom D → ℂ := fun x =>
    (fbG m x.1 : ℂ) * (conj (Ψ x.1) * (V x.2 * Ψ (x.1 + s - L x.2))) with hGX
  set GY : (Fin N → Mom D) × Mom D → ℂ := fun x =>
    (fbG m x.1 : ℂ) * (conj (V x.2 * Ψ (x.1 - L x.2)) * Ψ (x.1 + s)) with hGY
  -- absolute convergence of the two double series
  have hCX : MemL2N fun p => fbM m Ψ (p - s) :=
    (Equiv.subRight s).summable_iff (f := fun p => ‖fbM m Ψ p‖ ^ 2) |>.mpr (memL2N_fbM m hΨ)
  have hTX := fb_summable_triple hD hV2 j (hΨ.weight j) hCX L hL
  let e' : ((Fin N → Mom D) × Mom D) ≃ ((Fin N → Mom D) × Mom D) :=
    Equiv.prodCongr (Equiv.subRight s) (Equiv.refl _)
  have hRX : Summable fun x : (Fin N → Mom D) × Mom D =>
      ‖V x.2‖ * ‖Ψ (x.1 + s - L x.2)‖ * ‖fbM m Ψ x.1‖ := by
    refine e'.summable_iff.mp (hTX.congr fun x => ?_)
    simp [e', sub_add_cancel]
  have hSX : Summable GX := by
    refine Summable.of_norm_bounded hRX fun x => le_of_eq ?_
    simp only [hGX, fbM, norm_mul, Complex.norm_conj]
    ring
  have hTY := fb_summable_triple hD hV2 j (hΨ.weight j) (memL2N_fbJ m hΨ) L hL
  have hSY : Summable GY := by
    refine Summable.of_norm_bounded hTY fun x => le_of_eq ?_
    simp only [hGY, fbJ, norm_mul, Complex.norm_conj, hs]
    ring
  have hSY' : Summable (GY ∘ reflEquiv L hLneg) := (reflEquiv L hLneg).summable_iff.mpr hSY
  -- the pointwise identity `GX - GY ∘ refl = F`
  have hF : ∀ x, GX x - (GY ∘ reflEquiv L hLneg) x = fbMulTerm m V Ψ L x := by
    intro x
    obtain ⟨p, q⟩ := x
    have hg := fbG_sub m p (p - L q)
    simp only [Pi.sub_apply, sub_sub_cancel] at hg
    have hg' : (fbG m (p - L q) : ℂ) = (fbG m p : ℂ) - ((-2 * kDot m (L q 0) : ℝ) : ℂ) := by
      rw [← hg]; push_cast; ring
    simp only [hGX, hGY, fbMulTerm, Function.comp_apply, reflEquiv_apply, hLneg, hV, map_mul,
      Complex.conj_conj, sub_neg_eq_add, sub_add_cancel, ← hs]
    rw [show p - L q + s = p + s - L q by abel, hg']
    ring
  have hSF : Summable (fbMulTerm m V Ψ L) := (hSX.sub hSY').congr hF
  refine ⟨hSF, ?_⟩
  have hval : ∑' x, GX x - ∑' x, GY x = ∑' x, fbMulTerm m V Ψ L x := by
    rw [← (reflEquiv L hLneg).tsum_eq GY]
    exact (hSX.tsum_sub hSY').symm.trans (tsum_congr hF)
  rw [← hval, hSX.tsum_prod, hSY.tsum_prod]
  refine (hSX.prod.hasSum.sub hSY.prod.hasSum).congr_fun fun p => ?_
  simp only [commG, hGX, hGY, ← hs]
  rw [tsum_mul_left, tsum_mul_left, Complex.conj_tsum, ← tsum_mul_right, tsum_mul_left,
    ← mul_sub]

/-- **Exchange of particles `2 ↔ k`** in the interaction term, for (anti)symmetric `Ψ`. -/
theorem fb_tsum_swap {fermionic : Bool} {Ψ : Wf N D} (hsym : IsSymm fermionic Ψ) (m : Mom D)
    {k : Fin N} (hk : k ≠ 0) (h1 : (1 : Fin N) ≠ 0) (c : Mom D → ℂ) :
    ∑' x : (Fin N → Mom D) × Mom D, c x.2 * (conj (Ψ x.1)
        * Ψ (x.1 + Pi.single 0 m - (Pi.single 0 x.2 - Pi.single k x.2)))
      = ∑' x : (Fin N → Mom D) × Mom D, c x.2 * (conj (Ψ x.1)
        * Ψ (x.1 + Pi.single 0 m - (Pi.single 0 x.2 - Pi.single 1 x.2))) := by
  set σ : Equiv.Perm (Fin N) := Equiv.swap 1 k with hσ
  set ε : ℂ := if fermionic then ((Equiv.Perm.sign σ : ℤ) : ℂ) else 1 with hεdef
  have hε : conj ε * ε = 1 := by
    rw [hεdef]
    split_ifs
    · rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    · simp
  have hsingle : ∀ (a : Fin N) (y : Mom D),
      (Pi.single a y : Fin N → Mom D) ∘ σ = Pi.single (σ.symm a) y := by
    intro a y
    funext i
    simp only [Function.comp_apply, Pi.single_apply, Equiv.eq_symm_apply]
  have hσ0 : σ.symm 0 = 0 := by
    rw [hσ, Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne (Ne.symm h1) (Ne.symm hk)]
  have hσ1 : σ.symm 1 = k := by rw [hσ, Equiv.symm_swap, Equiv.swap_apply_left]
  let e : ((Fin N → Mom D) × Mom D) ≃ ((Fin N → Mom D) × Mom D) :=
    Equiv.prodCongr (fbPermEquiv σ) (Equiv.refl _)
  rw [← e.tsum_eq]
  refine tsum_congr fun x => ?_
  obtain ⟨p, q⟩ := x
  have harg : (p ∘ σ) + Pi.single 0 m - (Pi.single 0 q - Pi.single k q)
      = (p + Pi.single 0 m - (Pi.single 0 q - Pi.single 1 q)) ∘ σ := by
    funext i
    have h0 := congrFun (hsingle 0 m) i
    have h0q := congrFun (hsingle 0 q) i
    have h1q := congrFun (hsingle 1 q) i
    rw [hσ0] at h0 h0q
    rw [hσ1] at h1q
    simp only [Function.comp_apply] at h0 h0q h1q
    simp only [Pi.add_apply, Pi.sub_apply, Function.comp_apply, h0, h0q, h1q]
  simp only [e, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply, fbPermEquiv, Equiv.coe_fn_mk]
  rw [harg, hsym σ, hsym σ, map_mul]
  linear_combination (c q * (conj (Ψ p) * Ψ (p + Pi.single 0 m - (Pi.single 0 q
    - Pi.single 1 q)))) * hε

/-! ## Collecting the terms -/

theorem fbMulTerm_eq_zero {m : Mom D} {V : Fn D} {Ψ : Wf N D} {L : Mom D → (Fin N → Mom D)}
    (hL : ∀ q, L q 0 = 0) (x : (Fin N → Mom D) × Mom D) :
    fbMulTerm m V Ψ L x = 0 := by
  simp [fbMulTerm, hL, kDot]

/-- **The interaction term**, reduced to the pair `(1, 2)` (needs `N ≥ 2`). -/
theorem fb_Vee_eq {Ψ : Wf N D} (m : Mom D) (Vee : Fn D) (h01 : (1 : Fin N) ≠ 0)
    (hS : Summable (fbMulTerm m Vee Ψ (fun q => Pi.single 0 q - Pi.single 1 q))) :
    (N : ℂ) * ((N : ℂ) - 1) * ∑' x, fbMulTerm m Vee Ψ (fun q => Pi.single 0 q - Pi.single 1 q) x
      = -2 * (N : ℂ) * ((N : ℂ) - 1) * ∑' pv, ∑' q, Vee q * (kDot m q : ℂ)
        * (conj (Ψ pv) * Ψ (Function.update (Function.update pv 0 (pv 0 + m - q)) 1
          (pv 1 + q))) := by
  rw [hS.tsum_prod]
  have hpt : ∀ (p : Fin N → Mom D) (q : Mom D),
      fbMulTerm m Vee Ψ (fun q => Pi.single 0 q - Pi.single 1 q) (p, q)
        = -2 * (Vee q * (kDot m q : ℂ) * (conj (Ψ p)
          * Ψ (Function.update (Function.update p 0 (p 0 + m - q)) 1 (p 1 + q)))) := by
    intro p q
    have harg : Function.update (Function.update p 0 (p 0 + m - q)) 1 (p 1 + q)
        = p + Pi.single 0 m - (Pi.single 0 q - Pi.single 1 q) := by
      funext i
      by_cases hi1 : i = 1
      · subst hi1
        simp [Pi.single_eq_of_ne h01]
      · by_cases hi0 : i = 0
        · subst hi0
          simp [Function.update_of_ne (Ne.symm h01), Pi.single_eq_of_ne (Ne.symm h01)]
        · simp [Function.update_of_ne hi1, Function.update_of_ne hi0, Pi.single_eq_of_ne hi1,
            Pi.single_eq_of_ne hi0]
    simp only [fbMulTerm, Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm h01),
      sub_zero, harg]
    push_cast
    ring
  simp only [hpt, tsum_mul_left]
  ring

end ForceBalance

end QM.ManyBody.Torus
