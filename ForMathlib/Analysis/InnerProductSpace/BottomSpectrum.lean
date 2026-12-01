/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import Physlib.QuantumMechanics.Operators.SpectralTheory.SelfAdjoint
import ForMathlib.Analysis.InnerProductSpace.WeakHilbertLimit
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# The bottom of the form of a self-adjoint operator

Three abstract facts used for the HVZ theorem (`docs/proposals/hvz-ground-state-2026-12.md`).

Let `A` be self-adjoint on a complex Hilbert space with `E ‖x‖² ≤ Re⟪x, A x⟫` on its domain.

* Below the form bound `A - c` is onto (`exists_sub_smul_eq`).
* If `E` is the infimum of the form on unit vectors, there are approximate eigenvectors at `E`
  (`exists_approx_eigen_bottom`). For `‖x‖ = 1` with `Re⟪x, (A - E) x⟫ = δ`, solve
  `(A - E + 1) y = x`. Then `w = (A - E) y = x - y` satisfies `2 ‖w‖² ≤ δ`, so `y / ‖y‖` is an
  approximate eigenvector. No spectral theorem is needed.
* A weak limit of approximate eigenvectors is an eigenvector (`mem_domain_of_weak_approx_eigen`),
  because `D(A†) = D(A)`.

Weak convergence is written as `⟪g, ψ n⟫ → ⟪g, ψ⟫` for every `g`, as in PhyslibAlpha's
`essSpectrum`. `exists_subseq_weak_tendsto` restates `exists_subseq_inner_tendsto_of_norm_le` in
that form. `separableSpace_Lp_two` makes it apply to `L²` of a countably generated s-finite measure,
for instance `SpaceDHilbertSpace d`.

## Main results

* `ForMathlib.exists_sub_smul_eq`.
* `ForMathlib.exists_approx_eigen_bottom`.
* `ForMathlib.exists_subseq_weak_tendsto`, `ForMathlib.separableSpace_Lp_two`.
* `ForMathlib.mem_domain_of_weak_approx_eigen`.
-/

namespace ForMathlib

open Filter Topology Complex
open scoped LinearPMap
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : H →ₗ.[ℂ] H}

omit [CompleteSpace H] in
lemma re_inner_self (v : H) : (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := by
  simpa using inner_self_eq_norm_sq (𝕜 := ℂ) v

/-- **Below the form bound, `A - c` is onto.** -/
theorem exists_sub_smul_eq (hA : IsSelfAdjoint A) {E : ℝ}
    (hE : ∀ x : A.domain, E * ‖(x : H)‖ ^ 2 ≤ (⟪(x : H), A x⟫_ℂ).re) {c : ℝ} (hc : c < E)
    (φ : H) : ∃ x : A.domain, A x - (c : ℂ) • (x : H) = φ := by
  have hsym := LinearPMap.IsSelfAdjoint.isSymmetric hA
  have hlow : E ∈ lowerBounds (LinearPMap.IsSymmetric.realNumericalRange A) := by
    rintro r ⟨z, ⟨x, hx, rfl⟩, rfl⟩
    have := hE x
    simp only [Set.mem_ofPred_eq] at hx
    rw [show ‖(x : H)‖ = 1 from hx] at this
    simpa using this
  have hreg : (c : ℂ) ∈ A.regularityDomain :=
    hsym.Iio_subset_regularityDomain hlow ⟨c, hc, rfl⟩
  rw [← LinearPMap.IsSelfAdjoint.resolventSet_eq_regularityDomain hA] at hreg
  obtain ⟨y, hy⟩ := LinearMap.range_eq_top.mp (LinearPMap.mem_resolventSet_iff.mp hreg).2.1 φ
  refine ⟨⟨y, (Submodule.mem_inf.mp y.2).1⟩, ?_⟩
  rw [← hy]
  simp [LinearPMap.sub_apply, LinearPMap.smul_apply]

/-- A self-adjoint operator is symmetric on its domain: `⟪A x, y⟫ = ⟪x, A y⟫`. -/
lemma inner_apply_symm (hA : IsSelfAdjoint A) (x y : A.domain) :
    ⟪A x, (y : H)⟫_ℂ = ⟪(x : H), A y⟫_ℂ :=
  (LinearPMap.IsSelfAdjoint.isSymmetric hA) x y

/-- **The key estimate.** If `(A - E + 1) y = x` with `x, y` in the domain and the form of
`A - E` nonnegative, then `2 ‖x - y‖² ≤ Re⟪x, (A - E) x⟫`. -/
lemma two_mul_norm_sq_le (hA : IsSelfAdjoint A) {E : ℝ}
    (hE : ∀ x : A.domain, E * ‖(x : H)‖ ^ 2 ≤ (⟪(x : H), A x⟫_ℂ).re) (x y : A.domain)
    (hxy : A y - ((E - 1 : ℝ) : ℂ) • (y : H) = x) :
    2 * ‖(x : H) - y‖ ^ 2 ≤ (⟪(x : H), A x⟫_ℂ).re - E * ‖(x : H)‖ ^ 2 := by
  set w : A.domain := x - y
  -- `B z = A z - E z`, the nonnegative operator.
  set B : A.domain → H := fun z => A z - (E : ℂ) • (z : H)
  have hBlin : ∀ z z' : A.domain, B (z + z') = B z + B z' := fun z z' => by
    simp only [B, LinearPMap.map_add, Submodule.coe_add, smul_add]; abel
  have hBpos : ∀ z : A.domain, 0 ≤ (⟪(z : H), B z⟫_ℂ).re := fun z => by
    have := hE z
    simp only [B, inner_sub_right, inner_smul_right, sub_re, mul_re, ofReal_re, ofReal_im,
      zero_mul, sub_zero, re_inner_self]
    nlinarith
  have hBsym : ∀ z z' : A.domain, ⟪B z, (z' : H)⟫_ℂ = ⟪(z : H), B z'⟫_ℂ := fun z z' => by
    simp only [B, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      inner_apply_symm hA, conj_ofReal]
  -- `B y = w`
  have hBy : B y = (w : H) := by
    simp only [B, w, Submodule.coe_sub, ← hxy]
    push_cast
    rw [sub_smul, one_smul]
    abel
  -- `x = w + y`
  have hx : x = w + y := by simp [w]
  -- `B x = B w + w`
  have hBx : B x = B w + (w : H) := by rw [hx, hBlin, hBy]
  -- expand `⟪x, B x⟫`
  have hexp : ⟪(x : H), B x⟫_ℂ =
      ⟪(w : H), B w⟫_ℂ + ⟪(w : H), (w : H)⟫_ℂ + ⟪(w : H), (w : H)⟫_ℂ + ⟪(y : H), B y⟫_ℂ := by
    have h1 : ⟪(y : H), B w⟫_ℂ = ⟪(w : H), (w : H)⟫_ℂ := by
      rw [← hBsym, hBy]
    rw [hBx, hx, Submodule.coe_add]
    simp only [inner_add_left, inner_add_right]
    rw [h1, hBy]
    ring
  have hre : (⟪(x : H), B x⟫_ℂ).re = (⟪(x : H), A x⟫_ℂ).re - E * ‖(x : H)‖ ^ 2 := by
    simp only [B, inner_sub_right, inner_smul_right, sub_re, mul_re, ofReal_re, ofReal_im,
      zero_mul, sub_zero, re_inner_self]
  have hw2 : (⟪(w : H), (w : H)⟫_ℂ).re = ‖(w : H)‖ ^ 2 := by
    exact re_inner_self _
  have := congrArg re hexp
  simp only [add_re] at this
  rw [← hre, this, hw2]
  have h1 := hBpos w
  have h2 := hBpos y
  have : ((x : H) - y) = (w : H) := by simp [w]
  rw [this]
  linarith

/-- **Approximate eigenvectors at the bottom of the form.** If `E ‖x‖² ≤ Re⟪x, A x⟫` on the domain
of a self-adjoint `A`, and unit vectors bring the form arbitrarily close to `E`, there are unit
vectors `ψ n` in the domain with `‖A ψ n - E ψ n‖ → 0`. -/
theorem exists_approx_eigen_bottom (hA : IsSelfAdjoint A) {E : ℝ}
    (hE : ∀ x : A.domain, E * ‖(x : H)‖ ^ 2 ≤ (⟪(x : H), A x⟫_ℂ).re)
    (hinf : ∀ ε > 0, ∃ x : A.domain, ‖(x : H)‖ = 1 ∧ (⟪(x : H), A x⟫_ℂ).re < E + ε) :
    ∃ ψ : ℕ → A.domain, (∀ n, ‖(ψ n : H)‖ = 1) ∧
      Tendsto (fun n => ‖A (ψ n) - (E : ℂ) • (ψ n : H)‖) atTop (𝓝 0) := by
  -- for each `n`, a unit `x` with defect `< 1/(n+1)` and its resolvent image `y`
  have key : ∀ n : ℕ, ∃ ψ : A.domain, ‖(ψ : H)‖ = 1 ∧
      ‖A ψ - (E : ℂ) • (ψ : H)‖ ≤ 2 * (1 / ((n : ℝ) + 1)) := by
    intro n
    set δ : ℝ := 1 / (8 * ((n : ℝ) + 1) ^ 2)
    have hδ : 0 < δ := by positivity
    obtain ⟨x, hx1, hxE⟩ := hinf δ hδ
    obtain ⟨y, hy⟩ := exists_sub_smul_eq hA hE (c := E - 1) (by linarith) (x : H)
    have hy' : A y - ((E - 1 : ℝ) : ℂ) • (y : H) = x := hy
    have h := two_mul_norm_sq_le hA hE x y hy'
    rw [hx1] at h
    have hw : ‖(x : H) - y‖ ≤ 1 / (2 * ((n : ℝ) + 1)) := by
      have hsq : ‖(x : H) - y‖ ^ 2 ≤ (1 / (2 * ((n : ℝ) + 1))) ^ 2 := by
        have : (1 / (2 * ((n : ℝ) + 1))) ^ 2 = 2 * δ := by
          simp only [δ]; field_simp; ring
        rw [this]; nlinarith
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq
    have hn1 : 1 / (2 * ((n : ℝ) + 1)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : (0 : ℝ) ≤ n := n.cast_nonneg
      linarith
    -- `‖y‖ ≥ 1/2`
    have hyn : 1 / 2 ≤ ‖(y : H)‖ := by
      have := norm_sub_norm_le (x : H) (y : H)
      rw [hx1] at this
      linarith
    have hyp : 0 < ‖(y : H)‖ := by linarith
    -- `A y - E y = x - y`
    have hBy : A y - (E : ℂ) • (y : H) = (x : H) - y := by
      rw [← hy']
      push_cast
      rw [sub_smul, one_smul]
      abel
    refine ⟨(‖(y : H)‖⁻¹ : ℂ) • y, ?_, ?_⟩
    · rw [Submodule.coe_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hyp, inv_mul_cancel₀ hyp.ne']
    · rw [LinearPMap.map_smul, Submodule.coe_smul, smul_comm, ← smul_sub, hBy, norm_smul,
        norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hyp]
      calc ‖(y : H)‖⁻¹ * ‖(x : H) - y‖ ≤ 2 * (1 / (2 * ((n : ℝ) + 1))) := by
            refine mul_le_mul ?_ hw (norm_nonneg _) zero_le_two
            rw [inv_le_comm₀ hyp two_pos]; linarith
        _ = 1 / ((n : ℝ) + 1) := by field_simp
        _ ≤ 2 * (1 / ((n : ℝ) + 1)) := by
            have : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
            linarith
  choose ψ hψ1 hψ2 using key
  refine ⟨ψ, hψ1, ?_⟩
  refine squeeze_zero (fun n => norm_nonneg _) hψ2 ?_
  have h := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 : ℝ)
  rwa [mul_zero] at h

/-- **Weak sequential compactness**, in the form `⟪g, ψ n⟫ → ⟪g, ψ⟫` used by PhyslibAlpha's
`essSpectrum`. -/
theorem exists_subseq_weak_tendsto [TopologicalSpace.SeparableSpace H] (u : ℕ → H) {R : ℝ}
    (hu : ∀ n, ‖u n‖ ≤ R) :
    ∃ (φ : ℕ → ℕ) (v : H), StrictMono φ ∧
      (∀ g : H, Tendsto (fun n => ⟪g, u (φ n)⟫_ℂ) atTop (𝓝 ⟪g, v⟫_ℂ)) ∧ ‖v‖ ≤ R := by
  obtain ⟨φ, v, hφ, hconv, hv⟩ := InnerProductSpace.exists_subseq_inner_tendsto_of_norm_le u hu
  refine ⟨φ, v, hφ, fun g => ?_, hv⟩
  have := (continuous_conj.tendsto _).comp (hconv g)
  simpa [Function.comp_def, inner_conj_symm] using this

/-- `L²` of a countably generated s-finite measure with separable values is separable. -/
instance separableSpace_Lp_two {X E : Type*} [MeasurableSpace X]
    [MeasurableSpace.CountablyGenerated X] {μ : MeasureTheory.Measure X} [MeasureTheory.SFinite μ]
    [NormedAddCommGroup E] [TopologicalSpace.SeparableSpace E] :
    TopologicalSpace.SeparableSpace (MeasureTheory.Lp E 2 μ) := by
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  infer_instance

/-- **Weak limits of approximate eigenvectors are eigenvectors.** If `ψ n ⇀ ψ` weakly and
`‖A ψ n - E ψ n‖ → 0`, then `ψ` is in the domain of the self-adjoint `A` and `A ψ = E ψ`. -/
theorem mem_domain_of_weak_approx_eigen (hA : IsSelfAdjoint A) {E : ℝ} {ψ : ℕ → A.domain}
    {φ : H} (hweak : ∀ g : H, Tendsto (fun n => ⟪g, (ψ n : H)⟫_ℂ) atTop (𝓝 ⟪g, φ⟫_ℂ))
    (heig : Tendsto (fun n => ‖A (ψ n) - (E : ℂ) • (ψ n : H)‖) atTop (𝓝 0)) :
    ∃ hφ : φ ∈ A.domain, A ⟨φ, hφ⟩ = (E : ℂ) • φ := by
  -- `⟪A x, φ⟫ = ⟪x, E φ⟫` for every `x` in the domain
  have hform : ∀ x : A.domain, ⟪(E : ℂ) • (x : H), φ⟫_ℂ = ⟪A x, φ⟫_ℂ := by
    intro x
    have h1 := hweak (A x)
    have h2 : Tendsto (fun n => ⟪A x, (ψ n : H)⟫_ℂ - ⟪(E : ℂ) • (x : H), (ψ n : H)⟫_ℂ) atTop
        (𝓝 0) := by
      have hb : ∀ n, ‖⟪A x, (ψ n : H)⟫_ℂ - ⟪(E : ℂ) • (x : H), (ψ n : H)⟫_ℂ‖ ≤
          ‖(x : H)‖ * ‖A (ψ n) - (E : ℂ) • (ψ n : H)‖ := fun n => by
        have : ⟪A x, (ψ n : H)⟫_ℂ - ⟪(E : ℂ) • (x : H), (ψ n : H)⟫_ℂ =
            ⟪(x : H), A (ψ n) - (E : ℂ) • (ψ n : H)⟫_ℂ := by
          rw [inner_sub_right, inner_apply_symm hA, inner_smul_left, inner_smul_right,
            conj_ofReal]
        rw [this]
        exact norm_inner_le_norm _ _
      refine squeeze_zero_norm hb ?_
      simpa using heig.const_mul ‖(x : H)‖
    have h3 := hweak ((E : ℂ) • (x : H))
    have := tendsto_nhds_unique (h1.sub h3) h2
    exact (sub_eq_zero.mp this).symm
  have hform' : ∀ x : A.domain, ⟪φ, A x⟫_ℂ = ⟪(E : ℂ) • φ, (x : H)⟫_ℂ := fun x => by
    have := congrArg (starRingEnd ℂ) (hform x)
    rw [inner_conj_symm, inner_conj_symm] at this
    rw [← this, inner_smul_left, inner_smul_right, conj_ofReal]
  have hadj : φ ∈ A†.domain :=
    LinearPMap.mem_adjoint_domain_of_exists φ ⟨(E : ℂ) • φ, fun x => (hform' x).symm⟩
  have hdom : φ ∈ A.domain := by rwa [LinearPMap.isSelfAdjoint_def.mp hA] at hadj
  have happ : A† ⟨φ, hadj⟩ = (E : ℂ) • φ :=
    LinearPMap.adjoint_apply_eq hA.dense_domain ⟨φ, hadj⟩ fun x => (hform' x).symm
  refine ⟨hdom, ?_⟩
  rw [← happ]
  exact (le_of_eq (LinearPMap.isSelfAdjoint_def.mp hA).symm).2 rfl

end ForMathlib
