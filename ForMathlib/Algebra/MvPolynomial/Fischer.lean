/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import ForMathlib.Algebra.MvPolynomial.Harmonic
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Fischer decomposition of homogeneous polynomials in three variables

For every `n : ℕ`, the space `P_{n+2}` of complex homogeneous polynomials of degree `n + 2` in
three variables decomposes as the direct sum
`P_{n+2} = H_{n+2} ⊕ r² P_n`,
where `H_{n+2}` is the space of harmonic homogeneous polynomials of degree `n + 2` and
`r² = X₀² + X₁² + X₂²` (`MvPolynomial.rSq (Fin 3) ℂ`).

The proof uses the Fischer (Bombieri) Hermitian form `⟨p, q⟩_F = ∑_α α! conj(p_α) q_α`, for which
multiplication by `X_i` is the adjoint of `∂_i`, hence multiplication by `r²` is the adjoint of the
Laplacian `Δ`. Disjointness is immediate (`⟨r² p, r² p⟩_F = ⟨p, Δ(r² p)⟩_F = 0`), and the full
decomposition follows from rank–nullity of `Δ : P_{n+2} → P_n` together with injectivity of
multiplication by `r²`.

## Main definitions

* `MvPolynomial.rSq`: the sum of squares `∑ i, X i ^ 2`.

## Main results

* `MvPolynomial.fischer_disjoint`: `H_{n+2}` and `r² P_n` are disjoint submodules of `ℂ[x, y, z]`.
* `MvPolynomial.fischer_sup`: `H_{n+2} ⊔ r² P_n = P_{n+2}` (Axler–Bourdon–Ramey, Prop. 5.5).
-/

namespace MvPolynomial

open Module Finsupp
open scoped Nat

/-- The squared radius polynomial `r² = ∑ i, X i ^ 2`. -/
noncomputable def rSq (σ R : Type*) [CommSemiring R] [Fintype σ] : MvPolynomial σ R :=
  ∑ i : σ, MvPolynomial.X i ^ 2

lemma rSq_isHomogeneous (σ R : Type*) [CommSemiring R] [Fintype σ] :
    (rSq σ R).IsHomogeneous 2 := by
  unfold rSq
  refine IsHomogeneous.sum _ _ _ fun i _ => ?_
  simpa using (isHomogeneous_X R i).pow 2

lemma rSq_ne_zero : (rSq (Fin 3) ℂ) ≠ 0 := by
  intro h
  have h1 := congrArg (MvPolynomial.eval ![1, 0, 0]) h
  simp [rSq, Fin.sum_univ_three] at h1

/-! ### The Fischer (Bombieri) Hermitian form on `ℂ[x, y, z]` -/

/-- The multi-index factorial `α! = α₀! α₁! α₂!`. -/
private def multiFact (m : Fin 3 →₀ ℕ) : ℕ :=
  (m 0)! * (m 1)! * (m 2)!

private lemma multiFact_pos (m : Fin 3 →₀ ℕ) : 0 < multiFact m := by
  unfold multiFact
  positivity

private lemma multiFact_add_single (m : Fin 3 →₀ ℕ) (i : Fin 3) :
    multiFact (m + single i 1) = (m i + 1) * multiFact m := by
  unfold multiFact
  fin_cases i <;>
    simp [Finsupp.add_apply, single_eq_same, Nat.factorial_succ] <;> ring

/-- The Fischer (Bombieri) Hermitian form `⟨p, q⟩_F = ∑_m m! conj(p_m) q_m`. -/
private noncomputable def fischerForm (p q : MvPolynomial (Fin 3) ℂ) : ℂ :=
  ∑ m ∈ p.support, (multiFact m : ℂ) * starRingEnd ℂ (p.coeff m) * q.coeff m

private lemma fischerForm_eq_sum_of_subset {p q : MvPolynomial (Fin 3) ℂ}
    {s : Finset (Fin 3 →₀ ℕ)} (hs : p.support ⊆ s) :
    fischerForm p q = ∑ m ∈ s, (multiFact m : ℂ) * starRingEnd ℂ (p.coeff m) * q.coeff m := by
  unfold fischerForm
  refine Finset.sum_subset hs fun m _ hm => ?_
  rw [mem_support_iff, not_not] at hm
  simp [hm]

private lemma fischerForm_add_left (p₁ p₂ q : MvPolynomial (Fin 3) ℂ) :
    fischerForm (p₁ + p₂) q = fischerForm p₁ q + fischerForm p₂ q := by
  set s := p₁.support ∪ p₂.support
  have hs : (p₁ + p₂).support ⊆ s := support_add
  rw [fischerForm_eq_sum_of_subset hs,
      fischerForm_eq_sum_of_subset Finset.subset_union_left,
      fischerForm_eq_sum_of_subset Finset.subset_union_right,
      ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add]
  ring

private lemma fischerForm_add_right (p q₁ q₂ : MvPolynomial (Fin 3) ℂ) :
    fischerForm p (q₁ + q₂) = fischerForm p q₁ + fischerForm p q₂ := by
  unfold fischerForm
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  ring

private lemma fischerForm_monomial_left (m : Fin 3 →₀ ℕ) (c : ℂ) (q : MvPolynomial (Fin 3) ℂ) :
    fischerForm (monomial m c) q = (multiFact m : ℂ) * starRingEnd ℂ c * q.coeff m := by
  rw [fischerForm_eq_sum_of_subset (s := {m}) support_monomial_subset]
  simp

private lemma fischerForm_zero_right (p : MvPolynomial (Fin 3) ℂ) :
    fischerForm p 0 = 0 := by
  simp [fischerForm]

/-- Positive-definiteness of the Fischer form. -/
private lemma eq_zero_of_fischerForm_self_eq_zero {p : MvPolynomial (Fin 3) ℂ}
    (h : fischerForm p p = 0) : p = 0 := by
  have hre : (fischerForm p p).re = 0 := by rw [h]; simp
  unfold fischerForm at hre
  rw [Complex.re_sum] at hre
  have hterm : ∀ m ∈ p.support,
      ((multiFact m : ℂ) * starRingEnd ℂ (p.coeff m) * p.coeff m).re =
        (multiFact m : ℝ) * Complex.normSq (p.coeff m) := fun m _ => by
    rw [mul_assoc, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_natCast,
      ← Complex.ofReal_mul, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [Finset.sum_congr rfl hterm] at hre
  have hnonneg : ∀ m ∈ p.support, 0 ≤ (multiFact m : ℝ) * Complex.normSq (p.coeff m) :=
    fun m _ => mul_nonneg (Nat.cast_nonneg _) (Complex.normSq_nonneg _)
  have hall := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hre
  ext m
  by_cases hm : m ∈ p.support
  · have hm0 := hall m hm
    have hpos : (multiFact m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (multiFact_pos m).ne'
    have hnsq : Complex.normSq (p.coeff m) = 0 := (mul_eq_zero.mp hm0).resolve_left hpos
    simpa using Complex.normSq_eq_zero.mp hnsq
  · rw [mem_support_iff, not_not] at hm
    simpa using hm

/-- Multiplication by `X i` is the Fischer adjoint of `pderiv i`. -/
private lemma fischerForm_X_mul (i : Fin 3) (p q : MvPolynomial (Fin 3) ℂ) :
    fischerForm (X i * p) q = fischerForm p (pderiv i q) := by
  induction p using MvPolynomial.induction_on' with
  | monomial m c =>
    rw [X, monomial_mul_monomial, one_mul, add_comm, fischerForm_monomial_left,
      fischerForm_monomial_left, coeff_pderiv, multiFact_add_single]
    push_cast
    ring
  | add p₁ p₂ hp₁ hp₂ =>
    rw [mul_add, fischerForm_add_left, fischerForm_add_left, hp₁, hp₂]

/-- Multiplication by `r²` is the Fischer adjoint of the Laplacian `Δ`. -/
private lemma fischerForm_rSq_mul (p q : MvPolynomial (Fin 3) ℂ) :
    fischerForm (rSq (Fin 3) ℂ * p) q = fischerForm p (laplacian (Fin 3) ℂ q) := by
  rw [rSq, laplacian_apply, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [add_mul, fischerForm_add_left, fischerForm_add_right, sq, mul_assoc,
    fischerForm_X_mul]

/-! ### Finite dimensionality of `homogeneousSubmodule (Fin 3) ℂ d` -/

private lemma finiteDimensional_homogeneousSubmodule (d : ℕ) :
    FiniteDimensional ℂ (homogeneousSubmodule (Fin 3) ℂ d) := by
  let S : Finset (Fin 3 →₀ ℕ) :=
    (Finset.univ : Finset (Fin (d + 1) × Fin (d + 1) × Fin (d + 1))).image
      fun t => mon3 t.1.1 t.2.1.1 t.2.2.1
  have hle : homogeneousSubmodule (Fin 3) ℂ d ≤
      Submodule.span ℂ ((S : Set (Fin 3 →₀ ℕ)).image fun m => monomial m (1 : ℂ)) := by
    intro p hp
    rw [mem_homogeneousSubmodule] at hp
    rw [p.as_sum]
    refine Submodule.sum_mem _ fun m hm => ?_
    have hdeg : m.degree = d := by
      by_contra hne
      exact (mem_support_iff.mp hm) (hp.coeff_eq_zero hne)
    have hsum : m 0 + m 1 + m 2 = d := by
      have := degree_mon3 (m 0) (m 1) (m 2)
      rw [← eq_mon3 m, hdeg] at this
      omega
    have hmS : m ∈ S := by
      rw [Finset.mem_image]
      refine ⟨(⟨m 0, by omega⟩, ⟨m 1, by omega⟩, ⟨m 2, by omega⟩), Finset.mem_univ _, ?_⟩
      exact (eq_mon3 m).symm
    rw [show monomial m (p.coeff m) = p.coeff m • monomial m (1 : ℂ) by
      rw [smul_monomial, smul_eq_mul, mul_one]]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, hmS, rfl⟩)
  have hfin : FiniteDimensional ℂ
      (Submodule.span ℂ ((S : Set (Fin 3 →₀ ℕ)).image fun m => monomial m (1 : ℂ))) :=
    FiniteDimensional.span_of_finite ℂ (S.finite_toSet.image _)
  exact FiniteDimensional.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

/-! ### Helper: `Δ` maps `P_{n+2}` into `P_n` and `r²` maps `P_n` into `P_{n+2}` -/

private lemma laplacian_mem_homogeneous {n : ℕ} {p : MvPolynomial (Fin 3) ℂ}
    (hp : p ∈ homogeneousSubmodule (Fin 3) ℂ (n + 2)) :
    laplacian (Fin 3) ℂ p ∈ homogeneousSubmodule (Fin 3) ℂ n := by
  rw [mem_homogeneousSubmodule] at hp ⊢
  rw [laplacian_apply]
  refine IsHomogeneous.sum _ _ _ fun i _ => ?_
  have h1 : (pderiv i p).IsHomogeneous (n + 1) := hp.pderiv (i := i)
  exact h1.pderiv (i := i)

private lemma rSq_mul_mem_homogeneous {n : ℕ} {p : MvPolynomial (Fin 3) ℂ}
    (hp : p ∈ homogeneousSubmodule (Fin 3) ℂ n) :
    rSq (Fin 3) ℂ * p ∈ homogeneousSubmodule (Fin 3) ℂ (n + 2) := by
  rw [mem_homogeneousSubmodule] at hp ⊢
  simpa [add_comm] using (rSq_isHomogeneous (Fin 3) ℂ).mul hp

/-! ### The Fischer decomposition -/

/-- **`H_{n+2}` and `r² P_n` are disjoint** in `ℂ[x, y, z]`. -/
theorem fischer_disjoint (n : ℕ) :
    Disjoint (harmonicSubmodule (Fin 3) ℂ (n + 2))
      ((homogeneousSubmodule (Fin 3) ℂ n).map (LinearMap.mulLeft ℂ (rSq (Fin 3) ℂ))) := by
  rw [Submodule.disjoint_def]
  intro q hqH hqR
  obtain ⟨p, _, rfl⟩ := Submodule.mem_map.mp hqR
  simp only [LinearMap.mulLeft_apply] at hqH ⊢
  have hΔ : laplacian (Fin 3) ℂ (rSq (Fin 3) ℂ * p) = 0 := (mem_harmonicSubmodule.mp hqH).2
  apply eq_zero_of_fischerForm_self_eq_zero
  rw [fischerForm_rSq_mul, hΔ, fischerForm_zero_right]

/-- **Fischer decomposition** (Axler–Bourdon–Ramey, Prop. 5.5):
`P_{n+2} = H_{n+2} ⊕ r² P_n` in `ℂ[x, y, z]`. -/
theorem fischer_sup (n : ℕ) :
    harmonicSubmodule (Fin 3) ℂ (n + 2) ⊔
      (homogeneousSubmodule (Fin 3) ℂ n).map (LinearMap.mulLeft ℂ (rSq (Fin 3) ℂ)) =
      homogeneousSubmodule (Fin 3) ℂ (n + 2) := by
  have : FiniteDimensional ℂ (homogeneousSubmodule (Fin 3) ℂ n) :=
    finiteDimensional_homogeneousSubmodule n
  have : FiniteDimensional ℂ (homogeneousSubmodule (Fin 3) ℂ (n + 2)) :=
    finiteDimensional_homogeneousSubmodule (n + 2)
  set P2 := homogeneousSubmodule (Fin 3) ℂ (n + 2)
  set Pn := homogeneousSubmodule (Fin 3) ℂ n
  set H := harmonicSubmodule (Fin 3) ℂ (n + 2)
  set R := Pn.map (LinearMap.mulLeft ℂ (rSq (Fin 3) ℂ))
  have hHle : H ≤ P2 := inf_le_left
  have hRle : R ≤ P2 := by
    rintro _ ⟨p, hp, rfl⟩
    exact rSq_mul_mem_homogeneous hp
  have hsup_le : H ⊔ R ≤ P2 := sup_le hHle hRle
  -- `dim R = dim Pn` because multiplication by `r² ≠ 0` is injective.
  have hmul_inj : Function.Injective (LinearMap.mulLeft ℂ (rSq (Fin 3) ℂ)) :=
    fun _ _ h => mul_left_cancel₀ rSq_ne_zero h
  have hdimR : finrank ℂ R = finrank ℂ Pn :=
    (Submodule.equivMapOfInjective _ hmul_inj Pn).symm.finrank_eq
  -- Restrict `Δ` to a linear map `Δ_r : P2 → Pn`; its kernel is isomorphic to `H`.
  let Δr : P2 →ₗ[ℂ] Pn :=
    (laplacian (Fin 3) ℂ).restrict (fun _ hp => laplacian_mem_homogeneous hp)
  have hker_eq : finrank ℂ (LinearMap.ker Δr) = finrank ℂ H := by
    let e : LinearMap.ker Δr ≃ₗ[ℂ] H :=
      { toFun := fun x => ⟨x.1.1, mem_harmonicSubmodule.mpr ⟨x.1.2, by
          have hx : Δr x.1 = 0 := x.2
          exact congrArg Subtype.val hx⟩⟩
        invFun := fun y => ⟨⟨y.1, hHle y.2⟩, by
          rw [LinearMap.mem_ker]
          exact Subtype.ext (mem_harmonicSubmodule.mp y.2).2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact e.finrank_eq
  have hrn : finrank ℂ (LinearMap.range Δr) + finrank ℂ (LinearMap.ker Δr) = finrank ℂ P2 :=
    LinearMap.finrank_range_add_finrank_ker Δr
  have hrange_le : finrank ℂ (LinearMap.range Δr) ≤ finrank ℂ Pn :=
    Submodule.finrank_le _
  -- Disjointness gives `dim (H ⊔ R) = dim H + dim R ≥ dim P2`.
  have : FiniteDimensional ℂ H := FiniteDimensional.of_injective (Submodule.inclusion hHle)
    (Submodule.inclusion_injective hHle)
  have : FiniteDimensional ℂ R := FiniteDimensional.of_injective (Submodule.inclusion hRle)
    (Submodule.inclusion_injective hRle)
  have hsup_dim := Submodule.finrank_sup_add_finrank_inf_eq H R
  have hinf_bot : H ⊓ R = ⊥ := disjoint_iff.mp (fischer_disjoint n)
  rw [hinf_bot, finrank_bot, add_zero] at hsup_dim
  have hdim_ge : finrank ℂ P2 ≤ finrank ℂ ↥(H ⊔ R) := by omega
  exact Submodule.eq_of_le_of_finrank_le hsup_le hdim_ge

end MvPolynomial
