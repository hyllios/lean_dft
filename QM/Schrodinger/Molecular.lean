/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.Schrodinger.Hydrogen

/-!
# Kato's theorem: atoms and molecules

A *Coulomb-type term* on `Space d` is `c / √(λ ρ(x))` with `ρ(x) = Σ_{k ∈ S} ⟪b k, x - a⟫²` for
an orthonormal basis `b`, a set `S` of at least three of its directions, a centre `a` and a scale
`λ > 0`. Every such term satisfies `‖(term) f‖² ≤ κ ⟨f, T f⟩` (Hardy in the directions `S`), so a
finite sum of them is `T`-bounded with relative bound `½`, and Physlib's Hamiltonian with such a
potential is essentially self-adjoint with domain `H²` and bounded below. The electron–nucleus terms
`1/|x_i - R|` and the electron–electron terms `1/|x_i - x_j|` of a molecule are of this form.

## Main results

* `sum_norm_apply_sq_eq`: `Σ_k ‖L (b k)‖²` does not depend on the orthonormal basis `b`.
* `CoulombTerm.norm_sq_le`: `‖(term) f‖² ≤ κ re ⟨f, T f⟩`.
* `coulombSumHamiltonian_isEssentiallySelfAdjoint`, `coulombSumHamiltonian_closure_domain`,
  `coulombSumHamiltonian_bddBelow`: for any finite sum of Coulomb-type terms.
* `molecularPotential_eq`: the molecular potential is such a sum (the electron–electron terms use an
  orthonormal basis containing `(e_{iα} - e_{jα})/√2`).
* `molecularHamiltonian_isEssentiallySelfAdjoint`, `molecularHamiltonian_closure_domain`,
  `molecularHamiltonian_bddBelow`: **Kato's theorem**.
-/

open QuantumMechanics QuantumMechanics.SpaceDQuantumSystem

namespace QM.Schrodinger

open MeasureTheory SchwartzMap SpaceDHilbertSpace LinearPMap Complex Constants Filter Topology

variable {d : ℕ}

/-! ### The gradient does not depend on the orthonormal basis -/

/-- `Σ_k φ(b k)² = ‖w‖²` for a real functional `φ = ⟪w, ·⟫`. -/
lemma sum_sq_apply_eq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) (φ : V →L[ℝ] ℝ) :
    ∑ k, φ (b k) ^ 2 = ‖(InnerProductSpace.toDual ℝ V).symm φ‖ ^ 2 := by
  set w := (InnerProductSpace.toDual ℝ V).symm φ
  have hφ : ∀ v, φ v = inner ℝ w v := fun v => by
    rw [InnerProductSpace.toDual_symm_apply]
  rw [← real_inner_self_eq_norm_sq, ← b.sum_inner_mul_inner w w]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hφ, sq, real_inner_comm (b k) w]

/-- **The squared gradient does not depend on the orthonormal basis**:
`Σ_k ‖L (b k)‖² = Σ_k ‖L (b' k)‖²` for `L : V →L[ℝ] ℂ`. -/
lemma sum_norm_apply_sq_eq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (b : OrthonormalBasis ι ℝ V) (b' : OrthonormalBasis ι' ℝ V) (L : V →L[ℝ] ℂ) :
    ∑ k, ‖L (b k)‖ ^ 2 = ∑ k, ‖L (b' k)‖ ^ 2 := by
  have h : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hre := sum_sq_apply_eq b (Complex.reCLM.comp L)
  have hre' := sum_sq_apply_eq b' (Complex.reCLM.comp L)
  have him := sum_sq_apply_eq b (Complex.imCLM.comp L)
  have him' := sum_sq_apply_eq b' (Complex.imCLM.comp L)
  simp only [ContinuousLinearMap.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply]
    at hre hre' him him'
  simp_rw [h, Finset.sum_add_distrib, hre, hre', him, him']

/-! ### Coulomb-type terms -/

/-- A Coulomb-type term `c / √(λ Σ_{k ∈ S} ⟪b k, x - a⟫²)` on `Space d`. -/
structure CoulombTerm (d : ℕ) where
  /-- The orthonormal basis. -/
  basis : OrthonormalBasis (Fin d) ℝ (Space d)
  /-- The directions of the singularity (at least three). -/
  dirs : Finset (Fin d)
  three_le : 3 ≤ dirs.card
  /-- The centre. -/
  center : Space d
  /-- The scale `λ`. -/
  scale : ℝ
  scale_pos : 0 < scale
  /-- The coupling constant `c`. -/
  coeff : ℝ

namespace CoulombTerm

variable (t : CoulombTerm d)

/-- `ρ(x) = Σ_{k ∈ S} ⟪b k, x - a⟫²`. -/
noncomputable def weight (x : Space d) : ℝ := SchwartzMap.partialSqOf t.basis t.dirs t.center x

/-- The term `c / √(λ ρ(x))`. -/
noncomputable def toFun (x : Space d) : ℝ := t.coeff / Real.sqrt (t.scale * t.weight x)

/-- The constant `κ = c²/λ · (2/(|S|-2))² · 2m/ℏ²`. -/
noncomputable def kappa (Q : SpaceDQuantumSystem d) : ℝ :=
  t.coeff ^ 2 / t.scale * (2 / ((t.dirs.card : ℝ) - 2)) ^ 2 * (2 * Q.m / (ℏ : ℝ) ^ 2)

lemma kappa_nonneg (Q : SpaceDQuantumSystem d) : 0 ≤ t.kappa Q := by
  have := t.scale_pos; have := Q.m_pos; unfold kappa; positivity

lemma weight_nonneg (x : Space d) : 0 ≤ t.weight x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma continuous_weight : Continuous t.weight := by
  unfold weight SchwartzMap.partialSqOf
  exact continuous_finsetSum _ fun k _ =>
    (continuous_const.inner (continuous_id.sub continuous_const)).pow 2

lemma measurable_toFun : Measurable t.toFun :=
  measurable_const.div (Real.continuous_sqrt.measurable.comp
    (measurable_const.mul t.continuous_weight.measurable))

lemma norm_toFun_smul_sq (x : Space d) (z : ℂ) :
    ‖(t.toFun x : ℂ) * z‖ ^ 2 = t.coeff ^ 2 / t.scale * (‖z‖ ^ 2 / t.weight x) := by
  have hlr : 0 ≤ t.scale * t.weight x := mul_nonneg t.scale_pos.le (t.weight_nonneg x)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, toFun, div_pow,
    Real.sq_sqrt hlr]
  ring

/-- `(term) f ∈ L²` for a Schwartz function `f`. -/
lemma memHS_smul (f : 𝓢(Space d, ℂ)) :
    MemHS ((Complex.ofReal ∘ t.toFun) • ⇑(schwartzIncl volume f)) volume := by
  rw [memHS_iff]
  refine ⟨((Complex.measurable_ofReal.comp t.measurable_toFun).aestronglyMeasurable).smul
    (Lp.aestronglyMeasurable _), ?_⟩
  have hi := (SchwartzMap.integrable_norm_sq_div_partialSqOf t.basis t.dirs t.center t.three_le
    f).const_mul (t.coeff ^ 2 / t.scale)
  refine hi.congr ?_
  filter_upwards [QM.Schrodinger.schwartzIncl_coe_ae f] with x hx
  change _ = ‖(t.toFun x : ℂ) * (schwartzIncl volume f) x‖ ^ 2
  rw [norm_toFun_smul_sq, hx]; rfl

lemma integral_norm_toFun_smul_sq (f : 𝓢(Space d, ℂ)) :
    ‖SpaceDHilbertSpace.mk (t.memHS_smul f)‖ ^ 2 =
      t.coeff ^ 2 / t.scale * ∫ x, ‖f x‖ ^ 2 / t.weight x := by
  rw [norm_mk_sq, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [QM.Schrodinger.schwartzIncl_coe_ae f] with x hx
  change ‖(t.toFun x : ℂ) * (schwartzIncl volume f) x‖ ^ 2 = _
  rw [norm_toFun_smul_sq, hx]

/-- **The bound for one Coulomb-type term**: `‖(term) f‖² ≤ κ re ⟨f, T f⟩`. -/
lemma norm_sq_le (Q : SpaceDQuantumSystem d) (f : 𝓢(Space d, ℂ)) :
    ‖SpaceDHilbertSpace.mk (t.memHS_smul f)‖ ^ 2 ≤ t.kappa Q *
      (inner ℂ (schwartzIncl volume f)
        (kineticOperator (Q := Q) ⟨_, Q.schwartzIncl_mem_kineticOperator_domain f⟩)).re := by
  set H := (2 / ((t.dirs.card : ℝ) - 2)) ^ 2
  set G := ∑ k, ‖schwartzIncl volume (LineDeriv.lineDerivOp (Space.basis (d := d) k) f)‖ ^ 2
  have hfd : ∀ (v x : Space d), fderiv ℝ f x v = LineDeriv.lineDerivOp v f x := fun v x => by
    rw [lineDerivOp_apply, f.differentiableAt.lineDeriv_eq_fderiv]
  have hhardy := SchwartzMap.hardy_inequality_partialSqOf t.basis t.dirs t.center t.three_le f
  have hmono : ∫ x, ∑ k ∈ t.dirs, ‖fderiv ℝ f x (t.basis k)‖ ^ 2 ≤ G := by
    have hG : G = ∫ x, ∑ k, ‖fderiv ℝ f x (Space.basis k)‖ ^ 2 := by
      simp_rw [hfd]
      rw [integral_finsetSum _ fun k _ => SchwartzMap.integrable_norm_sq _]
      simp only [G, norm_schwartzIncl_sq]
    rw [hG]
    refine integral_mono ?_ ?_ fun x => ?_
    · simp_rw [hfd]; exact integrable_finsetSum _ fun k _ => SchwartzMap.integrable_norm_sq _
    · simp_rw [hfd]; exact integrable_finsetSum _ fun k _ => SchwartzMap.integrable_norm_sq _
    · rw [← sum_norm_apply_sq_eq t.basis Space.basis (fderiv ℝ f x)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun _ _ _ => sq_nonneg _
  have hre := Q.re_inner_kineticOperator f
  have hm := Q.m_pos
  have hℏ : 0 < (ℏ : ℝ) := ℏ_pos
  have hGre : G = 2 * Q.m / (ℏ : ℝ) ^ 2 * (inner ℂ (schwartzIncl volume f)
      (kineticOperator (Q := Q) ⟨_, Q.schwartzIncl_mem_kineticOperator_domain f⟩)).re := by
    rw [hre]; field_simp; rfl
  have hc : 0 ≤ t.coeff ^ 2 / t.scale := by have := t.scale_pos; positivity
  have hH : 0 ≤ H := sq_nonneg _
  rw [integral_norm_toFun_smul_sq]
  calc t.coeff ^ 2 / t.scale * ∫ x, ‖f x‖ ^ 2 / t.weight x
      ≤ t.coeff ^ 2 / t.scale * (H * G) :=
        mul_le_mul_of_nonneg_left (hhardy.trans (mul_le_mul_of_nonneg_left hmono hH)) hc
    _ = _ := by rw [hGre, kappa]; ring

end CoulombTerm

/-! ### Finite sums of Coulomb-type terms -/

section Sum

variable {τ : Type*} [Fintype τ] (T : τ → CoulombTerm d)

/-- The potential `V = Σ_t (term t)`. -/
noncomputable def coulombSum (x : Space d) : ℝ := ∑ t, (T t).toFun x

/-- The constant `κ = Σ_t √κ_t`. -/
noncomputable def _root_.QuantumMechanics.SpaceDQuantumSystem.sumKappa (Q : SpaceDQuantumSystem d) : ℝ := ∑ t, Real.sqrt ((T t).kappa Q)

lemma _root_.QuantumMechanics.SpaceDQuantumSystem.sumKappa_nonneg (Q : SpaceDQuantumSystem d) : 0 ≤ sumKappa T Q :=
  Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _

lemma measurable_coulombSum : Measurable (coulombSum T) :=
  Finset.measurable_sum _ fun t _ => (T t).measurable_toFun

lemma coulombSum_smul_eq (ψ : Space d → ℂ) :
    (Complex.ofReal ∘ coulombSum T) • ψ = ∑ t, (Complex.ofReal ∘ (T t).toFun) • ψ := by
  funext x
  simp [coulombSum, Finset.sum_mul, Pi.smul_apply', Finset.sum_apply]

lemma memHS_coulombSum_smul (f : 𝓢(Space d, ℂ)) :
    MemHS ((Complex.ofReal ∘ coulombSum T) • ⇑(schwartzIncl volume f)) volume := by
  rw [coulombSum_smul_eq]
  exact memLp_finsetSum' _ fun t _ => (T t).memHS_smul f

lemma mk_coulombSum_eq (f : 𝓢(Space d, ℂ)) :
    SpaceDHilbertSpace.mk (memHS_coulombSum_smul T f) =
      ∑ t, SpaceDHilbertSpace.mk ((T t).memHS_smul f) := by
  rw [SpaceDHilbertSpace.ext_iff]
  filter_upwards [coeFn_mk (memHS_coulombSum_smul T f),
    Lp.coeFn_fun_finsetSum Finset.univ (fun t => SpaceDHilbertSpace.mk ((T t).memHS_smul f)),
    ae_all_iff.mpr fun t => coeFn_mk ((T t).memHS_smul f)] with x h1 h2 h3
  rw [h1, h2, coulombSum_smul_eq]
  simp only [Finset.sum_apply, h3]

/-- `‖V f‖ ≤ κ √(re ⟨f, T f⟩)`. -/
lemma _root_.QuantumMechanics.SpaceDQuantumSystem.norm_coulombSum_le (Q : SpaceDQuantumSystem d) (f : 𝓢(Space d, ℂ)) :
    ‖SpaceDHilbertSpace.mk (memHS_coulombSum_smul T f)‖ ≤ sumKappa T Q * Real.sqrt
      (inner ℂ (schwartzIncl volume f)
        (kineticOperator (Q := Q) ⟨_, Q.schwartzIncl_mem_kineticOperator_domain f⟩)).re := by
  rw [mk_coulombSum_eq, sumKappa, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ => ?_)
  rw [← Real.sqrt_mul ((T t).kappa_nonneg Q), ← Real.sqrt_sq (norm_nonneg _)]
  exact Real.sqrt_le_sqrt ((T t).norm_sq_le Q f)

/-! ### The Hamiltonian with a sum of Coulomb-type terms -/

variable (Q : SpaceDQuantumSystem d) (hQ : Q.potential = coulombSum T)

include hQ

lemma _root_.QuantumMechanics.SpaceDQuantumSystem.kineticOperator_domain_le_potentialOperator_domain_sum :
    (kineticOperator (Q := Q)).domain ≤ Q.potentialOperator.domain := by
  intro x hx
  rw [kineticOperator_domain] at hx
  obtain ⟨f, rfl⟩ := hx
  rw [potentialOperator_eq, mem_mulOperator_domain_iff, hQ]
  exact memHS_coulombSum_smul T f

lemma _root_.QuantumMechanics.SpaceDQuantumSystem.potentialOperator_schwartz_sum (f : 𝓢(Space d, ℂ)) (h) :
    Q.potentialOperator ⟨schwartzIncl volume f, h⟩ =
      SpaceDHilbertSpace.mk (memHS_coulombSum_smul T f) := by
  rw [SpaceDHilbertSpace.ext_iff]
  filter_upwards [mulOperator_apply_ae (μ := volume) (f := Complex.ofReal ∘ Q.potential)
    ⟨schwartzIncl volume f, h⟩, coeFn_mk (memHS_coulombSum_smul T f)] with x h1 h2
  rw [h2]
  exact h1.trans (by rw [hQ])

omit hQ in
lemma _root_.QuantumMechanics.SpaceDQuantumSystem.re_inner_kineticOperator_nonneg (f : 𝓢(Space d, ℂ)) :
    0 ≤ (inner ℂ (schwartzIncl volume f)
      (kineticOperator (Q := Q) ⟨_, Q.schwartzIncl_mem_kineticOperator_domain f⟩)).re := by
  rw [Q.re_inner_kineticOperator f]
  have := Q.m_pos
  positivity

/-- **The Kato–Rellich bound for a sum of Coulomb-type terms**: relative bound `½`. -/
theorem _root_.QuantumMechanics.SpaceDQuantumSystem.coulombSum_relBound (x : (kineticOperator (Q := Q)).domain) :
    ‖Q.potentialOperator ⟨x, Q.kineticOperator_domain_le_potentialOperator_domain_sum T hQ x.2⟩‖ ≤
      1 / 2 * ‖kineticOperator (Q := Q) x‖ + sumKappa T Q ^ 2 / 2 * ‖(x : Q.HS)‖ := by
  have hx : (x : Q.HS) ∈ SchwartzSubmodule d := by
    rw [← kineticOperator_domain (Q := Q)]; exact x.2
  obtain ⟨f, hf⟩ := hx
  have ex : x = ⟨schwartzIncl volume f, Q.schwartzIncl_mem_kineticOperator_domain f⟩ := by
    ext1; exact hf.symm
  subst ex
  rw [Q.potentialOperator_schwartz_sum T hQ f]
  set κ := sumKappa T Q
  set u := ‖schwartzIncl volume f‖
  set v := ‖kineticOperator (Q := Q) ⟨_, Q.schwartzIncl_mem_kineticOperator_domain f⟩‖
  set r := (inner ℂ (schwartzIncl volume f)
      (kineticOperator (Q := Q) ⟨_, Q.schwartzIncl_mem_kineticOperator_domain f⟩)).re
  have hκ : 0 ≤ κ := sumKappa_nonneg T Q
  have hr : r ≤ u * v := by
    have := re_inner_le_norm (𝕜 := ℂ) (schwartzIncl volume f)
      (kineticOperator (Q := Q) ⟨_, Q.schwartzIncl_mem_kineticOperator_domain f⟩)
    rwa [RCLike.re_to_complex] at this
  have hs : ‖SpaceDHilbertSpace.mk (memHS_coulombSum_smul T f)‖ ≤ κ * Real.sqrt r :=
    norm_coulombSum_le T Q f
  refine hs.trans ?_
  have hr0 : 0 ≤ r := Q.re_inner_kineticOperator_nonneg f
  have e : κ * Real.sqrt r = Real.sqrt (κ ^ 2 * r) := by
    rw [Real.sqrt_mul (sq_nonneg κ), Real.sqrt_sq hκ]
  rw [e, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have h1 : κ ^ 2 * r ≤ κ ^ 2 * (u * v) := mul_le_mul_of_nonneg_left hr (sq_nonneg κ)
  nlinarith [sq_nonneg (v / 2 - κ ^ 2 / 2 * u)]

omit hQ in
lemma _root_.QuantumMechanics.SpaceDQuantumSystem.potentialOperator_isSymmetric_sum (hQ : Q.potential = coulombSum T) :
    Q.potentialOperator.IsSymmetric :=
  LinearPMap.IsSelfAdjoint.isSymmetric (Q.potentialOperator_isSelfAdjoint
    (by rw [hQ]; exact (measurable_coulombSum T).aestronglyMeasurable))

lemma _root_.QuantumMechanics.SpaceDQuantumSystem.coulombSumHamiltonian_kato :
    Q.hamiltonianOperator.IsEssentiallySelfAdjoint ∧
      Q.hamiltonianOperator.closure.domain = (kineticOperator (Q := Q)).closure.domain := by
  rw [hamiltonianOperator_eq]
  exact isEssentiallySelfAdjoint_add_of_relBound
    (Q.kineticOperator_domain_le_potentialOperator_domain_sum T hQ) (Q.coulombSum_relBound T hQ)
    Q.kineticOperator_isEssentiallySelfAdjoint (Q.potentialOperator_isSymmetric_sum T hQ)
    (by norm_num) (by norm_num) (by have := sumKappa_nonneg T Q; positivity)

/-- **A Hamiltonian with a finite sum of Coulomb-type terms is essentially self-adjoint.** -/
theorem _root_.QuantumMechanics.SpaceDQuantumSystem.coulombSumHamiltonian_isEssentiallySelfAdjoint :
    Q.hamiltonianOperator.IsEssentiallySelfAdjoint :=
  (Q.coulombSumHamiltonian_kato T hQ).1

/-- Its closure has domain `H²`. -/
theorem _root_.QuantumMechanics.SpaceDQuantumSystem.coulombSumHamiltonian_closure_domain :
    Q.hamiltonianOperator.closure.domain = SobolevSubmodule d 2 := by
  rw [(Q.coulombSumHamiltonian_kato T hQ).2, kineticOperator_closure_domain]

lemma _root_.QuantumMechanics.SpaceDQuantumSystem.coulombSumHamiltonian_bddBelow_schwartz (x : Q.hamiltonianOperator.domain) :
    -(sumKappa T Q ^ 2 / 4) * ‖(x : Q.HS)‖ ^ 2 ≤
      (inner ℂ (x : Q.HS) (Q.hamiltonianOperator x)).re := by
  have hx : (x : Q.HS) ∈ SchwartzSubmodule d := by
    rw [← kineticOperator_domain (Q := Q)]; exact x.2.1
  obtain ⟨f, hf⟩ := hx
  have hx2 : schwartzIncl volume f ∈ Q.hamiltonianOperator.domain := hf ▸ x.2
  have ex : x = ⟨schwartzIncl volume f, hx2⟩ := by ext1; exact hf.symm
  rw [ex]
  clear ex
  have hH : Q.hamiltonianOperator ⟨_, hx2⟩ =
      kineticOperator (Q := Q) ⟨_, Q.schwartzIncl_mem_kineticOperator_domain f⟩ +
        Q.potentialOperator ⟨_, hx2.2⟩ := rfl
  rw [hH, inner_add_right, Complex.add_re, Q.potentialOperator_schwartz_sum T hQ f]
  set κ := sumKappa T Q
  set u := ‖schwartzIncl volume f‖
  set r := (inner ℂ (schwartzIncl volume f)
      (kineticOperator (Q := Q) ⟨_, Q.schwartzIncl_mem_kineticOperator_domain f⟩)).re
  set s := ‖SpaceDHilbertSpace.mk (memHS_coulombSum_smul T f)‖
  have hs : s ≤ κ * Real.sqrt r := norm_coulombSum_le T Q f
  have hr0 : 0 ≤ r := Q.re_inner_kineticOperator_nonneg f
  have hcs : -(u * s) ≤ (inner ℂ (schwartzIncl volume f)
      (SpaceDHilbertSpace.mk (memHS_coulombSum_smul T f))).re := by
    have := abs_re_le_norm (inner ℂ (schwartzIncl volume f)
      (SpaceDHilbertSpace.mk (memHS_coulombSum_smul T f)))
    have := norm_inner_le_norm (𝕜 := ℂ) (schwartzIncl volume f)
      (SpaceDHilbertSpace.mk (memHS_coulombSum_smul T f))
    have := neg_abs_le (inner ℂ (schwartzIncl volume f)
      (SpaceDHilbertSpace.mk (memHS_coulombSum_smul T f))).re
    linarith
  have hu0 : 0 ≤ u := norm_nonneg _
  have hq := Real.sq_sqrt hr0
  have hus : u * s ≤ u * (κ * Real.sqrt r) := mul_le_mul_of_nonneg_left hs hu0
  nlinarith [sq_nonneg (Real.sqrt r - κ * u / 2), Real.sqrt_nonneg r]

/-- **A Hamiltonian with a finite sum of Coulomb-type terms is bounded below**:
`re ⟨ψ, H̄ ψ⟩ ≥ -(κ²/4) ‖ψ‖²` on the domain of the closure, `κ = Σ_t √κ_t`. -/
theorem _root_.QuantumMechanics.SpaceDQuantumSystem.coulombSumHamiltonian_bddBelow (ψ : Q.hamiltonianOperator.closure.domain) :
    -(sumKappa T Q ^ 2 / 4) * ‖(ψ : Q.HS)‖ ^ 2 ≤
      (inner ℂ (ψ : Q.HS) (Q.hamiltonianOperator.closure ψ)).re := by
  have hcl : Q.hamiltonianOperator.IsClosable :=
    (Q.coulombSumHamiltonian_isEssentiallySelfAdjoint T hQ).isClosable
  obtain ⟨u, h1, h2⟩ := (mem_graph_closure_iff hcl).mp
    ((mem_graph_iff _).mpr ⟨ψ, rfl, rfl⟩ : ((ψ : Q.HS), Q.hamiltonianOperator.closure ψ) ∈ _)
  have hl : Tendsto (fun n => -(sumKappa T Q ^ 2 / 4) * ‖(u n : Q.HS)‖ ^ 2) atTop
      (𝓝 (-(sumKappa T Q ^ 2 / 4) * ‖(ψ : Q.HS)‖ ^ 2)) :=
    ((h1.norm).pow 2).const_mul _
  have hr : Tendsto (fun n => (inner ℂ (u n : Q.HS) (Q.hamiltonianOperator (u n))).re) atTop
      (𝓝 (inner ℂ (ψ : Q.HS) (Q.hamiltonianOperator.closure ψ)).re) :=
    (Complex.continuous_re.tendsto _).comp (h1.inner h2)
  exact le_of_tendsto_of_tendsto' hl hr fun n =>
    Q.coulombSumHamiltonian_bddBelow_schwartz T hQ (u n)

end Sum

/-! ### Atoms and molecules -/

section Molecular

variable {N K : ℕ}

/-- The coordinate index of component `α` of particle `i`. -/
def idx (i : Fin N) (α : Fin 3) : Fin (N * 3) := finProdFinEquiv (i, α)

lemma idx_injective (i : Fin N) : Function.Injective (idx i) := fun _ _ h =>
  (Prod.mk.inj (finProdFinEquiv.injective h)).2

lemma idx_eq_idx {i j : Fin N} {α β : Fin 3} : idx i α = idx j β ↔ i = j ∧ α = β := by
  rw [idx, idx, finProdFinEquiv.injective.eq_iff, Prod.mk.injEq]

/-- The coordinate `α` of particle `i`. -/
noncomputable def coord (i : Fin N) (α : Fin 3) (x : Space (N * 3)) : ℝ :=
  inner ℝ (Space.basis (idx i α)) x

/-- The position of particle `i`. -/
noncomputable def pos (i : Fin N) (x : Space (N * 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun α => coord i α x

lemma norm_sub_eq_sqrt (u v : EuclideanSpace ℝ (Fin 3)) :
    ‖u - v‖ = Real.sqrt (∑ α, (u α - v α) ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  simp [Real.norm_eq_abs, sq_abs]

/-- The molecular potential
`Σ_{i,k} c_ik / |x_i - R_k| + Σ_{i<j} c_ij / |x_i - x_j|`. -/
noncomputable def molecularPotential (R : Fin K → EuclideanSpace ℝ (Fin 3))
    (cN : Fin N → Fin K → ℝ) (cE : Fin N → Fin N → ℝ) (x : Space (N * 3)) : ℝ :=
  (∑ i, ∑ k, cN i k / ‖pos i x - R k‖) +
    ∑ p : {p : Fin N × Fin N // p.1 < p.2}, cE p.1.1 p.1.2 / ‖pos p.1.1 x - pos p.1.2 x‖

lemma inner_basis_idx (i : Fin N) (α β : Fin 3) (j : Fin N) :
    inner ℝ (Space.basis (idx i α)) (Space.basis (idx j β)) =
      if i = j ∧ α = β then 1 else 0 := by
  rw [orthonormal_iff_ite.mp Space.basis.orthonormal]
  exact if_congr idx_eq_idx rfl rfl

/-- The electron–nucleus term `c / |x_i - R|`. -/
noncomputable def nucleusTerm (i : Fin N) (R : EuclideanSpace ℝ (Fin 3)) (c : ℝ) :
    CoulombTerm (N * 3) where
  basis := Space.basis
  dirs := Finset.univ.image (idx i)
  three_le := by rw [Finset.card_image_of_injective _ (idx_injective i)]; simp
  center := ∑ β, R β • Space.basis (idx i β)
  scale := 1
  scale_pos := one_pos
  coeff := c

lemma nucleusTerm_toFun (i : Fin N) (R : EuclideanSpace ℝ (Fin 3)) (c : ℝ) (x : Space (N * 3)) :
    (nucleusTerm i R c).toFun x = c / ‖pos i x - R‖ := by
  simp only [CoulombTerm.toFun, CoulombTerm.weight, SchwartzMap.partialSqOf, nucleusTerm, one_mul]
  rw [Finset.sum_image fun α _ β _ h => idx_injective i h, norm_sub_eq_sqrt]
  congr 2
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [inner_sub_right, inner_sum]
  simp only [real_inner_smul_right, inner_basis_idx, true_and, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rfl

lemma exists_pair_basis {i j : Fin N} (hij : i ≠ j) :
    ∃ (b : OrthonormalBasis (Fin (N * 3)) ℝ (Space (N * 3))) (S : Finset (Fin (N * 3))),
      3 ≤ S.card ∧ ∀ x, ∑ m ∈ S, inner ℝ (b m) x ^ 2 =
        (∑ α, (coord i α x - coord j α x) ^ 2) / 2 := by
  set u : Fin 3 → Space (N * 3) := fun α =>
    (1 / Real.sqrt 2) • (Space.basis (idx i α) - Space.basis (idx j α))
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hu : Orthonormal ℝ u := by
    rw [orthonormal_iff_ite]
    intro α β
    simp only [u, real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right,
      inner_basis_idx, true_and, hij, hij.symm, false_and, ite_false, sub_zero, zero_sub]
    split_ifs with h
    · field_simp; rw [h2]; ring
    · simp
  obtain ⟨w, b, hvw, hb⟩ := ((orthonormal_subtype_range hu.linearIndependent.injective).mpr
    hu).exists_orthonormalBasis_extension
  have hcard : Fintype.card w = N * 3 := by
    rw [← Module.finrank_eq_card_basis b.toBasis, Space.finrank_eq_dim]
  let e : w ≃ Fin (N * 3) := Fintype.equivFinOfCardEq hcard
  have hmem : ∀ α, u α ∈ w := fun α => hvw ⟨α, rfl⟩
  refine ⟨b.reindex e, Finset.univ.image fun α => e ⟨u α, hmem α⟩, ?_, fun x => ?_⟩
  · rw [Finset.card_image_of_injective]
    · simp
    · intro α β h
      exact hu.linearIndependent.injective (congrArg Subtype.val (e.injective h))
  · rw [Finset.sum_image fun α _ β _ h =>
      hu.linearIndependent.injective (congrArg Subtype.val (e.injective h))]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [OrthonormalBasis.reindex_apply, Equiv.symm_apply_apply, hb]
    simp only [u, real_inner_smul_left, inner_sub_left, coord]
    rw [mul_pow, div_pow, one_pow, h2]
    ring

/-- The electron–electron term `c / |x_i - x_j|`. -/
noncomputable def pairTerm {i j : Fin N} (hij : i ≠ j) (c : ℝ) : CoulombTerm (N * 3) where
  basis := (exists_pair_basis hij).choose
  dirs := (exists_pair_basis hij).choose_spec.choose
  three_le := (exists_pair_basis hij).choose_spec.choose_spec.1
  center := 0
  scale := 2
  scale_pos := two_pos
  coeff := c

lemma pairTerm_toFun {i j : Fin N} (hij : i ≠ j) (c : ℝ) (x : Space (N * 3)) :
    (pairTerm hij c).toFun x = c / ‖pos i x - pos j x‖ := by
  simp only [CoulombTerm.toFun, CoulombTerm.weight, SchwartzMap.partialSqOf, pairTerm, sub_zero]
  rw [(exists_pair_basis hij).choose_spec.choose_spec.2 x, norm_sub_eq_sqrt]
  congr 2
  rw [mul_div_cancel₀ _ two_ne_zero]
  rfl

/-- The terms of the molecular potential. -/
noncomputable def molecularTerms (R : Fin K → EuclideanSpace ℝ (Fin 3))
    (cN : Fin N → Fin K → ℝ) (cE : Fin N → Fin N → ℝ) :
    (Fin N × Fin K) ⊕ {p : Fin N × Fin N // p.1 < p.2} → CoulombTerm (N * 3) :=
  Sum.elim (fun p => nucleusTerm p.1 (R p.2) (cN p.1 p.2))
    (fun p => pairTerm (ne_of_lt p.2) (cE p.1.1 p.1.2))

lemma molecularPotential_eq (R : Fin K → EuclideanSpace ℝ (Fin 3))
    (cN : Fin N → Fin K → ℝ) (cE : Fin N → Fin N → ℝ) :
    molecularPotential R cN cE = coulombSum (molecularTerms R cN cE) := by
  funext x
  simp only [coulombSum, Fintype.sum_sum_type, molecularTerms, Sum.elim_inl, Sum.elim_inr,
    nucleusTerm_toFun, pairTerm_toFun, Fintype.sum_prod_type, molecularPotential]

variable (Q : SpaceDQuantumSystem (N * 3)) {R : Fin K → EuclideanSpace ℝ (Fin 3)}
  {cN : Fin N → Fin K → ℝ} {cE : Fin N → Fin N → ℝ} (hQ : Q.potential = molecularPotential R cN cE)

include hQ

/-- **Kato's theorem**: the Hamiltonian of `N` particles of mass `m` in `ℝ³` with the potential
`Σ_{i,k} c_ik / |x_i - R_k| + Σ_{i<j} c_ij / |x_i - x_j|` (fixed nuclei `R_k`, any real couplings)
is essentially self-adjoint on the Schwartz functions. -/
theorem _root_.QuantumMechanics.SpaceDQuantumSystem.molecularHamiltonian_isEssentiallySelfAdjoint :
    Q.hamiltonianOperator.IsEssentiallySelfAdjoint :=
  Q.coulombSumHamiltonian_isEssentiallySelfAdjoint _ (hQ.trans (molecularPotential_eq R cN cE))

/-- The closure of the molecular Hamiltonian has domain `H²(ℝ^{3N})`. -/
theorem _root_.QuantumMechanics.SpaceDQuantumSystem.molecularHamiltonian_closure_domain :
    Q.hamiltonianOperator.closure.domain = SobolevSubmodule (N * 3) 2 :=
  Q.coulombSumHamiltonian_closure_domain _ (hQ.trans (molecularPotential_eq R cN cE))

/-- The molecular Hamiltonian is bounded below. -/
theorem _root_.QuantumMechanics.SpaceDQuantumSystem.molecularHamiltonian_bddBelow : ∃ C : ℝ, ∀ ψ : Q.hamiltonianOperator.closure.domain,
    -C * ‖(ψ : Q.HS)‖ ^ 2 ≤ (inner ℂ (ψ : Q.HS) (Q.hamiltonianOperator.closure ψ)).re :=
  ⟨_, Q.coulombSumHamiltonian_bddBelow _ (hQ.trans (molecularPotential_eq R cN cE))⟩

end Molecular

end QM.Schrodinger
