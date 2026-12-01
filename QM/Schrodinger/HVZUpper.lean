/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.Schrodinger.HVZEss
import ForMathlib.Analysis.RadialLaplacian
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport

/-!
# The HVZ theorem, upper inclusion (F2)

Stage F2 of `docs/proposals/hvz-ground-state-2026-12.md`. For the molecule with `n + 1` electrons
(no symmetry, atomic units), every `λ ≥ E_n` lies in the essential spectrum of the closure of the
Hamiltonian (`hvz_upper`). The Weyl vectors are `Ψ(r, z) = g(r) Φ(z)`, where

* `Φ` is a compactly supported Schwartz approximate eigenvector of `H̄_n` at `E_n`
  (`exists_compact_approx_eigen`), from `ForMathlib.exists_approx_eigen_bottom`, the Schwartz
  core and the density of compactly supported Schwartz functions;
* `g(r) = L^{-3/2} e^{i k·r} h₀((r - a)/L)` is a wave packet of electron `0` with kinetic energy
  `|k|²/2 = λ - E_n`, spread over scale `L` and centred at `a = L² e₀`.

The kinetic defect of `g` is `O(1/L)`, the cross potential (attraction of electron `0` to the
nuclei, repulsion from the others) is `O(1/L²)` on the support, and the packets move to infinity,
so they are weakly null.

## Main results

* `laplacian_comp_symm_apply`, `laplacian_tensor`: the Laplacian under a linear isometry and of a
  tensor product.
* `hamiltonian_schwartz_ae`: `H f = -½Δf + V f` for Schwartz `f`.
* `hvz_upper`: **`[E_n, ∞) ⊆ σ_ess(H̄_{n+1})`**.
-/

namespace QuantumMechanics.SpaceDQuantumSystem

open MeasureTheory SchwartzMap SpaceDHilbertSpace LinearPMap Constants Filter Topology Metric
open scoped InnerProductSpace Laplacian ComplexConjugate

/-! ### The Laplacian under isometries and of tensor products -/

section Laplacian

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- **The Laplacian is invariant under linear isometries**: `Δ(f ∘ e⁻¹)(e p) = Δf(p)`. -/
lemma laplacian_comp_symm_apply (e : X ≃ₗᵢ[ℝ] Y) {f : X → ℂ} (hf : ContDiff ℝ 2 f) (p : X) :
    (Δ (f ∘ e.symm)) (e p) = (Δ f) p := by
  set v := stdOrthonormalBasis ℝ X
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ (v.map e),
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ v]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hfe : ContDiff ℝ 2 (f ∘ e.symm) := hf.comp e.symm.toContinuousLinearEquiv.contDiff
  rw [ForMathlib.iteratedFDeriv_two_apply_eq_deriv_deriv _ hfe.contDiffAt,
    ForMathlib.iteratedFDeriv_two_apply_eq_deriv_deriv _ hf.contDiffAt]
  congr 2
  funext t
  simp [OrthonormalBasis.map_apply]

variable {m : ℕ}

/-- **The Laplacian of a tensor product** `F(r, z) = g(r) Φ(z)` on `ℝ³ × Space m`. -/
lemma laplacian_tensor {g : R3 → ℂ} {Φ : Space m → ℂ} (hg : ContDiff ℝ 2 g)
    (hΦ : ContDiff ℝ 2 Φ) (p : WithLp 2 (R3 × Space m)) :
    (Δ (fun q : WithLp 2 (R3 × Space m) => g (WithLp.ofLp q).1 * Φ (WithLp.ofLp q).2)) p =
      (Δ g) (WithLp.ofLp p).1 * Φ (WithLp.ofLp p).2 +
        g (WithLp.ofLp p).1 * (Δ Φ) (WithLp.ofLp p).2 := by
  set u := EuclideanSpace.basisFun (Fin 3) ℝ
  set w := u.prod (Space.basis (d := m))
  set F := fun q : WithLp 2 (R3 × Space m) => g (WithLp.ofLp q).1 * Φ (WithLp.ofLp q).2
  have hF : ContDiff ℝ 2 F :=
    (hg.comp (contDiff_fst.comp WithLp.contDiff_ofLp)).mul
      (hΦ.comp (contDiff_snd.comp WithLp.contDiff_ofLp))
  have hl : ∀ α, iteratedFDeriv ℝ 2 F p ![w (Sum.inl α), w (Sum.inl α)] =
      iteratedFDeriv ℝ 2 g (WithLp.ofLp p).1 ![u α, u α] * Φ (WithLp.ofLp p).2 := by
    intro α
    rw [ForMathlib.iteratedFDeriv_two_apply_eq_deriv_deriv _ hF.contDiffAt,
      ForMathlib.iteratedFDeriv_two_apply_eq_deriv_deriv _ hg.contDiffAt]
    have h : (fun t : ℝ => F (p + t • w (Sum.inl α))) =
        fun t => g ((WithLp.ofLp p).1 + t • u α) * Φ (WithLp.ofLp p).2 := by
      funext t
      simp [F, w, OrthonormalBasis.prod_apply]
    rw [h, deriv_mul_const_field', deriv_mul_const_field']
  have hr : ∀ b, iteratedFDeriv ℝ 2 F p ![w (Sum.inr b), w (Sum.inr b)] =
      g (WithLp.ofLp p).1 * iteratedFDeriv ℝ 2 Φ (WithLp.ofLp p).2 ![Space.basis b,
        Space.basis b] := by
    intro b
    rw [ForMathlib.iteratedFDeriv_two_apply_eq_deriv_deriv _ hF.contDiffAt,
      ForMathlib.iteratedFDeriv_two_apply_eq_deriv_deriv _ hΦ.contDiffAt]
    have h : (fun t : ℝ => F (p + t • w (Sum.inr b))) =
        fun t => g (WithLp.ofLp p).1 * Φ ((WithLp.ofLp p).2 + t • Space.basis b) := by
      funext t
      simp [F, w, OrthonormalBasis.prod_apply]
    rw [h, deriv_const_mul_field', deriv_const_mul_field']
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ w,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ u,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ (Space.basis (d := m))]
  simp only [Fintype.sum_sum_type, hl, hr, Finset.sum_mul, Finset.mul_sum]

end Laplacian

/-! ### The Hamiltonian on Schwartz functions -/

section Schwartz

variable {d : ℕ} (Q : SpaceDQuantumSystem d) {τ : Type*} [Fintype τ] (T : τ → CoulombTerm d)

lemma norm_sq_eq_integral (h : SpaceDHilbertSpace d) : ‖h‖ ^ 2 = ∫ x, ‖h x‖ ^ 2 := by
  have h1 := inner_eq_integral_conj_mul h h
  rw [inner_self_eq_norm_sq_to_K] at h1
  have h2 : (fun x => conj (h x) * h x) = fun x => ((‖h x‖ ^ 2 : ℝ) : ℂ) := by
    funext x; rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [h2, integral_complex_ofReal] at h1
  exact Complex.ofReal_injective (by push_cast; exact h1)

/-- **The Hamiltonian on Schwartz functions** is `-½Δf + V f` pointwise, in atomic units. -/
lemma hamiltonian_schwartz_ae (hm : Q.m = (ℏ : ℝ) ^ 2) (hQ : Q.potential = coulombSum T)
    (f : 𝓢(Space d, ℂ)) :
    (Q.hamiltonianOperator (Q.schwartzDom T hQ f) : Space d → ℂ) =ᵐ[volume]
      fun x => -(1 / 2 : ℂ) * (Δ (⇑f : Space d → ℂ)) x + (Q.potential x : ℂ) * f x := by
  have hη := Q.mem_hamiltonian_domain_schwartz T hQ f
  have hT : schwartzIncl volume f ∈ (kineticOperator (Q := Q)).domain := hη.1
  have hV : schwartzIncl volume f ∈ Q.potentialOperator.domain := hη.2
  have hsplit : Q.hamiltonianOperator (Q.schwartzDom T hQ f) =
      kineticOperator (Q := Q) ⟨schwartzIncl volume f, hT⟩ +
        Q.potentialOperator ⟨schwartzIncl volume f, hV⟩ := rfl
  rw [hsplit, Q.kineticOperator_schwartz f hT, Q.potentialOperator_schwartz_sum T hQ f hV]
  filter_upwards [Lp.coeFn_add (schwartzIncl volume (Q.kineticCLM f))
    (SpaceDHilbertSpace.mk (memHS_coulombSum_smul T f)),
    schwartzIncl_coe_ae (Q.kineticCLM f),
    SpaceDHilbertSpace.coeFn_mk (memHS_coulombSum_smul T f),
    schwartzIncl_coe_ae f] with x h1 h2 h3 h4
  rw [h1, Pi.add_apply, h2, h3, Pi.smul_apply', h4, Q.kineticCLM_apply_eq_laplacian hm f x, ← hQ]
  simp

/-- `‖H f‖ ≤ (3/2) ‖T f‖ + (κ²/2) ‖f‖` on Schwartz functions. -/
lemma norm_hamiltonian_schwartz_le (hQ : Q.potential = coulombSum T) (f : 𝓢(Space d, ℂ)) :
    ‖Q.hamiltonianOperator (Q.schwartzDom T hQ f)‖ ≤
      3 / 2 * ‖schwartzIncl volume (Q.kineticCLM f)‖ +
        sumKappa T Q ^ 2 / 2 * ‖schwartzIncl volume f‖ := by
  have hη := Q.mem_hamiltonian_domain_schwartz T hQ f
  have hT : schwartzIncl volume f ∈ (kineticOperator (Q := Q)).domain := hη.1
  have hsplit : Q.hamiltonianOperator (Q.schwartzDom T hQ f) =
      kineticOperator (Q := Q) ⟨schwartzIncl volume f, hT⟩ +
        Q.potentialOperator ⟨schwartzIncl volume f, hη.2⟩ := rfl
  have hrel := Q.coulombSum_relBound T hQ ⟨schwartzIncl volume f, hT⟩
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  rw [Q.kineticOperator_schwartz f hT] at hrel ⊢
  have := norm_nonneg (schwartzIncl volume (Q.kineticCLM f))
  change _ + ‖Q.potentialOperator ⟨schwartzIncl volume f, _⟩‖ ≤ _
  linarith

lemma schwartzDom_sub (hQ : Q.potential = coulombSum T) (f g : 𝓢(Space d, ℂ)) :
    Q.schwartzDom T hQ (f - g) = Q.schwartzDom T hQ f - Q.schwartzDom T hQ g :=
  Subtype.ext (map_sub (schwartzIncl volume) f g)

end Schwartz

/-! ### Compactly supported approximate eigenvectors of `H̄_n` at `E_n` -/

section Approx

variable {K : ℕ} (R : Fin K → EuclideanSpace ℝ (Fin 3)) (Z : Fin K → ℝ)

lemma essSA_molecule (N : ℕ) : (molecule N R Z).hamiltonianOperator.IsEssentiallySelfAdjoint :=
  molecularHamiltonian_isEssentiallySelfAdjoint (molecule N R Z) (R := R)
    (cN := fun (_ : Fin N) k => -Z k) (cE := fun _ _ => (1 : ℝ)) rfl

/-- **Compactly supported approximate eigenvectors at `E_n`.** For every `δ > 0` there is a
compactly supported Schwartz `Φ` with `‖Φ‖ = 1` and `‖-½ΔΦ + V_n Φ - E_n Φ‖ ≤ δ`. -/
theorem exists_compact_approx_eigen (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ Φ : 𝓢(Space (n * 3), ℂ), HasCompactSupport (⇑Φ) ∧ ∫ z, ‖Φ z‖ ^ 2 = 1 ∧
      Integrable (fun z => ‖-(1 / 2 : ℂ) * (Δ (⇑Φ : Space (n * 3) → ℂ)) z +
        ((molecule n R Z).potential z : ℂ) * Φ z - (molEnergy n R Z : ℂ) * Φ z‖ ^ 2) ∧
      ∫ z, ‖-(1 / 2 : ℂ) * (Δ (⇑Φ : Space (n * 3) → ℂ)) z +
        ((molecule n R Z).potential z : ℂ) * Φ z - (molEnergy n R Z : ℂ) * Φ z‖ ^ 2 ≤ δ ^ 2 := by
  set Q := molecule n R Z
  have hQ := molecule_potential R Z n
  have hm := molecule_m R Z n
  set T := molecularTerms R (fun (_ : Fin n) k => -Z k) (fun _ _ => (1 : ℝ))
  set E := molEnergy n R Z
  set A := Q.hamiltonianOperator.closure
  have hA : IsSelfAdjoint A := isSelfAdjoint_molecule R Z n
  have hE : ∀ x : A.domain, E * ‖(x : Q.HS)‖ ^ 2 ≤ (⟪(x : Q.HS), A x⟫_ℂ).re :=
    formEnergy_mul_le (molecule_formValues_bddBelow R Z n)
  obtain ⟨ψ, hψ1, hψt⟩ := ForMathlib.exists_approx_eigen_bottom hA hE
    (fun ε hε => exists_form_lt (formValues_nonempty_molecule R Z n) hε)
  obtain ⟨k, hk⟩ := (hψt.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < δ / 4))).exists
  set ψ0 := ψ k
  have hcl : Q.hamiltonianOperator.IsClosable := (essSA_molecule R Z n).isClosable
  have hk' : ‖A ψ0 - (E : ℂ) • (ψ0 : Q.HS)‖ < δ / 4 := hk
  have hψ0 : ‖(ψ0 : Q.HS)‖ = 1 := hψ1 k
  obtain ⟨u, hu1, hu2⟩ := (mem_graph_closure_iff hcl).mp
    ((mem_graph_iff _).mpr ⟨ψ0, rfl, rfl⟩ : ((ψ0 : Q.HS), A ψ0) ∈ A.graph)
  have hc0 : 0 ≤ sumKappa T Q ^ 2 / 2 := by positivity
  set C0 := 5 / 2 + sumKappa T Q ^ 2 / 2 + 2 * |E| + 1
  have hC0 : 0 < C0 := by positivity
  set η := min (1 / 4) (δ / (4 * C0))
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hη1 : η ≤ 1 / 4 := min_le_left _ _
  have hη2 : C0 * η ≤ δ / 4 := by
    have := min_le_right (1 / 4 : ℝ) (δ / (4 * C0))
    calc C0 * η ≤ C0 * (δ / (4 * C0)) := mul_le_mul_of_nonneg_left this hC0.le
      _ = δ / 4 := by field_simp
  obtain ⟨j, hj1, hj2⟩ := ((Metric.tendsto_nhds.mp hu1 η hη).and
    (Metric.tendsto_nhds.mp hu2 η hη)).exists
  rw [dist_eq_norm] at hj1 hj2
  obtain ⟨f, hf⟩ : (u j : Q.HS) ∈ SchwartzSubmodule (n * 3) := by
    rw [← kineticOperator_domain (Q := Q)]; exact (u j).2.1
  have hf' : schwartzIncl volume f = (u j : Q.HS) := hf
  have huf : u j = Q.schwartzDom T hQ f := Subtype.ext hf'.symm
  -- a compactly supported Schwartz function close to `f` in the graph norm
  set Γ : 𝓢(Space (n * 3), ℂ) → Q.HS × Q.HS :=
    fun g => (schwartzIncl volume g, schwartzIncl volume (Q.kineticCLM g))
  have hΓ : Continuous Γ := (schwartzIncl volume).continuous.prodMk
    ((schwartzIncl volume).continuous.comp (Q.kineticCLM).continuous)
  obtain ⟨f', hf'c, hf'U⟩ :=
    (SchwartzMap.dense_hasCompactSupport (E := Space (n * 3)) (F := ℂ)).exists_mem_open
    (isOpen_ball.preimage hΓ) ⟨f, (mem_ball_self hη : Γ f ∈ ball (Γ f) η)⟩
  have hf'U' : dist (Γ f') (Γ f) < η := hf'U
  rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm] at hf'U'
  obtain ⟨hd1, hd2⟩ := hf'U'
  have hHd : ‖Q.hamiltonianOperator (Q.schwartzDom T hQ f') -
      Q.hamiltonianOperator (Q.schwartzDom T hQ f)‖ ≤ (3 / 2 + sumKappa T Q ^ 2 / 2) * η := by
    rw [← LinearPMap.map_sub, ← schwartzDom_sub]
    refine (Q.norm_hamiltonian_schwartz_le T hQ (f' - f)).trans ?_
    rw [_root_.map_sub, _root_.map_sub, _root_.map_sub]
    have h1 := mul_le_mul_of_nonneg_left hd1.le hc0
    have h2 := mul_le_mul_of_nonneg_left hd2.le (by norm_num : (0 : ℝ) ≤ 3 / 2)
    linarith
  set v := schwartzIncl volume f'
  have hvψ : ‖v - (ψ0 : Q.HS)‖ ≤ 2 * η := by
    have e : v - (ψ0 : Q.HS) = (v - schwartzIncl volume f) + ((u j : Q.HS) - ψ0) := by
      rw [← hf']; abel
    rw [e]; refine (norm_add_le _ _).trans ?_; linarith
  have hHu : Q.hamiltonianOperator (u j) = Q.hamiltonianOperator (Q.schwartzDom T hQ f) := by
    rw [huf]
  set w := Q.hamiltonianOperator (Q.schwartzDom T hQ f')
  have hdef : ‖w - (E : ℂ) • v‖ ≤ δ / 2 := by
    have e : w - (E : ℂ) • v = (w - Q.hamiltonianOperator (Q.schwartzDom T hQ f)) +
        (Q.hamiltonianOperator (u j) - A ψ0) + (A ψ0 - (E : ℂ) • (ψ0 : Q.HS)) +
        (E : ℂ) • ((ψ0 : Q.HS) - v) := by
      rw [hHu, smul_sub]; abel
    rw [e]
    refine norm_add₄_le.trans ?_
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, norm_sub_rev (ψ0 : Q.HS)]
    have h3 := mul_le_mul_of_nonneg_left hvψ (abs_nonneg E)
    have hC0e : C0 * η = (5 / 2 + sumKappa T Q ^ 2 / 2 + 2 * |E|) * η + η := by
      simp only [C0]; ring
    nlinarith
  have hv1 : 1 / 2 ≤ ‖v‖ := by
    have := norm_sub_norm_le (ψ0 : Q.HS) v
    rw [hψ0, norm_sub_rev] at this
    linarith
  have hv0 : 0 < ‖v‖ := by linarith
  -- normalise
  set sc : ℝ := ‖v‖⁻¹
  set Φ : 𝓢(Space (n * 3), ℂ) := (sc : ℂ) • f'
  have hΦv : schwartzIncl volume Φ = (sc : ℂ) • v := map_smul _ _ _
  have hΦw : Q.hamiltonianOperator (Q.schwartzDom T hQ Φ) = (sc : ℂ) • w := by
    have : Q.schwartzDom T hQ Φ = (sc : ℂ) • Q.schwartzDom T hQ f' :=
      Subtype.ext (map_smul (schwartzIncl volume) _ _)
    rw [this, LinearPMap.map_smul]
  have hae : (fun z => -(1 / 2 : ℂ) * (Δ (⇑Φ : Space (n * 3) → ℂ)) z +
      (Q.potential z : ℂ) * Φ z - (E : ℂ) * Φ z) =ᵐ[volume]
      ⇑(Q.hamiltonianOperator (Q.schwartzDom T hQ Φ) - (E : ℂ) • schwartzIncl volume Φ) := by
    filter_upwards [Lp.coeFn_sub (Q.hamiltonianOperator (Q.schwartzDom T hQ Φ))
      ((E : ℂ) • schwartzIncl volume Φ), Lp.coeFn_smul (E : ℂ) (schwartzIncl volume Φ),
      Q.hamiltonian_schwartz_ae T hm hQ Φ, schwartzIncl_coe_ae Φ] with z h1 h2 h3 h4
    rw [h1, Pi.sub_apply, h2, Pi.smul_apply, h3, h4, smul_eq_mul]
  have hint : ∫ z, ‖-(1 / 2 : ℂ) * (Δ (⇑Φ : Space (n * 3) → ℂ)) z +
      (Q.potential z : ℂ) * Φ z - (E : ℂ) * Φ z‖ ^ 2 =
      ∫ z, ‖(Q.hamiltonianOperator (Q.schwartzDom T hQ Φ) -
        (E : ℂ) • schwartzIncl volume Φ : Q.HS) z‖ ^ 2 :=
    integral_congr_ae (hae.mono fun z hz => by simp only [hz])
  refine ⟨Φ, ?_, ?_, ?_, ?_⟩
  · refine hf'c.mono fun x hx => ?_
    rw [Function.mem_support] at hx ⊢
    intro h0
    apply hx
    simp [Φ, h0]
  · rw [← norm_schwartzIncl_sq, hΦv, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hv0), inv_mul_cancel₀ hv0.ne', one_pow]
  · set G := Q.hamiltonianOperator (Q.schwartzDom T hQ Φ) - (E : ℂ) • schwartzIncl volume Φ
    have hG : Integrable fun z => ‖(G : Space (n * 3) → ℂ) z‖ ^ 2 :=
      (memLp_two_iff_integrable_sq_norm (Lp.memLp G).aestronglyMeasurable).mp (Lp.memLp G)
    exact hG.congr (hae.mono fun z hz => by simp only [hz])
  · have hel : Q.hamiltonianOperator (Q.schwartzDom T hQ Φ) - (E : ℂ) • schwartzIncl volume Φ =
        (sc : ℂ) • (w - (E : ℂ) • v) := by
      rw [hΦw, hΦv, smul_sub, smul_comm]
    have hn : ‖(sc : ℂ) • (w - (E : ℂ) • v)‖ = ‖v‖⁻¹ * ‖w - (E : ℂ) • v‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv0)]
    rw [hint, ← norm_sq_eq_integral (Q.hamiltonianOperator (Q.schwartzDom T hQ Φ) -
      (E : ℂ) • schwartzIncl volume Φ), hel, hn]
    have : ‖v‖⁻¹ * ‖w - (E : ℂ) • v‖ ≤ δ := by
      rw [inv_mul_le_iff₀ hv0]
      have := mul_le_mul_of_nonneg_left hv1 hδ.le
      linarith
    have h0 : 0 ≤ ‖v‖⁻¹ * ‖w - (E : ℂ) • v‖ := by positivity
    exact pow_le_pow_left₀ h0 this 2

end Approx

/-! ### Wave packets of one electron -/

section Packet

/-- A smooth bump on `ℝ³`, `1` on the ball of radius `½` and `0` outside the unit ball. -/
noncomputable def bump3 : ContDiffBump (0 : R3) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

/-- `∫ b²` for the bump. -/
noncomputable def bumpSq : ℝ := ∫ r, bump3 r ^ 2

lemma integrable_bump3_sq : Integrable fun r : R3 => bump3 r ^ 2 :=
  ((continuous_pow 2).comp bump3.continuous).integrable_of_hasCompactSupport
    (bump3.hasCompactSupport.comp_left (g := fun x : ℝ => x ^ 2) (by norm_num))

lemma bumpSq_pos : 0 < bumpSq := by
  rw [bumpSq, integral_pos_iff_support_of_nonneg (fun r => by positivity) integrable_bump3_sq]
  refine lt_of_lt_of_le (measure_ball_pos volume (0 : R3) one_pos) (measure_mono ?_)
  intro r hr
  have h := bump3.pos_of_mem_ball (by simpa [bump3] using hr)
  exact (pow_pos h 2).ne'

/-- The normalised bump `h₀ = b / ‖b‖₂`, complex valued. -/
noncomputable def h0 (r : R3) : ℂ := ((bumpSq ^ (-(1 / 2 : ℝ)) * bump3 r : ℝ) : ℂ)

lemma contDiff_h0 : ContDiff ℝ (⊤ : ℕ∞) h0 :=
  Complex.ofRealCLM.contDiff.comp (contDiff_const.mul bump3.contDiff)

lemma norm_h0_sq (r : R3) : ‖h0 r‖ ^ 2 = bumpSq⁻¹ * bump3 r ^ 2 := by
  have hp := bumpSq_pos
  have e : (bumpSq ^ (-(1 / 2 : ℝ))) ^ 2 = bumpSq⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le]; norm_num; exact Real.rpow_neg_one _
  rw [h0, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, e]

lemma integral_norm_h0_sq : ∫ r, ‖h0 r‖ ^ 2 = 1 := by
  simp_rw [norm_h0_sq]
  rw [integral_const_mul]
  exact inv_mul_cancel₀ bumpSq_pos.ne'

lemma tsupport_h0 : tsupport h0 ⊆ closedBall 0 1 := by
  have hs : Function.support h0 ⊆ Function.support bump3 := fun r hr hb => hr (by simp [h0, hb])
  have := closure_mono hs
  rw [← tsupport, ← tsupport, bump3.tsupport_eq] at this
  simpa [bump3] using this

lemma h0_eq_zero {r : R3} (hr : 1 < ‖r‖) : h0 r = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => by
    have := tsupport_h0 h; rw [mem_closedBall, dist_zero_right] at this; linarith

/-- The orthonormal basis of `ℝ³`. -/
noncomputable abbrev basis3 : OrthonormalBasis (Fin 3) ℝ R3 := EuclideanSpace.basisFun (Fin 3) ℝ

/-- The size of the derivatives of `h₀` that enter the kinetic defect. -/
noncomputable def packetBound (k : R3) (s : R3) : ℝ :=
  ∑ α, (‖k‖ * ‖fderiv ℝ h0 s (basis3 α)‖ + ‖iteratedFDeriv ℝ 2 h0 s ![basis3 α, basis3 α]‖)

lemma continuous_packetBound (k : R3) : Continuous (packetBound k) := by
  have h1 : Continuous (fderiv ℝ h0) := contDiff_h0.continuous_fderiv (by simp)
  have h2 : Continuous (iteratedFDeriv ℝ 2 h0) := contDiff_h0.continuous_iteratedFDeriv (by simp)
  unfold packetBound
  refine continuous_finsetSum _ fun α _ => ?_
  exact (continuous_const.mul ((h1.clm_apply continuous_const).norm)).add
    (((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => R3) ℂ
      ![basis3 α, basis3 α]).continuous.comp h2).norm)

lemma packetBound_eq_zero (k : R3) {s : R3} (hs : 1 < ‖s‖) : packetBound k s = 0 := by
  have hn : s ∉ tsupport h0 := fun h => by
    have := tsupport_h0 h; rw [mem_closedBall, dist_zero_right] at this; linarith
  have h1 : fderiv ℝ h0 s = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hn (tsupport_fderiv_subset ℝ h)
  have h2 : iteratedFDeriv ℝ 2 h0 s = 0 :=
    image_eq_zero_of_notMem_tsupport fun h =>
      hn (tsupport_iteratedFDeriv_subset (𝕜 := ℝ) 2 h)
  simp [packetBound, h1, h2]

lemma hasCompactSupport_packetBound (k : R3) : HasCompactSupport (packetBound k) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : R3) 1) fun s hs => by
    rw [mem_closedBall, dist_zero_right, not_le] at hs
    exact packetBound_eq_zero k hs

/-- **The wave packet** `g(r) = L^{-3/2} e^{i k·r} h₀((r - a)/L)`. -/
noncomputable def packet (k a : R3) (L : ℝ) (r : R3) : ℂ :=
  ((L ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp ((⟪k, r⟫_ℝ : ℂ) * Complex.I) * h0 (L⁻¹ • (r - a))

lemma contDiff_packet (k a : R3) (L : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (packet k a L) := by
  unfold packet
  refine (contDiff_const.mul ?_).mul (contDiff_h0.comp ?_)
  · exact ((Complex.ofRealCLM.contDiff.comp
      ((contDiff_const (c := k)).inner ℝ (contDiff_id (𝕜 := ℝ) (E := R3)))).mul
      contDiff_const).cexp
  · exact (contDiff_const (c := L⁻¹)).smul ((contDiff_id (𝕜 := ℝ) (E := R3)).sub
      (contDiff_const (c := a)))

lemma packet_ne_zero {k a : R3} {L : ℝ} (hL : 0 < L) {r : R3} (h : packet k a L r ≠ 0) :
    ‖r - a‖ ≤ L := by
  by_contra hlt
  rw [not_le] at hlt
  refine h ?_
  have : 1 < ‖L⁻¹ • (r - a)‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hL, inv_mul_eq_div, lt_div_iff₀ hL,
      one_mul]
    exact hlt
  simp [packet, h0_eq_zero this]

/-- `∫ f((r - a)/L) dr = L³ ∫ f`. -/
lemma integral_comp_affine (f : R3 → ℝ) (a : R3) {L : ℝ} (hL : 0 ≤ L) :
    ∫ r, f (L⁻¹ • (r - a)) = L ^ 3 * ∫ r, f r := by
  rw [integral_sub_right_eq_self (fun r => f (L⁻¹ • r)) a,
    MeasureTheory.Measure.integral_comp_inv_smul_of_nonneg volume f hL]
  simp [finrank_euclideanSpace, smul_eq_mul]

lemma norm_packet_sq (k a : R3) {L : ℝ} (hL : 0 < L) (r : R3) :
    ‖packet k a L r‖ ^ 2 = (L ^ 3)⁻¹ * ‖h0 (L⁻¹ • (r - a))‖ ^ 2 := by
  have e : (L ^ (-(3 / 2 : ℝ))) ^ 2 = (L ^ 3)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le, ← Real.rpow_natCast, ← Real.rpow_neg hL.le]
    norm_num
  rw [packet, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs, e]

/-- **The packet is normalised.** -/
lemma integral_norm_packet_sq (k a : R3) {L : ℝ} (hL : 0 < L) :
    ∫ r, ‖packet k a L r‖ ^ 2 = 1 := by
  simp_rw [norm_packet_sq k a hL]
  rw [integral_const_mul, integral_comp_affine (fun s => ‖h0 s‖ ^ 2) a hL.le,
    integral_norm_h0_sq, mul_one, inv_mul_cancel₀ (by positivity)]

/-- **The second derivative of an oscillating, dilated profile** at `0`. -/
lemma deriv_deriv_exp_mul (A : ℂ) (θ κ c : ℝ) {H : ℝ → ℂ} (hH : ContDiff ℝ (⊤ : ℕ∞) H) :
    deriv (deriv fun t : ℝ => A * Complex.exp (((θ + t * κ : ℝ) : ℂ) * Complex.I) * H (c * t)) 0 =
      A * Complex.exp ((θ : ℂ) * Complex.I) * (-(κ : ℂ) ^ 2 * H 0 +
        2 * ((κ : ℂ) * Complex.I) * ((c : ℂ) * deriv H 0) + (c : ℂ) ^ 2 * deriv (deriv H) 0) := by
  have hd1 : Differentiable ℝ H := hH.differentiable (by simp)
  have hd2 : Differentiable ℝ (deriv H) :=
    (contDiff_infty_iff_deriv.mp hH).2.differentiable (by simp)
  set P : ℝ → ℂ := fun t => Complex.exp (((θ + t * κ : ℝ) : ℂ) * Complex.I)
  have hP : ∀ t, HasDerivAt P (P t * ((κ : ℂ) * Complex.I)) t := fun t => by
    have h1 : HasDerivAt (fun t : ℝ => θ + t * κ) κ t := by
      simpa using ((hasDerivAt_id t).mul_const κ).const_add θ
    exact (h1.ofReal_comp.mul_const Complex.I).cexp
  have hS : ∀ (F : ℝ → ℂ), Differentiable ℝ F → ∀ t,
      HasDerivAt (fun t => F (c * t)) ((c : ℂ) * deriv F (c * t)) t := fun F hF t => by
    have h := (hF (c * t)).hasDerivAt.scomp t ((hasDerivAt_id t).const_mul c)
    rw [mul_one, Complex.real_smul] at h
    exact h
  set G' : ℝ → ℂ := fun t =>
    A * (P t * ((κ : ℂ) * Complex.I) * H (c * t) + P t * ((c : ℂ) * deriv H (c * t)))
  have hG : ∀ t, HasDerivAt (fun t : ℝ => A * P t * H (c * t)) (G' t) t := fun t => by
    have := ((hP t).mul (hS H hd1 t)).const_mul A
    convert this using 1
    funext t; simp only [Pi.mul_apply]; ring
  have hdG : deriv (fun t : ℝ => A * P t * H (c * t)) = G' := funext fun t => (hG t).deriv
  change deriv (deriv fun t : ℝ => A * P t * H (c * t)) 0 = _
  rw [hdG]
  have hG' : HasDerivAt G' (A * ((P 0 * ((κ : ℂ) * Complex.I) * ((κ : ℂ) * Complex.I) * H (c * 0) +
      P 0 * ((κ : ℂ) * Complex.I) * ((c : ℂ) * deriv H (c * 0))) +
      (P 0 * ((κ : ℂ) * Complex.I) * ((c : ℂ) * deriv H (c * 0)) +
        P 0 * ((c : ℂ) * ((c : ℂ) * deriv (deriv H) (c * 0)))))) 0 := by
    have h1 := (((hP 0).mul_const ((κ : ℂ) * Complex.I)).mul (hS H hd1 0))
    have h2 := (hP 0).mul ((hS (deriv H) hd2 0).const_mul (c : ℂ))
    exact (h1.add h2).const_mul A
  rw [hG'.deriv]
  simp only [P, mul_zero, add_zero, zero_mul]
  ring_nf
  rw [Complex.I_sq]
  ring

lemma packet_line (k a : R3) (L : ℝ) (r v : R3) (t : ℝ) :
    packet k a L (r + t • v) = ((L ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) *
      Complex.exp (((⟪k, r⟫_ℝ + t * ⟪k, v⟫_ℝ : ℝ) : ℂ) * Complex.I) *
        h0 (L⁻¹ • (r - a) + (L⁻¹ * t) • v) := by
  have e : r + t • v - a = (r - a) + t • v := by abel
  simp only [packet, inner_add_right, inner_smul_right, e, smul_add, smul_smul]

/-- **The Laplacian of the packet**, with `s = (r - a)/L` and `k_α = ⟪k, e_α⟫`. -/
lemma laplacian_packet (k a : R3) {L : ℝ} (r : R3) :
    (Δ (packet k a L)) r = ((L ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) *
      Complex.exp ((⟪k, r⟫_ℝ : ℂ) * Complex.I) * ∑ α, (-((⟪k, basis3 α⟫_ℝ : ℝ) : ℂ) ^ 2 *
        h0 (L⁻¹ • (r - a)) + 2 * ((⟪k, basis3 α⟫_ℝ : ℂ) * Complex.I) *
          ((L⁻¹ : ℝ) * fderiv ℝ h0 (L⁻¹ • (r - a)) (basis3 α)) +
        ((L⁻¹ : ℝ) : ℂ) ^ 2 * iteratedFDeriv ℝ 2 h0 (L⁻¹ • (r - a)) ![basis3 α, basis3 α]) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ basis3, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  set s := L⁻¹ • (r - a)
  set v := basis3 α
  set H : ℝ → ℂ := fun τ => h0 (s + τ • v)
  have hH : ContDiff ℝ (⊤ : ℕ∞) H :=
    contDiff_h0.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  rw [ForMathlib.iteratedFDeriv_two_apply_eq_deriv_deriv _
    ((contDiff_packet k a L).of_le (by simp)).contDiffAt]
  have hline : (fun t : ℝ => packet k a L (r + t • v)) = fun t =>
      ((L ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (((⟪k, r⟫_ℝ + t * ⟪k, v⟫_ℝ : ℝ) : ℂ) *
        Complex.I) * H (L⁻¹ * t) := funext fun t => packet_line k a L r v t
  rw [hline, deriv_deriv_exp_mul _ _ _ _ hH]
  have hd1 : deriv H 0 = fderiv ℝ h0 s v := by
    have hl : HasDerivAt (fun τ : ℝ => s + τ • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add s
    have := ((contDiff_h0.differentiable (by simp)) (s + (0 : ℝ) • v)).hasFDerivAt.comp_hasDerivAt
      (0 : ℝ) hl
    rw [zero_smul, add_zero] at this
    exact this.deriv
  have hd2 : deriv (deriv H) 0 = iteratedFDeriv ℝ 2 h0 s ![v, v] :=
    (ForMathlib.iteratedFDeriv_two_apply_eq_deriv_deriv v
      (contDiff_h0.of_le (by simp)).contDiffAt).symm
  have h00 : H 0 = h0 s := by simp [H]
  rw [hd1, hd2, h00]

/-- **The kinetic defect of the packet**: `|(-½Δ - |k|²/2) g| ≤ L^{-3/2} L⁻¹ M₀((r - a)/L)`. -/
lemma norm_kinDefect_le (k a : R3) {L : ℝ} (hL : 1 ≤ L) (r : R3) :
    ‖-(1 / 2 : ℂ) * (Δ (packet k a L)) r - ((‖k‖ ^ 2 / 2 : ℝ) : ℂ) * packet k a L r‖ ≤
      L ^ (-(3 / 2 : ℝ)) * L⁻¹ * packetBound k (L⁻¹ • (r - a)) := by
  have hL0 : 0 < L := by linarith
  set s := L⁻¹ • (r - a)
  set A : ℂ := ((L ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ)
  set e : ℂ := Complex.exp ((⟪k, r⟫_ℝ : ℂ) * Complex.I)
  have hk : ∑ α, (⟪k, basis3 α⟫_ℝ) ^ 2 = ‖k‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun α _ => ?_
    simp [basis3, Real.norm_eq_abs, sq_abs, EuclideanSpace.inner_single_right]
  have hpk : ((‖k‖ ^ 2 / 2 : ℝ) : ℂ) * packet k a L r =
      A * e * ∑ α, (((⟪k, basis3 α⟫_ℝ : ℝ) : ℂ) ^ 2 / 2 * h0 s) := by
    rw [← Finset.sum_mul, ← Finset.sum_div, ← hk]
    simp only [packet, A, e, s]; push_cast; ring
  rw [laplacian_packet, hpk]
  have key : ∀ S T : ℂ, -(1 / 2 : ℂ) * (A * e * S) - A * e * T = A * e * (-(1 / 2 : ℂ) * S - T) :=
    fun S T => by ring
  rw [key, Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [Finset.sum_congr rfl fun α _ => (by ring : -(1 / 2 : ℂ) * (-((⟪k, basis3 α⟫_ℝ : ℝ) : ℂ) ^ 2 *
      h0 s + 2 * ((⟪k, basis3 α⟫_ℝ : ℂ) * Complex.I) * ((L⁻¹ : ℝ) * fderiv ℝ h0 s (basis3 α)) +
      ((L⁻¹ : ℝ) : ℂ) ^ 2 * iteratedFDeriv ℝ 2 h0 s ![basis3 α, basis3 α]) -
      ((⟪k, basis3 α⟫_ℝ : ℝ) : ℂ) ^ 2 / 2 * h0 s =
      -(Complex.I * ((⟪k, basis3 α⟫_ℝ : ℂ) * ((L⁻¹ : ℝ) * fderiv ℝ h0 s (basis3 α)))) -
        (1 / 2 : ℂ) * (((L⁻¹ : ℝ) : ℂ) ^ 2 * iteratedFDeriv ℝ 2 h0 s ![basis3 α, basis3 α]))]
  rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hL0 _), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_pos_of_pos hL0 _).le
  rw [packetBound, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ => ?_)
  have hκ : |⟪k, basis3 α⟫_ℝ| ≤ ‖k‖ := by
    have := abs_real_inner_le_norm k (basis3 α)
    simpa [basis3] using this
  have hLi : 0 < L⁻¹ := inv_pos.mpr hL0
  have hLi1 : L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL
  have hL2 : (L⁻¹) ^ 2 ≤ L⁻¹ := by nlinarith
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg, norm_mul, Complex.norm_I, one_mul, norm_mul, norm_mul, Complex.norm_real,
    Complex.norm_real, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos hLi, norm_div, norm_one]
  have h1n := norm_nonneg (fderiv ℝ h0 s (basis3 α))
  have h2n := norm_nonneg (iteratedFDeriv ℝ 2 h0 s ![basis3 α, basis3 α])
  have hk0 := norm_nonneg k
  calc |⟪k, basis3 α⟫_ℝ| * (L⁻¹ * ‖fderiv ℝ h0 s (basis3 α)‖) +
        1 / ‖(2 : ℂ)‖ * (L⁻¹ ^ 2 * ‖iteratedFDeriv ℝ 2 h0 s ![basis3 α, basis3 α]‖)
      ≤ ‖k‖ * (L⁻¹ * ‖fderiv ℝ h0 s (basis3 α)‖) +
          1 * (L⁻¹ * ‖iteratedFDeriv ℝ 2 h0 s ![basis3 α, basis3 α]‖) := by
        gcongr
        · norm_num
    _ = L⁻¹ * (‖k‖ * ‖fderiv ℝ h0 s (basis3 α)‖ +
          ‖iteratedFDeriv ℝ 2 h0 s ![basis3 α, basis3 α]‖) := by
        ring

/-- The kinetic defect `(-½Δ - |k|²/2) g` of the packet. -/
noncomputable def kinDefect (k a : R3) (L : ℝ) (r : R3) : ℂ :=
  -(1 / 2 : ℂ) * (Δ (packet k a L)) r - ((‖k‖ ^ 2 / 2 : ℝ) : ℂ) * packet k a L r

lemma integrable_packetBound_affine_sq (k a : R3) {L : ℝ} (hL : 0 < L) :
    Integrable fun r => packetBound k (L⁻¹ • (r - a)) ^ 2 := by
  have ha : Continuous fun r : R3 => L⁻¹ • (r - a) := by fun_prop
  refine Continuous.integrable_of_hasCompactSupport (((continuous_packetBound k).comp ha).pow 2) ?_
  refine HasCompactSupport.intro (isCompact_closedBall a L) fun r hr => ?_
  rw [mem_closedBall, dist_eq_norm, not_le] at hr
  have : 1 < ‖L⁻¹ • (r - a)‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hL, inv_mul_eq_div, lt_div_iff₀ hL,
      one_mul]
    exact hr
  simp [packetBound_eq_zero k this]

/-- **The kinetic defect is `O(1/L)` in `L²`**. -/
lemma integral_kinDefect_le (k a : R3) {L : ℝ} (hL : 1 ≤ L) :
    ∫ r, ‖kinDefect k a L r‖ ^ 2 ≤ (L⁻¹) ^ 2 * ∫ s, packetBound k s ^ 2 := by
  have hL0 : 0 < L := by linarith
  have hpt : ∀ r, ‖kinDefect k a L r‖ ^ 2 ≤
      ((L ^ 3)⁻¹ * (L⁻¹) ^ 2) * packetBound k (L⁻¹ • (r - a)) ^ 2 := fun r => by
    have h := norm_kinDefect_le k a hL r
    have h0 : 0 ≤ ‖kinDefect k a L r‖ := norm_nonneg _
    have e : (L ^ (-(3 / 2 : ℝ))) ^ 2 = (L ^ 3)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le, ← Real.rpow_natCast, ← Real.rpow_neg hL0.le]
      norm_num
    calc ‖kinDefect k a L r‖ ^ 2 ≤ (L ^ (-(3 / 2 : ℝ)) * L⁻¹ * packetBound k (L⁻¹ • (r - a))) ^ 2 :=
          pow_le_pow_left₀ h0 h 2
      _ = _ := by rw [mul_pow, mul_pow, e]
  refine (integral_mono_of_nonneg (Eventually.of_forall fun r => by positivity)
    ((integrable_packetBound_affine_sq k a hL0).const_mul _) (Eventually.of_forall hpt)).trans
    (le_of_eq ?_)
  rw [integral_const_mul, integral_comp_affine (fun s => packetBound k s ^ 2) a hL0.le]
  field_simp

end Packet

/-! ### The Weyl vectors `Ψ(r, z) = g(r) Φ(z)` -/

section Weyl

variable {n : ℕ}

/-- `Ψ(x) = g(x₀) Φ(x_{≠0})` for a packet `g` of electron `0`. -/
noncomputable def weylFun (k a : R3) (L : ℝ) (Φ : Space (n * 3) → ℂ) (x : Space ((n + 1) * 3)) :
    ℂ :=
  packet k a L (pos 0 x) * Φ (restPos 0 x)

lemma weylFun_eq_comp (k a : R3) (L : ℝ) (Φ : Space (n * 3) → ℂ) :
    weylFun k a L Φ = (fun q : WithLp 2 (R3 × Space (n * 3)) =>
      packet k a L (WithLp.ofLp q).1 * Φ (WithLp.ofLp q).2) ∘ (splitEquiv 0).symm := by
  funext x; rfl

lemma contDiff_weylFun (k a : R3) (L : ℝ) {Φ : Space (n * 3) → ℂ}
    (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) : ContDiff ℝ (⊤ : ℕ∞) (weylFun k a L Φ) := by
  rw [weylFun_eq_comp]
  exact ((contDiff_packet k a L).comp (contDiff_fst.comp WithLp.contDiff_ofLp)).mul
    (hΦ.comp (contDiff_snd.comp WithLp.contDiff_ofLp)) |>.comp
    (splitEquiv 0).symm.toContinuousLinearEquiv.contDiff

lemma norm_le_pos_add_restPos (x : Space ((n + 1) * 3)) :
    ‖x‖ ≤ ‖pos 0 x‖ + ‖restPos 0 x‖ := by
  have h := norm_splitPos_sq 0 (pos 0 x) (restPos 0 x)
  rw [splitPos_pos_restPos] at h
  have := norm_nonneg (pos 0 x)
  have := norm_nonneg (restPos 0 x)
  nlinarith [norm_nonneg x]

lemma weylFun_ne_zero {k a : R3} {L : ℝ} (hL : 0 < L) {Φ : Space (n * 3) → ℂ} {rad : ℝ}
    (hρ : ∀ z, Φ z ≠ 0 → ‖z‖ ≤ rad) {x : Space ((n + 1) * 3)} (hx : weylFun k a L Φ x ≠ 0) :
    ‖pos 0 x - a‖ ≤ L ∧ ‖restPos 0 x‖ ≤ rad := by
  have h1 : packet k a L (pos 0 x) ≠ 0 := fun h => hx (by simp [weylFun, h])
  have h2 : Φ (restPos 0 x) ≠ 0 := fun h => hx (by simp [weylFun, h])
  exact ⟨packet_ne_zero hL h1, hρ _ h2⟩

lemma hasCompactSupport_weylFun (k a : R3) {L : ℝ} (hL : 0 < L) {Φ : Space (n * 3) → ℂ} {rad : ℝ}
    (hρ : ∀ z, Φ z ≠ 0 → ‖z‖ ≤ rad) : HasCompactSupport (weylFun k a L Φ) := by
  refine HasCompactSupport.intro (isCompact_closedBall 0 (‖a‖ + L + rad)) fun x hx => ?_
  by_contra h
  obtain ⟨h1, h2⟩ := weylFun_ne_zero hL hρ h
  apply hx
  rw [mem_closedBall, dist_zero_right]
  have := norm_le_pos_add_restPos x
  have := norm_le_norm_add_norm_sub' (pos 0 x) a
  linarith [norm_sub_rev (pos 0 x) a]

/-- **The Laplacian of the Weyl vector.** -/
lemma laplacian_weylFun (k a : R3) (L : ℝ) {Φ : Space (n * 3) → ℂ}
    (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) (x : Space ((n + 1) * 3)) :
    (Δ (weylFun k a L Φ)) x = (Δ (packet k a L)) (pos 0 x) * Φ (restPos 0 x) +
      packet k a L (pos 0 x) * (Δ Φ) (restPos 0 x) := by
  have hF : ContDiff ℝ 2 (fun q : WithLp 2 (R3 × Space (n * 3)) =>
      packet k a L (WithLp.ofLp q).1 * Φ (WithLp.ofLp q).2) :=
    (((contDiff_packet k a L).comp (contDiff_fst.comp WithLp.contDiff_ofLp)).mul
      (hΦ.comp (contDiff_snd.comp WithLp.contDiff_ofLp))).of_le (by simp)
  have h := laplacian_comp_symm_apply (splitEquiv 0) hF ((splitEquiv 0).symm x)
  rw [LinearIsometryEquiv.apply_symm_apply, ← weylFun_eq_comp] at h
  rw [h, laplacian_tensor ((contDiff_packet k a L).of_le (by simp)) (hΦ.of_le (by simp))]
  rfl

/-- Integrals of tensor products over the split coordinates. -/
lemma integral_tensor (f : R3 → ℝ) (g : Space (n * 3) → ℝ) :
    ∫ x, f (pos 0 x) * g (restPos 0 x) = (∫ r, f r) * ∫ z, g z := by
  rw [← (measurePreserving_splitPos 0).integral_comp (measurableEmbedding_splitPos 0)]
  simp only [pos_splitPos_self, restPos_splitPos]
  exact integral_prod_mul f g

lemma integrable_tensor {f : R3 → ℝ} {g : Space (n * 3) → ℝ} (hf : Integrable f)
    (hg : Integrable g) : Integrable fun x => f (pos 0 x) * g (restPos 0 x) := by
  refine ((measurePreserving_splitPos 0).integrable_comp_emb
    (measurableEmbedding_splitPos 0)).mp ?_
  have h := hf.mul_prod hg
  simp only [Function.comp_def, restPos_splitPos, pos_splitPos_self]
  exact h

end Weyl

/-! ### The defect of the Weyl vectors -/

section Defect

variable {K : ℕ} (R : Fin K → EuclideanSpace ℝ (Fin 3)) (Z : Fin K → ℝ) {n : ℕ}

/-- The `n`-electron eigenvalue defect `-½ΔΦ + V_n Φ - E_n Φ`. -/
noncomputable def eigDefect (Φ : Space (n * 3) → ℂ) (z : Space (n * 3)) : ℂ :=
  -(1 / 2 : ℂ) * (Δ Φ) z + ((molecule n R Z).potential z : ℂ) * Φ z - (molEnergy n R Z : ℂ) * Φ z

/-- **The defect of the Weyl vector** splits into the kinetic defect of the packet, the eigenvalue
defect of `Φ` and the cross potential. -/
lemma weyl_defect_eq (k a : R3) (L : ℝ) {Φ : Space (n * 3) → ℂ} (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ)
    (x : Space ((n + 1) * 3)) :
    -(1 / 2 : ℂ) * (Δ (weylFun k a L Φ)) x +
        ((molecule (n + 1) R Z).potential x : ℂ) * weylFun k a L Φ x -
        ((molEnergy n R Z + ‖k‖ ^ 2 / 2 : ℝ) : ℂ) * weylFun k a L Φ x =
      kinDefect k a L (pos 0 x) * Φ (restPos 0 x) +
        packet k a L (pos 0 x) * eigDefect R Z Φ (restPos 0 x) +
        ((nucOf R Z 0 x + repOf 0 x : ℝ) : ℂ) * weylFun k a L Φ x := by
  rw [laplacian_weylFun k a L hΦ, molecule_potential_split R Z 0 x]
  simp only [weylFun, kinDefect, eigDefect]
  push_cast
  ring

/-- **The cross potential is small on the support** of a far-away Weyl vector. -/
lemma abs_cross_le {k a : R3} {L rad D : ℝ} (hL : 0 < L) (hrad : 0 ≤ rad)
    {Φ : Space (n * 3) → ℂ} (hρ : ∀ z, Φ z ≠ 0 → ‖z‖ ≤ rad) (hD : 0 < D)
    (hDle : D ≤ ‖a‖ - L - (rad + ∑ k, ‖R k‖)) {x : Space ((n + 1) * 3)}
    (hx : weylFun k a L Φ x ≠ 0) :
    |nucOf R Z 0 x + repOf 0 x| ≤ (∑ k, |Z k| + n) / D := by
  obtain ⟨h1, h2⟩ := weylFun_ne_zero hL hρ hx
  have hR : ∀ k, ‖R k‖ ≤ ∑ k, ‖R k‖ := fun k =>
    Finset.single_le_sum (f := fun k => ‖R k‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ k)
  have hnuc : |nucOf R Z 0 x| ≤ ∑ k, |Z k| / D := by
    unfold nucOf
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    have hd : D ≤ ‖pos 0 x - R k‖ := by
      have := norm_sub_le_norm_sub_add_norm_sub a (pos 0 x) (R k)
      have := norm_le_norm_add_norm_sub' a (R k)
      have := hR k
      linarith [norm_sub_rev a (pos 0 x)]
    rw [abs_div, abs_neg, abs_of_pos (hD.trans_le hd)]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hD hd
  have hrep : |repOf 0 x| ≤ ∑ _j : Fin n, 1 / D := by
    rw [abs_of_nonneg (repOf_nonneg 0 x)]
    unfold repOf
    refine Finset.sum_le_sum fun j _ => ?_
    have hj : ‖pos ((0 : Fin (n + 1)).succAbove j) x‖ ≤ rad := by
      rw [← pos_restPos]; exact (norm_pos_le j _).trans h2
    have hd : D ≤ ‖pos 0 x - pos ((0 : Fin (n + 1)).succAbove j) x‖ := by
      have := norm_sub_le_norm_sub_add_norm_sub a (pos 0 x) (pos ((0 : Fin (n + 1)).succAbove j) x)
      have := norm_le_norm_add_norm_sub' a (pos ((0 : Fin (n + 1)).succAbove j) x)
      have := Finset.sum_nonneg (fun k (_ : k ∈ Finset.univ) => norm_nonneg (R k))
      linarith [norm_sub_rev a (pos 0 x)]
    exact div_le_div_of_nonneg_left zero_le_one hD hd
  calc |nucOf R Z 0 x + repOf 0 x| ≤ |nucOf R Z 0 x| + |repOf 0 x| := abs_add_le _ _
    _ ≤ ∑ k, |Z k| / D + ∑ _j : Fin n, 1 / D := add_le_add hnuc hrep
    _ = (∑ k, |Z k| + n) / D := by
        rw [← Finset.sum_div, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_one_div, add_div]

lemma continuous_laplacian_R3 {f : R3 → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) : Continuous (Δ f) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  exact continuous_finsetSum _ fun i _ =>
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => R3) ℂ _).continuous.comp
      (hf.continuous_iteratedFDeriv (m := 2) (by simp))

lemma integrable_kinDefect_sq (k a : R3) {L : ℝ} (hL : 1 ≤ L) :
    Integrable fun r => ‖kinDefect k a L r‖ ^ 2 := by
  have hL0 : 0 < L := by linarith
  have hc : Continuous (kinDefect k a L) := by
    unfold kinDefect
    exact (continuous_const.mul (continuous_laplacian_R3 (contDiff_packet k a L))).sub
      (continuous_const.mul (contDiff_packet k a L).continuous)
  refine ((integrable_packetBound_affine_sq k a hL0).const_mul ((L ^ 3)⁻¹ * (L⁻¹) ^ 2)).mono'
    (hc.norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun r => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have h := norm_kinDefect_le k a hL r
  have e : (L ^ (-(3 / 2 : ℝ))) ^ 2 = (L ^ 3)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le, ← Real.rpow_natCast, ← Real.rpow_neg hL0.le]
    norm_num
  calc ‖kinDefect k a L r‖ ^ 2 ≤ (L ^ (-(3 / 2 : ℝ)) * L⁻¹ * packetBound k (L⁻¹ • (r - a))) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = _ := by rw [mul_pow, mul_pow, e]

lemma integrable_packet_sq (k a : R3) {L : ℝ} (hL : 0 < L) :
    Integrable fun r => ‖packet k a L r‖ ^ 2 := by
  refine Continuous.integrable_of_hasCompactSupport ((contDiff_packet k a L).continuous.norm.pow 2)
    (HasCompactSupport.intro (isCompact_closedBall a L) fun r hr => ?_)
  rw [mem_closedBall, dist_eq_norm, not_le] at hr
  by_contra h
  have := packet_ne_zero (k := k) (a := a) (r := r) hL (fun h0 => h (by rw [h0]; simp))
  linarith

lemma sq_add₃_le (a b c : ℝ) : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]

/-- **The `L²` defect of the Weyl vector.** -/
lemma integral_weyl_defect_le (k a : R3) {L rad D : ℝ} (hL : 1 ≤ L) (hrad : 0 ≤ rad)
    {Φ : 𝓢(Space (n * 3), ℂ)} (hρ : ∀ z, Φ z ≠ 0 → ‖z‖ ≤ rad) (hΦ1 : ∫ z, ‖Φ z‖ ^ 2 = 1)
    (hΦe : Integrable fun z => ‖eigDefect R Z (⇑Φ) z‖ ^ 2) (hD : 0 < D)
    (hDle : D ≤ ‖a‖ - L - (rad + ∑ k, ‖R k‖)) :
    ∫ x, ‖-(1 / 2 : ℂ) * (Δ (weylFun k a L ⇑Φ)) x +
        ((molecule (n + 1) R Z).potential x : ℂ) * weylFun k a L ⇑Φ x -
        ((molEnergy n R Z + ‖k‖ ^ 2 / 2 : ℝ) : ℂ) * weylFun k a L ⇑Φ x‖ ^ 2 ≤
      3 * ((∫ r, ‖kinDefect k a L r‖ ^ 2) + (∫ z, ‖eigDefect R Z (⇑Φ) z‖ ^ 2) +
        ((∑ k, |Z k| + n) / D) ^ 2) := by
  have hL0 : 0 < L := by linarith
  set S := (∑ k, |Z k| + n) / D
  have hS : 0 ≤ S := by positivity
  have hΦs := integrable_norm_sq_schwartz Φ
  obtain ⟨g, hg⟩ : ∃ g : Space ((n + 1) * 3) → ℝ, g = fun x =>
      3 * (‖kinDefect k a L (pos 0 x)‖ ^ 2 * ‖Φ (restPos 0 x)‖ ^ 2 +
        ‖packet k a L (pos 0 x)‖ ^ 2 * ‖eigDefect R Z (⇑Φ) (restPos 0 x)‖ ^ 2 +
        S ^ 2 * (‖packet k a L (pos 0 x)‖ ^ 2 * ‖Φ (restPos 0 x)‖ ^ 2)) := ⟨_, rfl⟩
  have hA : Integrable fun x : Space ((n + 1) * 3) =>
      ‖kinDefect k a L (pos 0 x)‖ ^ 2 * ‖Φ (restPos 0 x)‖ ^ 2 :=
    integrable_tensor (f := fun r => ‖kinDefect k a L r‖ ^ 2) (g := fun z => ‖Φ z‖ ^ 2)
      (integrable_kinDefect_sq k a hL) hΦs
  have hB : Integrable fun x : Space ((n + 1) * 3) =>
      ‖packet k a L (pos 0 x)‖ ^ 2 * ‖eigDefect R Z (⇑Φ) (restPos 0 x)‖ ^ 2 :=
    integrable_tensor (f := fun r => ‖packet k a L r‖ ^ 2)
      (g := fun z => ‖eigDefect R Z (⇑Φ) z‖ ^ 2) (integrable_packet_sq k a hL0) hΦe
  have hC : Integrable fun x : Space ((n + 1) * 3) =>
      S ^ 2 * (‖packet k a L (pos 0 x)‖ ^ 2 * ‖Φ (restPos 0 x)‖ ^ 2) :=
    (integrable_tensor (f := fun r => ‖packet k a L r‖ ^ 2) (g := fun z => ‖Φ z‖ ^ 2)
      (integrable_packet_sq k a hL0) hΦs).const_mul _
  have hAB : Integrable fun x : Space ((n + 1) * 3) =>
      ‖kinDefect k a L (pos 0 x)‖ ^ 2 * ‖Φ (restPos 0 x)‖ ^ 2 +
        ‖packet k a L (pos 0 x)‖ ^ 2 * ‖eigDefect R Z (⇑Φ) (restPos 0 x)‖ ^ 2 := hA.add hB
  have hgi : Integrable g := by rw [hg]; exact (hAB.add hC).const_mul 3
  have hpt : ∀ x, ‖-(1 / 2 : ℂ) * (Δ (weylFun k a L ⇑Φ)) x +
      ((molecule (n + 1) R Z).potential x : ℂ) * weylFun k a L ⇑Φ x -
      ((molEnergy n R Z + ‖k‖ ^ 2 / 2 : ℝ) : ℂ) * weylFun k a L ⇑Φ x‖ ^ 2 ≤ g x := fun x => by
    rw [weyl_defect_eq R Z k a L (Φ.smooth ⊤) x]
    have hC : ‖((nucOf R Z 0 x + repOf 0 x : ℝ) : ℂ) * weylFun k a L ⇑Φ x‖ ≤
        S * (‖packet k a L (pos 0 x)‖ * ‖Φ (restPos 0 x)‖) := by
      by_cases h0 : weylFun k a L ⇑Φ x = 0
      · rw [h0, mul_zero, norm_zero]; positivity
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, weylFun, norm_mul]
      exact mul_le_mul_of_nonneg_right (abs_cross_le R Z hL0 hrad hρ hD hDle h0) (by positivity)
    have h3 := norm_add₃_le (a := kinDefect k a L (pos 0 x) * Φ (restPos 0 x))
      (b := packet k a L (pos 0 x) * eigDefect R Z (⇑Φ) (restPos 0 x))
      (c := ((nucOf R Z 0 x + repOf 0 x : ℝ) : ℂ) * weylFun k a L ⇑Φ x)
    rw [norm_mul, norm_mul] at h3
    have hsq := sq_add₃_le (‖kinDefect k a L (pos 0 x)‖ * ‖Φ (restPos 0 x)‖)
      (‖packet k a L (pos 0 x)‖ * ‖eigDefect R Z (⇑Φ) (restPos 0 x)‖)
      (S * (‖packet k a L (pos 0 x)‖ * ‖Φ (restPos 0 x)‖))
    have h0 := norm_nonneg (kinDefect k a L (pos 0 x) * Φ (restPos 0 x) +
      packet k a L (pos 0 x) * eigDefect R Z (⇑Φ) (restPos 0 x) +
      ((nucOf R Z 0 x + repOf 0 x : ℝ) : ℂ) * weylFun k a L ⇑Φ x)
    have hC0 := norm_nonneg (((nucOf R Z 0 x + repOf 0 x : ℝ) : ℂ) * weylFun k a L ⇑Φ x)
    have hle : ‖kinDefect k a L (pos 0 x) * Φ (restPos 0 x) +
        packet k a L (pos 0 x) * eigDefect R Z (⇑Φ) (restPos 0 x) +
        ((nucOf R Z 0 x + repOf 0 x : ℝ) : ℂ) * weylFun k a L ⇑Φ x‖ ≤
        ‖kinDefect k a L (pos 0 x)‖ * ‖Φ (restPos 0 x)‖ +
          ‖packet k a L (pos 0 x)‖ * ‖eigDefect R Z (⇑Φ) (restPos 0 x)‖ +
          S * (‖packet k a L (pos 0 x)‖ * ‖Φ (restPos 0 x)‖) := by linarith
    calc _ ≤ (‖kinDefect k a L (pos 0 x)‖ * ‖Φ (restPos 0 x)‖ +
          ‖packet k a L (pos 0 x)‖ * ‖eigDefect R Z (⇑Φ) (restPos 0 x)‖ +
          S * (‖packet k a L (pos 0 x)‖ * ‖Φ (restPos 0 x)‖)) ^ 2 := pow_le_pow_left₀ h0 hle 2
      _ ≤ _ := hsq
      _ = g x := by rw [hg]; ring
  refine (integral_mono_of_nonneg (Eventually.of_forall fun x => by positivity) hgi
    (Eventually.of_forall hpt)).trans (le_of_eq ?_)
  have e1 := integral_tensor (n := n) (fun r => ‖kinDefect k a L r‖ ^ 2) (fun z => ‖Φ z‖ ^ 2)
  have e2 := integral_tensor (n := n) (fun r => ‖packet k a L r‖ ^ 2)
    (fun z => ‖eigDefect R Z (⇑Φ) z‖ ^ 2)
  have eT := integral_tensor (n := n) (fun r => ‖packet k a L r‖ ^ 2) (fun z => ‖Φ z‖ ^ 2)
  rw [hg, integral_const_mul, integral_add hAB hC, integral_add hA hB, integral_const_mul, e1, e2,
    eT,
    integral_norm_packet_sq k a hL0, hΦ1]
  ring

end Defect

/-! ### The upper HVZ inclusion -/

section Main

variable {K : ℕ} (R : Fin K → EuclideanSpace ℝ (Fin 3)) (Z : Fin K → ℝ)

/-- **One Weyl vector.** For `λ ≥ E_n` and every `m` there is a normalised Schwartz `Ψ` of `n + 1`
electrons with `‖(H - λ) Ψ‖ ≤ 3/(m + 1)`, supported in `‖x‖ > m`. -/
theorem exists_weyl_vector (n : ℕ) {lam : ℝ} (hlam : molEnergy n R Z ≤ lam) (m : ℕ) :
    ∃ Ψ : 𝓢(Space ((n + 1) * 3), ℂ), ∫ x, ‖Ψ x‖ ^ 2 = 1 ∧
      ‖(molecule (n + 1) R Z).hamiltonianOperator ((molecule (n + 1) R Z).schwartzDom _
        (molecule_potential R Z (n + 1)) Ψ) - (lam : ℂ) • schwartzIncl volume Ψ‖ ≤
        3 / ((m : ℝ) + 1) ∧ ∀ x, Ψ x ≠ 0 → (m : ℝ) < ‖x‖ := by
  set E := molEnergy n R Z
  set Q := molecule (n + 1) R Z
  have hQ := molecule_potential R Z (n + 1)
  have hm := molecule_m R Z (n + 1)
  -- the momentum
  set κ := lam - E
  have hκ : 0 ≤ κ := by simp only [κ]; linarith
  set k : R3 := Real.sqrt (2 * κ) • basis3 0
  have hk : ‖k‖ ^ 2 / 2 = κ := by
    have h1 : ‖basis3 0‖ = 1 := (basis3).orthonormal.1 0
    rw [norm_smul, h1, mul_one, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (by positivity)]
    ring
  have hlamE : lam = E + ‖k‖ ^ 2 / 2 := by rw [hk]; simp only [κ]; ring
  -- the bound state of `n` electrons
  set δ : ℝ := 1 / ((m : ℝ) + 1)
  have hδ : 0 < δ := by positivity
  obtain ⟨Φ, hΦc, hΦ1, hΦei, hΦe⟩ := exists_compact_approx_eigen R Z n hδ
  obtain ⟨rad0, hrad0⟩ := hΦc.isCompact.isBounded.subset_closedBall 0
  set rad := max rad0 0
  have hrad : 0 ≤ rad := le_max_right _ _
  have hρ : ∀ z, Φ z ≠ 0 → ‖z‖ ≤ rad := fun z hz => by
    have := hrad0 (subset_tsupport _ hz)
    rw [mem_closedBall, dist_zero_right] at this
    exact this.trans (le_max_left _ _)
  -- the scale `L`
  set C := ∫ s, packetBound k s ^ 2
  set M := rad + ∑ k, ‖R k‖
  set B := (∑ k, |Z k| + n) / δ + M + m + 1
  have hC : Tendsto (fun L : ℝ => (L⁻¹) ^ 2 * C) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.pow 2).mul_const C
  obtain ⟨L, hL1, hLC, hLB, hL2⟩ := ((eventually_ge_atTop 1).and
    (((tendsto_order.1 hC).2 (δ ^ 2) (by positivity)).and
      ((eventually_ge_atTop (B + 1)).and (eventually_ge_atTop 2)))).exists
  have hL0 : 0 < L := by linarith
  have hLL : B ≤ L ^ 2 - L := by nlinarith
  set a : R3 := (L ^ 2) • basis3 0
  have ha : ‖a‖ = L ^ 2 := by
    have h1 : ‖basis3 0‖ = 1 := (basis3).orthonormal.1 0
    rw [norm_smul, h1, mul_one, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  set D := L ^ 2 - L - M
  have hnum : 0 ≤ ∑ k, |Z k| + n := by positivity
  have hD : (∑ k, |Z k| + n) / δ + m + 1 ≤ D := by simp only [D, B] at hLL ⊢; linarith
  have hD0 : 0 < D := by
    have : 0 ≤ (∑ k, |Z k| + n) / δ := by positivity
    linarith
  have hDle : D ≤ ‖a‖ - L - (rad + ∑ k, ‖R k‖) := by rw [ha]
  have hS : (∑ k, |Z k| + n) / D ≤ δ := by
    rw [div_le_iff₀ hD0]
    have h1 : (∑ k, |Z k| + n) / δ * δ = ∑ k, |Z k| + n := div_mul_cancel₀ _ hδ.ne'
    have h2 : (∑ k, |Z k| + n) / δ ≤ D := by linarith
    nlinarith
  -- the Weyl vector
  have hcs := hasCompactSupport_weylFun k a hL0 hρ
  have hsm := contDiff_weylFun k a L (Φ.smooth ⊤)
  set Ψ : 𝓢(Space ((n + 1) * 3), ℂ) := hcs.toSchwartzMap hsm
  have hΨ : ∀ x, Ψ x = weylFun k a L (⇑Φ) x := fun x => rfl
  refine ⟨Ψ, ?_, ?_, ?_⟩
  · simp_rw [hΨ, weylFun, norm_mul, mul_pow]
    rw [integral_tensor (fun r => ‖packet k a L r‖ ^ 2) (fun z => ‖Φ z‖ ^ 2),
      integral_norm_packet_sq k a hL0, hΦ1, one_mul]
  · have hae : (⇑(Q.hamiltonianOperator (Q.schwartzDom _ hQ Ψ) - (lam : ℂ) • schwartzIncl volume Ψ)
        : Space ((n + 1) * 3) → ℂ) =ᵐ[volume] fun x =>
        -(1 / 2 : ℂ) * (Δ (weylFun k a L ⇑Φ)) x +
          ((molecule (n + 1) R Z).potential x : ℂ) * weylFun k a L ⇑Φ x -
          ((molEnergy n R Z + ‖k‖ ^ 2 / 2 : ℝ) : ℂ) * weylFun k a L ⇑Φ x := by
      filter_upwards [Lp.coeFn_sub (Q.hamiltonianOperator (Q.schwartzDom _ hQ Ψ))
        ((lam : ℂ) • schwartzIncl volume Ψ), Lp.coeFn_smul (lam : ℂ) (schwartzIncl volume Ψ),
        Q.hamiltonian_schwartz_ae _ hm hQ Ψ, schwartzIncl_coe_ae Ψ] with x h1 h2 h3 h4
      rw [h1, Pi.sub_apply, h2, Pi.smul_apply, h3, h4, smul_eq_mul, ← hlamE]
      rfl
    have hsq : ‖Q.hamiltonianOperator (Q.schwartzDom _ hQ Ψ) -
        (lam : ℂ) • schwartzIncl volume Ψ‖ ^ 2 ≤ (3 * δ) ^ 2 := by
      rw [norm_sq_eq_integral,
        integral_congr_ae (hae.mono fun x hx => by simp only at hx; rw [hx])]
      refine (integral_weyl_defect_le R Z k a hL1 hrad hρ hΦ1 hΦei hD0 hDle).trans ?_
      have h1 := (integral_kinDefect_le k a hL1).trans hLC.le
      have h2 : ((∑ k, |Z k| + n) / D) ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (by positivity) hS 2
      have h4 : ∫ z, ‖eigDefect R Z (⇑Φ) z‖ ^ 2 ≤ δ ^ 2 := hΦe
      have h5 : (3 * δ) ^ 2 = 9 * δ ^ 2 := by ring
      rw [h5]
      linarith
    have h3 : 3 * δ = 3 / ((m : ℝ) + 1) := by simp only [δ]; ring
    rw [← h3]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq
  · intro x hx
    obtain ⟨h1, -⟩ := weylFun_ne_zero hL0 hρ hx
    have h2 := norm_pos_le (0 : Fin (n + 1)) x
    have h3 := norm_le_norm_add_norm_sub' a (pos 0 x)
    rw [ha, norm_sub_rev] at h3
    have : (m : ℝ) + 1 ≤ B := by
      have : 0 ≤ (∑ k, |Z k| + n) / δ := by positivity
      simp only [B, M]
      linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => norm_nonneg (R k)]
    linarith

/-- **F2: the upper HVZ inclusion.** For the molecule with `n + 1` electrons, every `λ ≥ E_n` is
in the essential spectrum of the Hamiltonian. -/
theorem hvz_upper (n : ℕ) {lam : ℝ} (hlam : molEnergy n R Z ≤ lam) :
    lam ∈ PhyslibAlpha.ProbabilisticTheory.QuantumMechanics.Essential.essSpectrum
      (isSelfAdjoint_molecule R Z (n + 1)) := by
  have hQ := molecule_potential R Z (n + 1)
  choose Ψ hΨ1 hΨe hΨs using exists_weyl_vector R Z n hlam
  have hmem : ∀ m, schwartzIncl volume (Ψ m) ∈
      (molecule (n + 1) R Z).hamiltonianOperator.closure.domain := fun m =>
    (LinearPMap.le_closure _).1 ((molecule (n + 1) R Z).mem_hamiltonian_domain_schwartz _ hQ (Ψ m))
  have hnorm : ∀ m, ‖schwartzIncl volume (Ψ m)‖ = 1 := fun m => by
    have := norm_schwartzIncl_sq (Ψ m)
    rw [hΨ1] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp this
  refine PhyslibAlpha.ProbabilisticTheory.QuantumMechanics.Essential.mem_essSpectrum_of_seq _ lam
    (fun m => schwartzIncl volume (Ψ m)) hmem ?_ ?_ ?_
  · simp_rw [hnorm]; exact tendsto_const_nhds
  · refine tendsto_inner_of_schwartz (C := 1) (fun m => (hnorm m).le) fun η => ?_
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨η', hη'c, hη'U⟩ := (SchwartzMap.dense_hasCompactSupport (E := Space ((n + 1) * 3))
      (F := ℂ)).exists_mem_open (isOpen_ball.preimage (schwartzIncl volume).continuous)
      ⟨η, (mem_ball_self hε : schwartzIncl volume η ∈ ball (schwartzIncl volume η) ε)⟩
    have hη'U' : ‖schwartzIncl volume η' - schwartzIncl volume η‖ < ε := by
      have : dist (schwartzIncl volume η') (schwartzIncl volume η) < ε := hη'U
      rwa [dist_eq_norm] at this
    obtain ⟨R0, hR0⟩ := hη'c.isCompact.isBounded.subset_closedBall 0
    refine ⟨⌈R0⌉₊, fun m hm => ?_⟩
    have hzero : ⟪schwartzIncl volume η', schwartzIncl volume (Ψ m)⟫_ℂ = 0 := by
      rw [inner_schwartzIncl_eq_integral]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [schwartzIncl_coe_ae (Ψ m)] with x hx
      rw [hx]
      by_cases h0 : Ψ m x = 0
      · simp [h0]
      have hx1 := hΨs m x h0
      have hx2 : η' x = 0 := by
        refine image_eq_zero_of_notMem_tsupport fun h => ?_
        have := hR0 h
        rw [mem_closedBall, dist_zero_right] at this
        have : (⌈R0⌉₊ : ℝ) ≤ m := by exact_mod_cast hm
        linarith [Nat.le_ceil R0]
      simp [hx2]
    have e : ⟪schwartzIncl volume η, schwartzIncl volume (Ψ m)⟫_ℂ =
        ⟪schwartzIncl volume η - schwartzIncl volume η', schwartzIncl volume (Ψ m)⟫_ℂ := by
      rw [inner_sub_left, hzero, sub_zero]
    rw [dist_zero_right, e]
    refine (norm_inner_le_norm _ _).trans_lt ?_
    rw [hnorm, mul_one, norm_sub_rev]
    exact hη'U'
  · have hcl : ∀ m, (molecule (n + 1) R Z).hamiltonianOperator.closure
        ⟨schwartzIncl volume (Ψ m), hmem m⟩ = (molecule (n + 1) R Z).hamiltonianOperator
          ((molecule (n + 1) R Z).schwartzDom _ hQ (Ψ m)) := fun m =>
      ((LinearPMap.le_closure _).2 rfl).symm
    simp_rw [hcl]
    refine squeeze_zero (fun m => norm_nonneg _) (fun m => hΨe m) ?_
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul (3 : ℝ)
    rw [mul_zero] at h
    refine h.congr fun m => ?_
    ring

end Main

end QuantumMechanics.SpaceDQuantumSystem
