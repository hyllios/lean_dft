/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.Schrodinger.HVZ.Ess
import ForMathlib.Analysis.RadialLaplacian
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport

/-!
# Compact approximate eigenvectors and escaping electron wave packets

The Weyl construction combines an approximate eigenvector of the remaining molecule with a
translated, dilated wave packet for the escaping electron.

## Main results

* `exists_compact_approx_eigen` supplies compactly supported approximants.
* `integral_norm_packet_sq` and `laplacian_packet` give the packet norm and kinetic term.
-/

open QM.Schrodinger.Kato QuantumMechanics QuantumMechanics.SpaceDQuantumSystem

namespace QM.Schrodinger.HVZ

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
lemma _root_.QuantumMechanics.SpaceDQuantumSystem.hamiltonian_schwartz_ae (hm : Q.m = (ℏ : ℝ) ^ 2) (hQ : Q.potential = coulombSum T)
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
lemma _root_.QuantumMechanics.SpaceDQuantumSystem.norm_hamiltonian_schwartz_le (hQ : Q.potential = coulombSum T) (f : 𝓢(Space d, ℂ)) :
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

lemma _root_.QuantumMechanics.SpaceDQuantumSystem.schwartzDom_sub (hQ : Q.potential = coulombSum T) (f g : 𝓢(Space d, ℂ)) :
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

end QM.Schrodinger.HVZ
