/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.Schrodinger.Kato.Regularity
import ForMathlib.Analysis.LocalCompact
import QM.Schrodinger.Molecular

/-!
# Local compactness in the domain of the kinetic energy (H4)

Stage H4 of `docs/proposals/hvz-ground-state-2026-12.md`, in weakly-null form. In atomic units let
`ψ_n ∈ D(T) = H²` be bounded in the graph norm of the kinetic energy `T` and weakly null. Then
`1_B ψ_n → 0` in `L²` for every measurable `B` of finite measure.

The proof writes `ψ = G_λ ⋆ (T + λ) ψ` with the Bessel kernel `G_λ ∈ L¹` (weak solutions of
`(-½Δ + λ) ψ = f` are Bessel potentials, `ForMathlib.ae_eq_besselConv_of_weak`). The sources
`(T + λ) ψ_n` are bounded and weakly null, and `ForMathlib.tendsto_eLpNorm_indicator_convolution`
applies.

## Main results

* `integral_besselOp_eq_of_mem_kineticSA`: `ψ ∈ D(T)` solves `(-½Δ + λ) ψ = (T + λ) ψ` weakly.
* `tendsto_eLpNorm_indicator_of_weaklyNull`: **local compactness** (H4).
* `LinearPMap.closure_norm_le_of_relBound`: the graph-norm bound
  `(1 - a) ‖Āx‖ ≤ ‖(A + B)‾ x‖ + b ‖x‖` on the domain of the closure.
* `mem_kineticSA_domain_of_coulombSum`, `mem_kineticSA_domain_of_molecular`: for a Coulomb-sum or
  molecular Hamiltonian, `D(H̄) ⊆ D(T)` with `‖T ψ‖ ≤ 2 ‖H̄ ψ‖ + κ² ‖ψ‖`.
* `tendsto_eLpNorm_indicator_of_weaklyNull_molecular`: H4 for sequences in `D(H̄)`.
-/

open QM.Schrodinger.Kato QuantumMechanics QuantumMechanics.SpaceDQuantumSystem

namespace LinearPMap

open Filter Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A B : H →ₗ.[ℂ] H}

/-- **The relative bound passes to the closure.** If `D(A) ⊆ D(B)`, `‖B x‖ ≤ a ‖A x‖ + b ‖x‖` on
`D(A)` with `a < 1`, and `A`, `A + B` are closable, then every `x ∈ D((A + B)‾)` lies in `D(Ā)` and
`(1 - a) ‖Ā x‖ ≤ ‖(A + B)‾ x‖ + b ‖x‖`. -/
theorem closure_norm_le_of_relBound (hdom : A.domain ≤ B.domain) {a b : ℝ}
    (hbound : ∀ x : A.domain, ‖B ⟨x, hdom x.2⟩‖ ≤ a * ‖A x‖ + b * ‖(x : H)‖) (ha1 : a < 1)
    (hb : 0 ≤ b) (hAcl : A.IsClosable) (hABcl : (A + B).IsClosable) {x : H}
    (hx : x ∈ (A + B).closure.domain) :
    ∃ hxA : x ∈ A.closure.domain,
      (1 - a) * ‖A.closure ⟨x, hxA⟩‖ ≤ ‖(A + B).closure ⟨x, hx⟩‖ + b * ‖x‖ := by
  have hg : (x, (A + B).closure ⟨x, hx⟩) ∈ (A + B).closure.graph :=
    (mem_graph_iff _).mpr ⟨⟨x, hx⟩, rfl, rfl⟩
  obtain ⟨u, hu, hHu⟩ := (mem_graph_closure_iff hABcl).mp hg
  set v : ℕ → A.domain := fun n => ⟨u n, (u n).2.1⟩
  have hv : ∀ n, inclAdd hdom (v n) = u n := fun n => rfl
  have hvx : Tendsto (fun n => (v n : H)) atTop (𝓝 x) := hu
  have hHv : Tendsto (fun n => (A + B) (inclAdd hdom (v n))) atTop
      (𝓝 ((A + B).closure ⟨x, hx⟩)) := by simpa only [hv] using hHu
  obtain ⟨y, hy⟩ := tendsto_of_add_of_relBound hdom hbound ha1 hb v hvx hHv
  obtain ⟨hxA, hAx⟩ := closure_apply_of_mem_graph
    ((mem_graph_closure_iff hAcl).mpr ⟨v, hvx, hy⟩)
  refine ⟨hxA, ?_⟩
  rw [hAx]
  refine le_of_tendsto_of_tendsto' ((hy.norm).const_mul (1 - a))
    ((hHv.norm).add (hvx.norm.const_mul b)) fun n => ?_
  exact norm_le_of_relBound hdom hbound (v n)

end LinearPMap

namespace QM.Schrodinger.HVZ

open MeasureTheory Filter Topology SchwartzMap SpaceDHilbertSpace Complex Constants
open scoped InnerProductSpace ComplexConjugate

variable {d : ℕ} (Q : SpaceDQuantumSystem d)

lemma inner_eq_integral_conj_mul (g h : SpaceDHilbertSpace d) :
    ⟪g, h⟫_ℂ = ∫ x, conj (g x) * h x := by
  rw [MeasureTheory.L2.inner_def]
  simp only [RCLike.inner_apply, mul_comm]

lemma inner_schwartzIncl_eq_integral (η : 𝓢(Space d, ℂ)) (h : SpaceDHilbertSpace d) :
    ⟪schwartzIncl volume η, h⟫_ℂ = ∫ x, conj (η x) * h x := by
  rw [inner_eq_integral_conj_mul]
  refine integral_congr_ae ?_
  filter_upwards [schwartzIncl_coe_ae η] with x hx
  rw [hx]

/-- **`H²` functions are weak solutions**: for `ψ ∈ D(T)` (atomic units) and Schwartz `η`,
`∫ conj((-½Δ + λ) η) ψ = ∫ conj η · (T + λ) ψ`. -/
theorem _root_.QuantumMechanics.SpaceDQuantumSystem.integral_besselOp_eq_of_mem_kineticSA (hm : Q.m = (ℏ : ℝ) ^ 2)
    {ψ : SpaceDHilbertSpace d} (hψ : ψ ∈ Q.kineticSA.domain) (lam : ℝ) (η : 𝓢(Space d, ℂ)) :
    ∫ x, conj (ForMathlib.besselOp lam η x) * ψ x =
      ∫ x, conj (η x) * (Q.kineticSA ⟨ψ, hψ⟩ + (lam : ℂ) • ψ) x := by
  rw [← inner_schwartzIncl_eq_integral, ← inner_schwartzIncl_eq_integral,
    Q.besselOp_eq_kineticCLM hm, map_add, map_smul, ← Q.kineticSA_schwartz, inner_add_left,
    inner_add_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  congr 1
  exact LinearPMap.IsSelfAdjoint.isSymmetric Q.kineticSA_isSelfAdjoint
    ⟨_, Q.mem_kineticSA_domain_schwartz η⟩ ⟨ψ, hψ⟩

lemma eLpNorm_eq_ofReal_norm (f : SpaceDHilbertSpace d) :
    eLpNorm (f : Space d → ℂ) 2 = ENNReal.ofReal ‖f‖ := by
  rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top f)]

/-- A bounded sequence that is weakly null against Schwartz functions is weakly null. -/
lemma tendsto_inner_of_schwartz {f : ℕ → SpaceDHilbertSpace d} {C : ℝ} (hC : ∀ n, ‖f n‖ ≤ C)
    (hS : ∀ η : 𝓢(Space d, ℂ), Tendsto (fun n => ⟪schwartzIncl volume η, f n⟫_ℂ) atTop (𝓝 0))
    (g : SpaceDHilbertSpace d) : Tendsto (fun n => ⟪g, f n⟫_ℂ) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  obtain ⟨s, hgs, ⟨η, rfl⟩⟩ := Metric.dense_iff.mp (SchwartzSubmodule.dense d volume) g
    (ε / (2 * (C + 1))) (by positivity)
  rw [Metric.mem_ball] at hgs
  filter_upwards [Metric.tendsto_nhds.mp (hS η) (ε / 2) (by positivity)] with n hn
  rw [dist_zero_right] at hn ⊢
  have hsplit : ⟪g, f n⟫_ℂ = ⟪g - schwartzIncl volume η, f n⟫_ℂ + ⟪schwartzIncl volume η, f n⟫_ℂ :=
    by rw [inner_sub_left, sub_add_cancel]
  rw [hsplit]
  refine (norm_add_le _ _).trans_lt ?_
  have h1 : ‖⟪g - schwartzIncl volume η, f n⟫_ℂ‖ ≤ ε / (2 * (C + 1)) * C := by
    refine (norm_inner_le_norm _ _).trans (mul_le_mul ?_ (hC n) (norm_nonneg _) (by positivity))
    rw [← dist_eq_norm, dist_comm]; exact hgs.le
  have h2 : ε / (2 * (C + 1)) * C < ε / 2 := by
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) two_pos]
    nlinarith
  linarith

/-- **Local compactness in `H²`** (H4, weakly-null form). In atomic units, if `ψ_n ∈ D(T)` are
bounded in the graph norm of `T` and weakly null, then `‖1_B ψ_n‖₂ → 0` for every measurable `B`
of finite measure. -/
theorem _root_.QuantumMechanics.SpaceDQuantumSystem.tendsto_eLpNorm_indicator_of_weaklyNull (hm : Q.m = (ℏ : ℝ) ^ 2)
    {ψ : ℕ → SpaceDHilbertSpace d} (hψ : ∀ n, ψ n ∈ Q.kineticSA.domain) {C : ℝ}
    (hC : ∀ n, ‖ψ n‖ ≤ C ∧ ‖Q.kineticSA ⟨ψ n, hψ n⟩‖ ≤ C)
    (hweak : ∀ g : SpaceDHilbertSpace d, Tendsto (fun n => ⟪g, ψ n⟫_ℂ) atTop (𝓝 0))
    {B : Set (Space d)} (hB : MeasurableSet B) (hBf : volume B ≠ ⊤) :
    Tendsto (fun n => eLpNorm (B.indicator (ψ n : Space d → ℂ)) 2) atTop (𝓝 0) := by
  set f : ℕ → SpaceDHilbertSpace d := fun n => Q.kineticSA ⟨ψ n, hψ n⟩ + ((1 : ℝ) : ℂ) • ψ n
  have hfC : ∀ n, ‖f n‖ ≤ 2 * C := fun n => by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Complex.ofReal_one, norm_one, one_mul]
    linarith [(hC n).1, (hC n).2]
  -- the sources are weakly null
  have hfS : ∀ η : 𝓢(Space d, ℂ), Tendsto (fun n => ⟪schwartzIncl volume η, f n⟫_ℂ) atTop
      (𝓝 0) := fun η => by
    refine (hweak (schwartzIncl volume (ForMathlib.besselOp 1 η))).congr fun n => ?_
    rw [inner_schwartzIncl_eq_integral, inner_schwartzIncl_eq_integral,
      Q.integral_besselOp_eq_of_mem_kineticSA hm (hψ n) 1 η]
  have hfw : ∀ g : Space d → ℂ, MemLp g 2 →
      Tendsto (fun n => ∫ y, conj (g y) * f n y) atTop (𝓝 0) := fun g hg => by
    refine (tendsto_inner_of_schwartz hfC hfS (hg.toLp g)).congr fun n => ?_
    rw [inner_eq_integral_conj_mul]
    refine integral_congr_ae ?_
    filter_upwards [hg.coeFn_toLp] with x hx
    rw [hx]
  have hM : ∀ n, eLpNorm (f n : Space d → ℂ) 2 ≤ ENNReal.ofReal (2 * C) := fun n => by
    rw [eLpNorm_eq_ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hfC n)
  have h := ForMathlib.tendsto_eLpNorm_indicator_convolution
    (ForMathlib.integrable_besselKernelC (E := Space d) one_pos)
    (fun n => Lp.memLp (f n)) ENNReal.ofReal_ne_top hM hfw hB hBf
  refine h.congr fun n => ?_
  refine eLpNorm_congr_ae ?_
  have hrep := ForMathlib.ae_eq_besselConv_of_weak one_pos (Lp.memLp (ψ n)) (Lp.memLp (f n))
    (Q.integral_besselOp_eq_of_mem_kineticSA hm (hψ n) 1)
  filter_upwards [hrep] with x hx
  by_cases hxB : x ∈ B
  · simp only [Set.indicator_of_mem hxB, hx]
  · simp only [Set.indicator_of_notMem hxB]

/-! ### The kinetic energy is controlled by the Hamiltonian -/

section Coulomb

variable {τ : Type*} [Fintype τ] (T : τ → CoulombTerm d) (hQ : Q.potential = coulombSum T)
include hQ

/-- **`D(H̄) ⊆ D(T)` with a graph-norm bound** for a Coulomb-sum Hamiltonian:
`‖T ψ‖ ≤ 2 ‖H̄ ψ‖ + κ² ‖ψ‖`. -/
theorem _root_.QuantumMechanics.SpaceDQuantumSystem.mem_kineticSA_domain_of_coulombSum {ψ : SpaceDHilbertSpace d}
    (hψ : ψ ∈ Q.hamiltonianOperator.closure.domain) :
    ∃ hT : ψ ∈ Q.kineticSA.domain, ‖Q.kineticSA ⟨ψ, hT⟩‖ ≤
      2 * ‖Q.hamiltonianOperator.closure ⟨ψ, hψ⟩‖ + sumKappa T Q ^ 2 * ‖ψ‖ := by
  have hcl : Q.hamiltonianOperator.IsClosable :=
    (Q.coulombSumHamiltonian_isEssentiallySelfAdjoint T hQ).isClosable
  have hK : (kineticOperator (Q := Q)).IsClosable := Q.kineticOperator_isClosable
  have hH := Q.hamiltonianOperator_eq
  have hκ : 0 ≤ sumKappa T Q ^ 2 / 2 := by positivity
  revert hψ hcl
  rw [hH]
  intro hψ hcl
  obtain ⟨hxA, hb⟩ := LinearPMap.closure_norm_le_of_relBound
    (Q.kineticOperator_domain_le_potentialOperator_domain_sum T hQ) (Q.coulombSum_relBound T hQ)
    (by norm_num) hκ hK hcl hψ
  have hdomT : (kineticOperator (Q := Q)).closure = Q.kineticSA := Q.kineticOperator_closure_eq
  have hT : ψ ∈ Q.kineticSA.domain := by rw [← hdomT]; exact hxA
  refine ⟨hT, ?_⟩
  have key : ∀ (F G : SpaceDHilbertSpace d →ₗ.[ℂ] SpaceDHilbertSpace d), F = G →
      ∀ (h1 : ψ ∈ F.domain) (h2 : ψ ∈ G.domain), F ⟨ψ, h1⟩ = G ⟨ψ, h2⟩ := by
    rintro F G rfl _ _; rfl
  have heq : Q.kineticSA ⟨ψ, hT⟩ = (kineticOperator (Q := Q)).closure ⟨ψ, hxA⟩ :=
    (key _ _ hdomT hxA hT).symm
  rw [heq]
  linarith

end Coulomb

section Molecular

variable {N K : ℕ} (Q : SpaceDQuantumSystem (N * 3)) {R : Fin K → EuclideanSpace ℝ (Fin 3)}
  {cN : Fin N → Fin K → ℝ} {cE : Fin N → Fin N → ℝ} (hQ : Q.potential = molecularPotential R cN cE)
include hQ

/-- **`D(H̄) ⊆ D(T)` for the molecular Hamiltonian**, with `‖T ψ‖ ≤ 2 ‖H̄ ψ‖ + b ‖ψ‖`. -/
theorem _root_.QuantumMechanics.SpaceDQuantumSystem.mem_kineticSA_domain_of_molecular : ∃ b : ℝ, 0 ≤ b ∧
    ∀ (ψ : SpaceDHilbertSpace (N * 3)) (hψ : ψ ∈ Q.hamiltonianOperator.closure.domain),
      ∃ hT : ψ ∈ Q.kineticSA.domain, ‖Q.kineticSA ⟨ψ, hT⟩‖ ≤
        2 * ‖Q.hamiltonianOperator.closure ⟨ψ, hψ⟩‖ + b * ‖ψ‖ := by
  set T := molecularTerms R cN cE
  have hQ' : Q.potential = coulombSum T := hQ.trans (molecularPotential_eq R cN cE)
  exact ⟨sumKappa T Q ^ 2, sq_nonneg _, fun ψ hψ =>
    Q.mem_kineticSA_domain_of_coulombSum T hQ' hψ⟩

/-- **Local compactness for the molecular Hamiltonian** (H4). In atomic units, if `ψ_n ∈ D(H̄)` with
`‖ψ_n‖, ‖H̄ ψ_n‖ ≤ C` are weakly null, then `‖1_B ψ_n‖₂ → 0` for every measurable `B` of finite
measure. -/
theorem _root_.QuantumMechanics.SpaceDQuantumSystem.tendsto_eLpNorm_indicator_of_weaklyNull_molecular (hm : Q.m = (ℏ : ℝ) ^ 2)
    {ψ : ℕ → SpaceDHilbertSpace (N * 3)} (hψ : ∀ n, ψ n ∈ Q.hamiltonianOperator.closure.domain)
    {C : ℝ} (hC : ∀ n, ‖ψ n‖ ≤ C ∧ ‖Q.hamiltonianOperator.closure ⟨ψ n, hψ n⟩‖ ≤ C)
    (hweak : ∀ g : SpaceDHilbertSpace (N * 3), Tendsto (fun n => ⟪g, ψ n⟫_ℂ) atTop (𝓝 0))
    {B : Set (Space (N * 3))} (hB : MeasurableSet B) (hBf : volume B ≠ ⊤) :
    Tendsto (fun n => eLpNorm (B.indicator (ψ n : Space (N * 3) → ℂ)) 2) atTop (𝓝 0) := by
  obtain ⟨b, hb, hT⟩ := Q.mem_kineticSA_domain_of_molecular hQ
  choose hTd hTb using fun n => hT (ψ n) (hψ n)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0).1
  refine Q.tendsto_eLpNorm_indicator_of_weaklyNull hm hTd (C := (2 + b + 1) * C)
    (fun n => ⟨?_, ?_⟩) hweak hB hBf
  · nlinarith [(hC n).1]
  · refine (hTb n).trans ?_
    nlinarith [(hC n).1, (hC n).2, norm_nonneg (ψ n)]

end Molecular

end QM.Schrodinger.HVZ
