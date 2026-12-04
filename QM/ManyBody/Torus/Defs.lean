/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import ForMathlib.Analysis.Fourier.TorusMomenta
import Mathlib.GroupTheory.Perm.Sign

/-!
# `N`-body quantum mechanics on the torus in momentum space

`N`-body wave functions on the periodic box `Λ = [0,1]^D` given by their Fourier coefficients on
`(2πℤ^D)^N` (momentum labels `m ∈ ℤ^D`, `k = 2πm`), with the Sobolev classes, the Hamiltonian
`H_V = -Δ + ∑ⱼ V(x_j) + ∑_{j<k} V_ee(x_j - x_k)`, solutions of `i∂ₜΨ = H_{V(t)} Ψ`, and the
density and current. This is the setting of arXiv:2611.22942, Sec. 2, used for Theorem 2.6 in
`DFT/Continuum/Torus/TimeDependent/Density`. The declarations retain the namespace
`DFT.Continuum.Torus.TDDFT` until upstreamed. The one-body objects are in
`ForMathlib/Analysis/Fourier/TorusSobolev.lean`.

Conventions (paper, Notation 2.2 and Sec. 3):
* `‖Ψ‖²_{H^s} = ∑_{p⃗} (1 + |p⃗|^{2s}) |Ψ̂(p⃗)|²` (integer `s`), `|p⃗|² = ∑ⱼ |pⱼ|²`.
* `ρ̂_{Ψ₁,Ψ₂}(k) = N ∑_{p⃗} conj Ψ̂₁(p⃗) Ψ̂₂(p⃗ + k e₁)` (bilinear density, particle 1 shifted),
  `ρ_Ψ = ρ_{Ψ,Ψ}`, and `∇·j_Ψ = -i (ρ_{Ψ, Δ₁Ψ} - ρ_{Δ₁Ψ, Ψ})` (proof of Lemma 3.8).
* `(V(x_j) Ψ)^(p⃗) = ∑_q V̂(q) Ψ̂(p⃗ - q e_j)`,
  `(V_ee(x_j - x_k) Ψ)^(p⃗) = ∑_q V̂_ee(q) Ψ̂(p⃗ - q e_j + q e_k)`.

The momentum-space formulas for density, current and force balance were checked numerically against
the commutator definitions (workstream script `check_force_balance.py`, exact to `1e-13`).

All definitions here are *pending approval* (repository rule `docs/AGENTS.md` §4).

## Main definitions

* `Wf`: `N`-body coefficient functions; `kSqN`, `totalMom`.
* `MemHsN`, `normHsSqN`, `MemL2N`, `normL2SqN`, `MemH12`, `normH12Sq`: Sobolev classes.
* `ContHsN`, `ContL2N`, `HasDerivL2N`, `ContH12`, `InClass`: curves and the solution class.
* `hamAct`: the `N`-body Hamiltonian `H_V`; `IsSolution`: solutions of `i∂ₜΨ = H_{V(t)} Ψ` in
  `C⁰([0,T]; H²) ∩ C¹([0,T]; L²)`.
* `rhoBil`, `density`, `divCurrent`; `shiftFirst`: the shift of the first momentum.
* `VeeAssumption`: Assumption 2.1.
-/

open DFT DFT.Continuum DFT.Continuum.Torus DFT.Continuum.Torus.TDDFT

namespace QM.ManyBody.Torus

open Complex Filter Set Topology
open scoped ComplexConjugate

variable {D N : ℕ}

/-! ## `N`-body coefficient functions and momenta -/

/-- `N`-body functions on the torus, as Fourier coefficients. -/
abbrev Wf (N D : ℕ) := (Fin N → Mom D) → ℂ

/-- `|p⃗|² = ∑ⱼ |pⱼ|²`. -/
noncomputable def kSqN (pv : Fin N → Mom D) : ℝ := ∑ j, kSq (pv j)

/-- Total momentum label `∑ⱼ pⱼ` (the symbol of `𝒫 = ∑ⱼ -i∇_{x_j}` is `2π` times it). -/
def totalMom (pv : Fin N → Mom D) : Mom D := ∑ j, pv j

/-- A momentum transfer `p_j ↦ p_j - q`, `p_k ↦ p_k + q` (`j ≠ k`) preserves the total momentum. -/
theorem rg_totalMom_pair (p : Fin N → Mom D) {j k : Fin N} (hjk : j ≠ k) (q : Mom D) :
    totalMom (Function.update (Function.update p j (p j - q)) k (p k + q)) = totalMom p := by
  simp only [totalMom]
  rw [von_sum_update, von_sum_update, Function.update_of_ne hjk.symm]
  abel

/-! ## Sobolev classes of `N`-body functions -/

/-- `Ψ ∈ H^s(Λ^N)`. -/
def MemHsN (s : ℕ) (Ψ : Wf N D) : Prop := Summable fun pv => (1 + kSqN pv ^ s) * ‖Ψ pv‖ ^ 2

/-- `‖Ψ‖²_{H^s(Λ^N)}`. -/
noncomputable def normHsSqN (s : ℕ) (Ψ : Wf N D) : ℝ := ∑' pv, (1 + kSqN pv ^ s) * ‖Ψ pv‖ ^ 2

/-- `Ψ ∈ L²(Λ^N)`. -/
def MemL2N (Ψ : Wf N D) : Prop := Summable fun pv => ‖Ψ pv‖ ^ 2

/-- `‖Ψ‖²_{L²(Λ^N)}`. -/
noncomputable def normL2SqN (Ψ : Wf N D) : ℝ := ∑' pv, ‖Ψ pv‖ ^ 2

/-- `Ψ ∈ H^1_2`, through the equivalent norm `‖(1 + |𝒫|²) Ψ‖_{H¹}` (Definition 2.5: "the
`H^1_s`-norm is equivalent to `‖(1 + |𝒫|^s) ·‖_{H¹}`"):
`∑ (1 + |P|⁴)(1 + |p⃗|²) |Ψ̂(p⃗)|² < ∞`. -/
def MemH12 (Ψ : Wf N D) : Prop :=
  Summable fun pv => (1 + kSq (totalMom pv) ^ 2) * (1 + kSqN pv) * ‖Ψ pv‖ ^ 2

/-! ## Curves in Sobolev spaces -/

/-- `Ψ ∈ C⁰([0,T]; H^s(Λ^N))`. -/
def ContHsN (s : ℕ) (Ψ : ℝ → Wf N D) (T : ℝ) : Prop :=
  (∀ t ∈ Icc 0 T, MemHsN s (Ψ t)) ∧
    ∀ t ∈ Icc 0 T, Tendsto (fun t' => normHsSqN s (Ψ t' - Ψ t)) (𝓝[Icc 0 T] t) (𝓝 0)

/-- `Ψ ∈ C⁰([0,T]; L²(Λ^N))`. -/
def ContL2N (Ψ : ℝ → Wf N D) (T : ℝ) : Prop :=
  (∀ t ∈ Icc 0 T, MemL2N (Ψ t)) ∧
    ∀ t ∈ Icc 0 T, Tendsto (fun t' => normL2SqN (Ψ t' - Ψ t)) (𝓝[Icc 0 T] t) (𝓝 0)

/-- `Ψ' = ∂ₜΨ` on `[0,T]` in the `L²(Λ^N)` norm, with `Ψ'(t) ∈ L²`. -/
def HasDerivL2N (Ψ Ψ' : ℝ → Wf N D) (T : ℝ) : Prop :=
  (∀ t ∈ Icc 0 T, MemL2N (Ψ' t)) ∧ ∀ t ∈ Icc 0 T,
    Tendsto (fun t' => normL2SqN ((t' - t)⁻¹ • (Ψ t' - Ψ t) - Ψ' t)) (𝓝[Icc 0 T \ {t}] t) (𝓝 0)

/-- The `H¹₂` norm (squared), in the equivalent form `∑ (1 + |P|⁴)(1 + |p⃗|²) |Ψ̂(p⃗)|²`. -/
noncomputable def normH12Sq (Ψ : Wf N D) : ℝ :=
  ∑' pv, (1 + kSq (totalMom pv) ^ 2) * (1 + kSqN pv) * ‖Ψ pv‖ ^ 2

/-- `Ψ ∈ C⁰([0,T]; H¹₂)`. -/
def ContH12 (Ψ : ℝ → Wf N D) (T : ℝ) : Prop :=
  (∀ t ∈ Icc 0 T, MemH12 (Ψ t)) ∧
    ∀ t ∈ Icc 0 T, Tendsto (fun t' => normH12Sq (Ψ t' - Ψ t)) (𝓝[Icc 0 T] t) (𝓝 0)

/-- The solution class `C⁰([0,T]; H²) ∩ L^∞([0,T]; H¹₂) ∩ C¹([0,T]; L²)`. -/
def InClass (Ψ : ℝ → Wf N D) (T : ℝ) : Prop :=
  ContHsN 2 Ψ T ∧ (∃ B : ℝ, ∀ t ∈ Icc 0 T, MemH12 (Ψ t) ∧ normH12Sq (Ψ t) ≤ B) ∧
    ∃ Ψ' : ℝ → Wf N D, HasDerivL2N Ψ Ψ' T ∧ ContL2N Ψ' T

/-! ## The Hamiltonian -/

/-- The external potential `∑ⱼ V(x_j)`. -/
noncomputable def potAct (V : Fn D) (Ψ : Wf N D) : Wf N D := fun pv =>
  ∑ j, ∑' q, V q * Ψ (Function.update pv j (pv j - q))

/-- The interaction `∑_{j<k} V_ee(x_j - x_k)`. -/
noncomputable def veeAct (Vee : Fn D) (Ψ : Wf N D) : Wf N D := fun pv =>
  ∑ j, ∑ k, if j < k then
    ∑' q, Vee q * Ψ (Function.update (Function.update pv j (pv j - q)) k (pv k + q)) else 0

/-- The kinetic energy `∑ⱼ -Δ_{x_j}`. -/
noncomputable def kinAct (Ψ : Wf N D) : Wf N D := fun pv => (kSqN pv : ℂ) * Ψ pv

/-- `H_V Ψ = (∑ⱼ -Δ_{x_j} + ∑ⱼ V(x_j) + ∑_{j<k} V_ee(x_j - x_k)) Ψ`; `H₀ = H_0`. -/
noncomputable def hamAct (Vee V : Fn D) (Ψ : Wf N D) : Wf N D :=
  kinAct Ψ + potAct V Ψ + veeAct Vee Ψ

/-- `Ψ` is symmetric (bosons) or antisymmetric (fermions) under exchange of particles. -/
def IsSymm (fermionic : Bool) (Ψ : Wf N D) : Prop :=
  ∀ (σ : Equiv.Perm (Fin N)) pv,
    Ψ (pv ∘ σ) = (if fermionic then ((Equiv.Perm.sign σ : ℤ) : ℂ) else 1) * Ψ pv

/-- `⟨Φ, Ψ⟩ = ∑ conj Φ̂ Ψ̂` on `L²(Λ^N)`. -/
noncomputable def innerN (Φ Ψ : Wf N D) : ℂ := ∑' pv, conj (Φ pv) * Ψ pv

/-- Assumption 2.1 on the interaction, in Fourier coefficients: `V_ee` real and even, and the form
bound `V_ee² ≤ C (1 - Δ)` on `L²(Λ)` (tested on finitely supported `f`, a core).
The paper's normalization `H₀ ≥ 1` ("without loss of generality, shift `V_ee`") is not imposed: a
constant shift of `H₀` changes `Ψ(t)` by a global phase only, and for `N = 1` no shift of `V_ee` can
achieve it. -/
structure VeeAssumption (Vee : Fn D) : Prop where
  even : ∀ q, Vee (-q) = Vee q
  real : ∀ q, conj (Vee q) = Vee q
  form_bound : ∃ C : ℝ, ∀ f : Fn D, (Function.support f).Finite →
    Summable (fun m => ‖∑' q, Vee q * f (m - q)‖ ^ 2) ∧
      ∑' m, ‖∑' q, Vee q * f (m - q)‖ ^ 2 ≤ C * ∑' m, (1 + kSq m) * ‖f m‖ ^ 2

/-- `Ψ` solves `i∂ₜΨ = H_{V(t)} Ψ`, `Ψ(0) = Ψ₀` on `[0,T]` in the class
`C⁰([0,T]; H²) ∩ C¹([0,T]; L²)` (Remark 2.4). -/
def IsSolution (Vee : Fn D) (V : ℝ → Fn D) (Ψ₀ : Wf N D) (T : ℝ) (Ψ : ℝ → Wf N D) : Prop :=
  ContHsN 2 Ψ T ∧ Ψ 0 = Ψ₀ ∧
    ∃ Ψ' : ℝ → Wf N D, HasDerivL2N Ψ Ψ' T ∧ ContL2N Ψ' T ∧
      ∀ t ∈ Icc 0 T, I • Ψ' t = hamAct Vee (V t) (Ψ t)

/-! ## Density and current -/

variable [NeZero N]

/-- The bilinear density `ρ̂_{Ψ₁,Ψ₂}(k) = N ∑_{p⃗} conj Ψ̂₁(p⃗) Ψ̂₂(p⃗ + k e₁)`. -/
noncomputable def rhoBil (Ψ₁ Ψ₂ : Wf N D) : Fn D := fun m =>
  (N : ℂ) * ∑' pv, conj (Ψ₁ pv) * Ψ₂ (Function.update pv 0 (pv 0 + m))

/-- The one-body density `ρ_Ψ`. -/
noncomputable def density (Ψ : Wf N D) : Fn D := rhoBil Ψ Ψ

/-- `Δ_{x₁}` in momentum space. -/
noncomputable def lapOne (Ψ : Wf N D) : Wf N D := fun pv => -(kSq (pv 0) : ℂ) * Ψ pv

/-- The divergence of the current, `∇·j_Ψ = -i (ρ_{Ψ, Δ₁Ψ} - ρ_{Δ₁Ψ, Ψ})`. -/
noncomputable def divCurrent (Ψ : Wf N D) : Fn D := fun m =>
  -I * (rhoBil Ψ (lapOne Ψ) m - rhoBil (lapOne Ψ) Ψ m)

/-- The shift `p₁ ↦ p₁ + m` of the first momentum. -/
def shiftFirst (m : Mom D) : (Fin N → Mom D) ≃ (Fin N → Mom D) where
  toFun pv := Function.update pv 0 (pv 0 + m)
  invFun pv := Function.update pv 0 (pv 0 - m)
  left_inv pv := by
    funext j
    by_cases hj : j = 0 <;> simp [hj]
  right_inv pv := by
    funext j
    by_cases hj : j = 0 <;> simp [hj]

end QM.ManyBody.Torus
