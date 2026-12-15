/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Pairing.EnsembleRange
import QM.Finite.Ensemble.Response

/-!
# An exchange identity for quadratic Gibbs states and their limits

## Main results

* `thermal_unique` determines a quadratic Gibbs state from its two-point functions.
* `exchange_limit` transfers the occupation identity to singular cooling limits.
-/

namespace QM.ManyBody.Nambu
open Matrix QM.Finite Filter Topology
open scoped Matrix.Norms.L2Operator ComplexOrder
noncomputable section

variable {M : ℕ}
local notation "I" => Fin M ⊕ Fin M
local notation "Mat" => Matrix (I) (I) ℂ
local notation "Op" => FockOp M

lemma expectation {ρ σ A : Op} (ht : ρ.trace = σ.trace)
    (hg : generalizedRDM ρ = generalizedRDM σ) (ha : QuadraticFermion A) :
    (ρ * A).trace = (σ * A).trace := by
  induction ha with
  | one => simpa
  | pair i j =>
    have he := congrFun (congrFun hg i.swap) j
    simpa only [generalizedRDM, adj, Sum.swap_swap] using he
  | add _ _ h k => rw [Matrix.mul_add, Matrix.mul_add, trace_add, trace_add, h, k]
  | smul z _ h => rw [Matrix.mul_smul, Matrix.mul_smul, trace_smul, trace_smul, h]

theorem thermal_unique {H K : Op} (hh : H.IsHermitian) (hk : K.IsHermitian)
    (hH : QuadraticFermion H) (hK : QuadraticFermion K)
    {β : ℝ} (hb : 0 < β) (he : generalizedRDM (gibbs H β) = generalizedRDM (gibbs K β)) :
    gibbs H β = gibbs K β ∧ ∃ c : ℝ, H - K = (c : ℂ) • (1 : Op) := by
  have ht := (trace_gibbs hh β).trans (trace_gibbs hk β).symm
  have h : gibbs H β = gibbs K β := by
    apply gibbs_eq_of_response_eq hh hk hb
    rw [Matrix.mul_sub, Matrix.mul_sub, trace_sub, trace_sub, expectation ht he hH,
      expectation ht he hK]
  exact ⟨h, scalar_of_gibbs_eq hh hk hb h⟩

/-- Linear combination of the doubled field. -/
def field (v : (I) → ℂ) : Op := ∑ i, v i • doubledField i

/-- Polynomial exchange identity, continuous even at occupations zero and one. -/
def Exchange (ρ : Op) : Prop :=
  ∀ v, field v * ρ = field (generalizedRDM ρ *ᵥ v) * ρ + ρ * field (generalizedRDM ρ *ᵥ v)

private lemma transform (V : Mat) (v : (I) → ℂ) :
    field (V *ᵥ v) = ∑ i, v i • mode V i := by
  simp only [field, mulVec, dotProduct, Finset.sum_smul, mode, rotatedField,
    Matrix.transpose_apply, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [mul_comm (v _) (V _ _)]

private lemma basis {ρ : Op} {V : Mat} {p : (I) → ℝ} (hu : V ∈ unitaryGroup (I) ℂ)
    (hd : Diagonalizes (generalizedRDM ρ) V p)
    (he : ∀ i, mode V i * ρ = (p i : ℂ) • (mode V i * ρ + ρ * mode V i)) : Exchange ρ := by
  intro v
  obtain ⟨w, rfl⟩ : ∃ w, v = V *ᵥ w := by
    have hr : V * Vᴴ = 1 := mem_unitaryGroup_iff.mp hu
    exact ⟨Vᴴ *ᵥ v, by rw [mulVec_mulVec, hr, one_mulVec]⟩
  have hg : generalizedRDM ρ * V = V * diagonal (fun i => (p i : ℂ)) := by
    ext k i
    rw [Matrix.mul_apply, hd, Matrix.mul_diagonal, mul_comm]
  rw [mulVec_mulVec, hg, ← mulVec_mulVec, transform, transform, Matrix.sum_mul,
    Matrix.sum_mul, Matrix.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [mulVec_diagonal, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add]
  conv_lhs => rw [he, smul_smul, mul_comm]

lemma exchange_gibbs {H : Op} (hh : H.IsHermitian) (hq : QuadraticFermion H)
    {β : ℝ} (hb : 0 < β) : Exchange (gibbs H β) := by
  let G := generalizedRDM (gibbs H β)
  have hc : Compatible G := compatible (trace_gibbs hh β)
  have hp : G.PosDef := strict_lower (gibbs_posDef hh β)
  let V : Mat := hp.isHermitian.eigenvectorUnitary
  have hu : V ∈ unitaryGroup (I) ℂ := hp.isHermitian.eigenvectorUnitary.property
  have hd := eigenbasis hp.isHermitian
  have he := inverse hu hc hd (occupations hp hc) hb
  have h := (thermal_unique (hermitian _ _ _) hh (quadratic _ _ _) hq hb he).1
  apply basis hu hd
  intro i
  rw [← h]
  exact mode_exchange hu hc hd (occupations hp hc) hb i

lemma Exchange.eigen {ρ : Op} (he : Exchange ρ) {v : (I) → ℂ} {p : ℝ}
    (hv : generalizedRDM ρ *ᵥ v = (p : ℂ) • v) :
    (1 - (p : ℂ)) • (field v * ρ) = (p : ℂ) • (ρ * field v) := by
  have h := he v
  have heq : field ((p : ℂ) • v) = (p : ℂ) • field v := by
    simp only [field, Finset.smul_sum, Pi.smul_apply, smul_eq_mul, smul_smul]
  rw [hv, heq, Matrix.smul_mul, Matrix.mul_smul] at h
  rw [sub_smul, one_smul, sub_eq_iff_eq_add']
  exact h

lemma Exchange.natural {ρ : Op} (he : Exchange ρ) {V : Mat} {p : (I) → ℝ}
    (hd : Diagonalizes (generalizedRDM ρ) V p) (j : I) :
    (1 - (p j : ℂ)) • (mode V j * ρ) = (p j : ℂ) • (ρ * mode V j) :=
  he.eigen (v := fun i => V i j) (funext (hd j))

/-- The exchange relation is closed under arbitrary limits of quadratic Gibbs states. -/
theorem exchange_limit {α : Type*} {l : Filter α} [l.NeBot] {f : α → Op} {ρ : Op}
    (ht : Tendsto f l (𝓝 ρ)) (he : ∀ᶠ x in l, Exchange (f x)) : Exchange ρ := by
  intro v
  have hv : Continuous (fun G : Mat => field (G *ᵥ v)) := by
    unfold field mulVec dotProduct
    fun_prop
  have hv' := (hv.comp continuous_generalized).continuousAt.tendsto.comp ht
  exact tendsto_nhds_unique_of_eventuallyEq (tendsto_const_nhds.mul ht)
    ((hv'.mul ht).add (ht.mul hv')) (he.mono fun _ h => h v)

end
end QM.ManyBody.Nambu
