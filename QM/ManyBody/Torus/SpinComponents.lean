/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import QM.ManyBody.Torus.ForceBalance

/-!
# Finite spin components on the torus

## Main results

* `spinSummedDensity_product` computes the spin-summed marginal of an orbital times a spin state.
* `spinExchange_product` verifies simultaneous permutation of positions and spins.
* `IsSolution.smul_const` gives the orbital evolution of every component of a spin product.
  Statements pending approval.
-/

open DFT DFT.Continuum DFT.Continuum.Torus DFT.Continuum.Torus.TDDFT

namespace QM.ManyBody.Torus

open scoped ComplexConjugate
open Filter Topology Set

variable {N D : ℕ} [NeZero N] {σ : Type*} [Fintype σ]

/-- Sum of all diagonal spin components of the one-body marginal, in Fourier coefficients. -/
noncomputable def spinSummedDensity (f : (Fin N → σ) → Wf N D) : Fn D :=
  ∑ ξ, density (f ξ)

/-- Simultaneous exchange of spatial and spin labels. -/
def SpinExchange (fermionic : Bool) (f : (Fin N → σ) → Wf N D) : Prop :=
  ∀ (π : Equiv.Perm (Fin N)) ξ p, f (ξ ∘ π) (p ∘ π) =
    (if fermionic then ((Equiv.Perm.sign π : ℤ) : ℂ) else 1) * f ξ p

/-- A symmetric spin factor preserves the exchange sign of the orbital. -/
theorem spinExchange_product {η : (Fin N → σ) → ℂ}
    (hη : ∀ (π : Equiv.Perm (Fin N)) ξ, η (ξ ∘ π) = η ξ)
    {f : Wf N D} {fermionic : Bool} (hf : IsSymm fermionic f) :
    SpinExchange fermionic (fun ξ => η ξ • f) := by
  intro π ξ p
  simp only [Pi.smul_apply, smul_eq_mul, hη, hf π p]
  ring

private theorem density_smul (z : ℂ) (f : Wf N D) : density (z • f) = (‖z‖ ^ 2 : ℝ) • density f := by
  funext m
  simp only [density, rhoBil, Pi.smul_apply, smul_eq_mul, map_mul, Complex.real_smul]
  have he (p : Fin N → Mom D) :
      conj z * conj (f p) * (z * f (Function.update p 0 (p 0 + m))) =
      (conj z * z) * (conj (f p) * f (Function.update p 0 (p 0 + m))) := by ring
  simp only [he, tsum_mul_left]
  rw [show conj z * z = (↑(‖z‖ ^ 2) : ℂ) by rw [mul_comm, Complex.mul_conj, Complex.sq_norm]]
  ring

/-- A normalized finite spin factor leaves the entire scalar density unchanged. -/
theorem spinSummedDensity_product (η : (Fin N → σ) → ℂ) (hη : ∑ ξ, ‖η ξ‖ ^ 2 = 1)
    (f : Wf N D) : spinSummedDensity (fun ξ => η ξ • f) = density f := by
  simp only [spinSummedDensity, density_smul, ← Finset.sum_smul, hη, one_smul]

omit [NeZero N] in
/-- The direct Schrödinger equation is homogeneous for any complex constant, including zero. -/
theorem IsSolution.smul_const {v : Fn D} {V : ℝ → Fn D} {T : ℝ}
    {Ψ₀ : Wf N D} {Ψ : ℝ → Wf N D} (h : IsSolution v V Ψ₀ T Ψ) (z : ℂ) :
    IsSolution v V (z • Ψ₀) T (fun t => z • Ψ t) := by
  obtain ⟨⟨h2, hc⟩, h0, Φ, ⟨hL, hd⟩, ⟨hL', hc'⟩, he⟩ := h
  have hS (f : Wf N D) (hf : MemHsN 2 f) : MemHsN 2 (z • f) := by
    exact (hf.mul_left (‖z‖ ^ 2)).congr fun p => by simp [mul_pow]; ring
  have hn (f : Wf N D) : normHsSqN 2 (z • f) = ‖z‖ ^ 2 * normHsSqN 2 f := by
    simp only [normHsSqN, Pi.smul_apply, norm_smul, mul_pow, ← tsum_mul_left]
    exact tsum_congr fun p => by ring
  have hLnorm (f : Wf N D) : normL2SqN (z • f) = ‖z‖ ^ 2 * normL2SqN f := by
    simp [normL2SqN, mul_pow, tsum_mul_left]
  have hmem (f : Wf N D) (hf : MemL2N f) : MemL2N (z • f) :=
    (hf.mul_left (‖z‖ ^ 2)).congr fun p => by simp [mul_pow]
  refine ⟨⟨fun t ht => hS _ (h2 t ht), fun t ht => ?_⟩, congrArg (z • ·) h0, fun t => z • Φ t,
    ⟨fun t ht => hmem _ (hL t ht), fun t ht => ?_⟩,
    ⟨fun t ht => hmem _ (hL' t ht), fun t ht => ?_⟩, fun t ht => ?_⟩
  · simpa only [← smul_sub, hn, mul_zero] using (hc t ht).const_mul (‖z‖ ^ 2)
  · simp only [← smul_sub, smul_comm _ z, hLnorm]
    simpa only [mul_zero] using (hd t ht).const_mul (‖z‖ ^ 2)
  · simpa only [← smul_sub, hLnorm, mul_zero] using (hc' t ht).const_mul (‖z‖ ^ 2)
  · rw [smul_comm, he t ht, hamAct_smul]

end QM.ManyBody.Torus
