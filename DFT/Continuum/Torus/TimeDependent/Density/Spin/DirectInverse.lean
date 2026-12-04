/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import QM.ManyBody.Torus.SpinComponents
import DFT.Continuum.Torus.TimeDependent.Density.SpectralLimit.Representability
import DFT.Continuum.Torus.TimeDependent.Density.Direct.ExistenceUniqueness

/-!
# Finite spin and the scalar external field

## Main results

* `spin_direct` solves the spin-independent direct equation for every finite spinor.
* `spin_product_reproduces_iff` reduces a normalized spin product to its orbital.
* `spin_product_inverse` constructs its unique reproducing scalar potential.
  Statements pending approval.
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Set

variable {N D : ℕ} [NeZero N] {σ : Type*} [Fintype σ] {v : Fn D}

/-- The spin-independent direct equation evolves each component in the same spatial field. -/
def SpinSolution (v : Fn D) (V : ℝ → Fn D) (f : (Fin N → σ) → Wf N D) (T : ℝ)
    (x : ℝ → (Fin N → σ) → Wf N D) : Prop :=
  ∀ ξ, IsSolution v V (f ξ) T (fun t => x t ξ)

omit [Fintype σ] in
/-- Existence and uniqueness on the entire direct interval, including entangled initial data. -/
theorem spin_direct (hD : D ≤ 3) (hv : VeeAssumption v)
    {T : ℝ} (hT : 0 ≤ T) {V : ℝ → Fn D} (hV : ContHs 2 V T)
    (f : (Fin N → σ) → Wf N D) (hf : ∀ ξ, MemHsN 2 (f ξ)) :
    ∃ x, SpinSolution v V f T x ∧ ∀ y, SpinSolution v V f T y → EqOn x y (Icc 0 T) := by
  choose x hx hu using fun ξ => paper_remark_2_4 hD hv hT hV (f ξ) (hf ξ)
  exact ⟨fun t ξ => x ξ t, hx, fun y hy t ht => funext fun ξ => hu ξ (fun u => y u ξ) (hy ξ) t ht⟩

omit [Fintype σ] in
/-- Joint fermionic or bosonic exchange is preserved even for an entangled spinor. -/
theorem SpinSolution.exchange {f : (Fin N → σ) → Wf N D} {x : ℝ → (Fin N → σ) → Wf N D}
    {V : ℝ → Fn D} {T : ℝ} {fermi : Bool} (h : SpinSolution v V f T x)
    (hD : D ≤ 3) (hv : VeeAssumption v) (hV : ContHs 2 V T) (hf : SpinExchange fermi f)
    {t : ℝ} (ht : t ∈ Icc 0 T) : SpinExchange fermi (x t) := by
  intro π ξ p
  let e : ℂ := if fermi then ((Equiv.Perm.sign π : ℤ) : ℂ) else 1
  have h₁ := (h (ξ ∘ π)).perm hv.even π
  have hi : permWf π (f (ξ ∘ π)) = e • f ξ := funext (hf π ξ)
  rw [hi] at h₁
  exact congrFun (direct_solution_unique hD hv hV h₁ ((h ξ).smul_const e) t ht) p

/-- For arbitrary orbital-spin entanglement the spin-summed charge and spin-summed
current satisfy the continuity equation on each Fourier mode, including the endpoints. -/
theorem SpinSolution.continuity {f : (Fin N → σ) → Wf N D} {x : ℝ → (Fin N → σ) → Wf N D}
    {V : ℝ → Fn D} {T : ℝ} (h : SpinSolution v V f T x)
    (hD : D ≤ 3) (hv : VeeAssumption v) (hV : ∀ t ∈ Icc 0 T, IsReal (V t) ∧ MemHs 0 (V t))
    (m : Mom D) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun u => spinSummedDensity (x u) m)
      (∑ ξ, -divCurrent (x t ξ) m) (Icc 0 T) t := by
  simpa only [spinSummedDensity, Finset.sum_apply] using
    HasDerivWithinAt.fun_sum (u := Finset.univ) (fun ξ _ => continuity_equation hD hv hV (h ξ) m t ht)

/-- A scalar external field reproduces a prescribed density if its spin-summed marginal
equals that density on the full interval. -/
def SpinReproduces (v : Fn D) (V : ℝ → Fn D) (f : (Fin N → σ) → Wf N D)
    (ρ : ℝ → Fn D) (T : ℝ) : Prop :=
  ∃ x, SpinSolution v V f T x ∧ ∀ t ∈ Icc 0 T, spinSummedDensity (x t) = ρ t

/-- For spin-independent dynamics from an orbital times a spin factor, every competing
solution has the same spin-summed density as the scalar direct solution. -/
theorem spin_product_reproduces_iff (hD : D ≤ 3) (hv : VeeAssumption v) {T : ℝ}
    (hT : 0 ≤ T) {V ρ : ℝ → Fn D} (hV : ContHs 2 V T) (f : Wf N D) (hf : MemHsN 2 f)
    (η : (Fin N → σ) → ℂ) (hη : ∑ ξ, ‖η ξ‖ ^ 2 = 1) :
    SpinReproduces v V (fun ξ => η ξ • f) ρ T ↔ Reproduces v V f ρ T := by
  constructor
  · rintro ⟨x, hx, hd⟩
    obtain ⟨Ψ, hΨ, _⟩ := paper_remark_2_4 hD hv hT hV f hf
    refine ⟨Ψ, hΨ, fun t ht => ?_⟩
    have he : (fun ξ => η ξ • Ψ t) = x t := funext fun ξ =>
      direct_solution_unique hD hv hV (hΨ.smul_const _) (hx ξ) t ht
    rw [← spinSummedDensity_product η hη (Ψ t), he, hd t ht]
  · rintro ⟨Ψ, hΨ, hd⟩
    exact ⟨fun t ξ => η ξ • Ψ t, fun ξ => hΨ.smul_const _, fun t ht =>
      (spinSummedDensity_product η hη (Ψ t)).trans (hd t ht)⟩

/-- The scalar-potential inverse theorem for a normalized spin product. All competitors
are tested using the full spin-component direct equation. -/
theorem spin_product_inverse (hD : D ≤ 3) (hv : VeeAssumption v)
    {f : Wf N D} {fermionic : Bool} {ρ ρ' ρ'' : ℝ → Fn D} {T c : ℝ}
    (data : DensityData N fermionic f ρ ρ' ρ'' T c) (η : (Fin N → σ) → ℂ)
    (hη : ∑ ξ, ‖η ξ‖ ^ 2 = 1) :
    ∃ τ ∈ Ioc 0 T, ∃ V, AdmissiblePot V τ ∧ SpinReproduces v V (fun ξ => η ξ • f) ρ τ ∧
      ∀ W, AdmissiblePot W τ → SpinReproduces v W (fun ξ => η ξ • f) ρ τ → EqOn W V (Icc 0 τ) := by
  obtain ⟨τ, hτ, V, hV, hR, hu⟩ := inverse_problem_weak_spectral hD hv data
  have he (W : ℝ → Fn D) (hW : AdmissiblePot W τ) :=
    spin_product_reproduces_iff (ρ := ρ) hD hv hτ.1.le hW.1 f data.mem_H2 η hη
  exact ⟨τ, hτ, V, hV, (he V hV).2 hR, fun W hW hS t ht => hu W hW ((he W hW).1 hS) t ht⟩

end DFT.Continuum.Torus.TimeDependent.Density
