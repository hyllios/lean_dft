/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Direct.Duhamel
import DFT.Continuum.Torus.TimeDependent.Density.Direct.Uniqueness

/-!
# Existence and uniqueness for the linear Schrödinger evolution

Remark 2.4 of Lauritsen–Lewin–Oldenburg (arXiv:2611.22942).

## Main results

* `paper_remark_2_4` gives existence and uniqueness on the entire prescribed interval for
  arbitrary many-body H² initial data. The statement is (statement pending approval).
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Set
open scoped lp

variable {N D : ℕ} [NeZero N] {Vee : Fn D}

/-- Remark 2.4. Every initial datum in the many-body H² space evolves uniquely in
C⁰H² ∩ C¹L² under a prescribed C⁰H² external potential. Uniqueness holds on [0,T]. -/
theorem paper_remark_2_4 (hD : D ≤ 3) (hv : VeeAssumption Vee) {T : ℝ} (hT : 0 ≤ T)
    {V : ℝ → Fn D} (hV : ContHs 2 V T) (Ψ₀ : Wf N D) (h₀ : MemHsN 2 Ψ₀) :
    ∃ Ψ : ℝ → Wf N D, IsSolution Vee V Ψ₀ T Ψ ∧
      ∀ Φ : ℝ → Wf N D, IsSolution Vee V Ψ₀ T Φ → ∀ t ∈ Icc 0 T, Ψ t = Φ t := by
  obtain ⟨a, R, U, d⟩ := exists_fullHamiltonianData (N := N) hv
  have hm : Memℓp Ψ₀ 2 := by
    rw [memℓp_gen_iff (by norm_num)]
    simpa [MemL2N] using h₀.memL2N
  let x₀ : ℓ²(Fin N → Mom D, ℂ) := ⟨Ψ₀, hm⟩
  obtain ⟨ψ, F, hψ, _⟩ := direct_duhamel_exists hD hv d hT hV x₀ h₀
  exact ⟨_, hψ, fun Φ hΦ => direct_solution_unique hD hv hV hψ hΦ⟩

end DFT.Continuum.Torus.TimeDependent.Density
