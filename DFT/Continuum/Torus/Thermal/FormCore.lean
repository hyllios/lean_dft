/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.Thermal.GibbsTrace

/-!
# Energy eigenstates form a core for the interacting form

## Main results

* `RingSpectrum.form_core` extends closed conditions from finite complex
  combinations of eigenfunctions to the full Sobolev graph.
-/

noncomputable section

namespace DFT.Continuum.Torus.Thermal

open Set Filter Topology ForMathlib DFT.Continuum.Torus.GroundState
open scoped InnerProductSpace

variable {n : ℕ} {W : RingInteraction n} {v : RingDual}

theorem graph_of_inverse_eigen {a : formGraph n} {f : fermionSpace n} {r : ℝ} (hr : r ≠ 0)
    (ha : physicalInclusion n a = f)
    (he : ringResolvent W v f = (r : ℂ)⁻¹ • f) :
    formSolve W v f = (r : ℂ)⁻¹ • a := by
  apply physicalInclusion_injective n
  change ringResolvent W v f = physicalInclusion n ((r : ℂ)⁻¹ • a)
  rw [map_smul, ha, he]

theorem pairing_of_inverse_eigen {a : formGraph n} {f : fermionSpace n} {r : ℝ} (hr : r ≠ 0)
    (ha : physicalInclusion n a = f)
    (he : ringResolvent W v f = (r : ℂ)⁻¹ • f) (c : ℂ) (z : formGraph n) :
    shiftedPairing W v (c • a) z = r * (inner ℂ (c • f) (physicalInclusion n z)).re := by
  have H := graph_of_inverse_eigen hr ha he
  have eq : formSolve W v (c • f) = r⁻¹ • (c • a) := by
    rw [map_smul, H, smul_comm]
    change (↑r : ℂ)⁻¹ • (c • a) = (↑(r⁻¹) : ℂ) • (c • a)
    rw [Complex.ofReal_inv]
  have hw := shiftedPairing_solve W v (c • f) z
  rw [eq, map_smul, smul_apply, smul_eq_mul] at hw
  rw [← hw, ← mul_assoc, mul_inv_cancel₀ hr, one_mul]

namespace RingSpectrum

variable (s : RingSpectrum W v)

lemma inclusion_eigen (i : s.Index) :
    physicalInclusion n (graphEquiv n (s.u i).val) = s.basis i :=
  Subtype.ext (s.state_eq i)

theorem form_core (P : formGraph n → Prop) (closed : IsClosed {z | P z}) (zero : P 0)
    (add : ∀ x y, P x → P y → P (x+y))
    (basis : ∀ (i : s.Index) (c : ℂ), P (c • graphEquiv n (s.u i).val)) : ∀ z, P z := by
  intro z
  refine (formSolve_dense W v).induction_on (p := P) z closed ?_
  intro f
  have H := (s.basis.hasSum_repr f).mapL (formSolve W v)
  apply closed.mem_of_tendsto H
  apply Filter.Eventually.of_forall
  intro t
  apply Finset.sum_induction _ _ add zero
  intro i _
  rw [map_smul, graph_of_inverse_eigen (s.shifted_pos i).ne' (s.inclusion_eigen i) (s.inverse i),
    smul_smul]
  exact basis i _

end RingSpectrum

end DFT.Continuum.Torus.Thermal
