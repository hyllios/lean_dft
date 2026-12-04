/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis, Codex
-/
import ForMathlib.Analysis.Fourier.TorusPrimitive
import DFT.Continuum.Torus.TimeDependent.Density.Literal.Section3

/-!
# The ring force recovered from the double divergence

The scalar theory controls the spatial derivative of the internal force. This module
recovers its mean-zero primitive and proves the strong and weak estimates needed by
the ring approximation. Identifying the primitive with the physical momentum balance,
including its zero mode, is a separate dynamical assertion.
-/

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Current.Ring

open DFT.Continuum.Torus.TDDFT QM.ManyBody.Torus
open DFT.Continuum.Torus.TDDFT.RingCurrent
open DFT.Continuum.Torus.TimeDependent.Density

variable {N : ℕ} [NeZero N]

/-- The mean-zero ring force with derivative equal to the scalar theory's Q. -/
noncomputable def internalForce (w : Fn 1) (ψ : Wf N 1) : Fn 1 := primitive (qPsi w ψ)

/-- All modes of the derivative of the reconstructed force, including mode zero. -/
theorem derivative_internalForce (w : Fn 1) (ψ : Wf N 1) (k : Mom 1) :
    derivativeSymbol k * internalForce w ψ k = qPsi w ψ k := by
  rw [internalForce, derivative_primitive]
  split_ifs with hk
  · simp [hk, paper_aux_qPsi_zero]
  · rfl

/-- For a real even pair interaction the primitive has real spatial values. -/
theorem internalForce_real {w : Fn 1} (hw : VeeAssumption w) {ψ : Wf N 1} (hψ : MemH12 ψ) :
    IsReal (internalForce w ψ) := primitive_real (paper_aux_isReal_qPsi (by decide) hw hψ)

/-- Continuity of the ring force in H¹ along a mixed Sobolev continuous state curve. -/
theorem internalForce_cont {w : Fn 1} (hw : VeeAssumption w) {ψ : ℝ → Wf N 1} {T : ℝ}
    (hψ : ContH12 ψ T) : ContHs 1 (fun t => internalForce w (ψ t)) T :=
  primitive_cont (contHs_zero_qPsi (by decide) hw hψ)

/-- Strong H¹ control of force differences on bounded mixed Sobolev sets. -/
theorem internalForce_lipschitz {w : Fn 1} (hw : VeeAssumption w) :
    ∃ C ≥ 0, ∀ u v : Wf N 1, MemH12 u → MemH12 v →
      MemHs 1 (internalForce w u - internalForce w v) ∧
      normHsSq 1 (internalForce w u - internalForce w v) ≤
        C * normH12Sq (u - v) * (normH12Sq u + normH12Sq v) := by
  obtain ⟨C, hC, hb⟩ := qPsi_lipschitz (N := N) (by decide) hw
  refine ⟨2 * C, by positivity, fun u v hu hv => ?_⟩
  obtain ⟨_, hm, hnorm⟩ := hb u v hu hv
  obtain ⟨hs, he⟩ := qb_memHs_zero hm
  obtain ⟨hp, hle⟩ := primitive_bound hs
  rw [primitive_sub] at hp hle
  refine ⟨hp, hle.trans ?_⟩
  rw [he]
  linarith [mul_le_mul_of_nonneg_left hnorm (by norm_num : (0 : ℝ) ≤ 2)]

/-- Weak H⁻¹ control of force differences in the H¹ topology of the states.
Only a uniform mixed Sobolev bound is needed on the two states. -/
theorem internalForce_dual_lipschitz {w : Fn 1} (hw : VeeAssumption w) :
    ∃ C ≥ 0, ∀ u v : Wf N 1, MemH12 u → MemH12 v →
      Summable (fun k => (1 + kSq k)⁻¹ * ‖(internalForce w u - internalForce w v) k‖ ^ 2) ∧
      (∑' k, (1 + kSq k)⁻¹ * ‖(internalForce w u - internalForce w v) k‖ ^ 2) ≤
        C * normHsSqN 1 (u - v) * (normH12Sq u + normH12Sq v) := by
  obtain ⟨C, hC, hb⟩ := ne_qPsi_dual (N := N) (by decide) hw
  refine ⟨2 * C, by positivity, fun u v hu hv => ?_⟩
  obtain ⟨hm, hnorm⟩ := hb u v hu hv
  obtain ⟨hp, hle⟩ := primitive_dual_bound (qPsi w u - qPsi w v) hm
  rw [primitive_sub] at hp hle
  exact ⟨hp, hle.trans (by simpa [mul_assoc] using
    mul_le_mul_of_nonneg_left hnorm (by norm_num : (0 : ℝ) ≤ 2))⟩

end DFT.Continuum.Torus.TimeDependent.Current.Ring
