/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.GroundState.OrbitalMultiplier
import DFT.Continuum.Line.GroundState.Sine.OneD

/-!
# Periodic orbitals for real distributional potentials

## Main results

* `exists_periodic_orbitals` gives a complete real eigenbasis for the periodic
  one-body form, including the variational lower bound at every spectral cutoff.
-/

noncomputable section

namespace DFT.Continuum.Torus.GroundState

open Set MeasureTheory SturmLiouville Filter Topology
open DFT.Continuum.Line.GroundState DFT.Continuum.Line.GroundState.Sine
open scoped InnerProductSpace

private lemma periodic_dense : DenseRange (JE.comp periodicSpace.subtypeL) := by
  let J := JE.comp periodicSpace.subtypeL
  have hsub : Submodule.span ℝ (range sb) ≤ LinearMap.range J.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    have hreg : H1N (sn (k + 1)) := h1N_of_C1 (by unfold sn; fun_prop)
    have ht : sn (k + 1) 1 = sn (k + 1) 0 := by
      simpa [sn, mul_comm Real.pi] using
        (congrArg (fun y : ℝ => Real.sqrt 2 * y) (Real.sin_nat_mul_pi (k + 1)))
    refine ⟨periodicRep hreg ht, ?_⟩
    rw [sb_apply]
    apply Lp.ext
    filter_upwards [JE_ae (periodicRep hreg ht).val, toHL_ae (continuous_sn (k + 1)),
      ae_restrict_mem measurableSet_Ioo] with x hx hy hI
    exact hx.trans ((periodicRep_eval _ _ (Ioo_subset_Icc_self hI)).trans hy.symm)
  exact (Submodule.dense_iff_topologicalClosure_eq_top.mpr sb.dense_span).mono hsub

/-- With periodic boundary conditions every real H⁻¹ potential has discrete one-body
spectrum. The cutoff inequality includes partially filled and degenerate levels. -/
theorem exists_periodic_orbitals (v : RingDual) :
    ∃ (φ : ℕ → periodicSpace) (lam : ℕ → ℝ) (b : HilbertBasis ℕ ℝ HL),
      Monotone lam ∧ Tendsto lam atTop atTop ∧ (∀ k, JE (φ k).val = b k) ∧
      (∀ k (g : periodicSpace), ⟪(φ k).val.snd, g.val.snd⟫_ℝ + v (periodicProduct (φ k) g) =
        lam k * ⟪b k, JE g.val⟫_ℝ) ∧
      ∀ N (g : periodicSpace),
        ∑ j ∈ Finset.range N, lam j * ⟪b j, JE g.val⟫_ℝ ^ 2 +
          lam N * (‖JE g.val‖ ^ 2 - ∑ j ∈ Finset.range N, ⟪b j, JE g.val⟫_ℝ ^ 2) ≤
          ‖g.val.snd‖ ^ 2 + v (periodicProduct g g) := by
  let : CompleteSpace periodicSpace :=
    ((deltaH ⟨1, by simp⟩ - deltaH ⟨0, by simp⟩).isClosed_ker).isComplete.completeSpace_coe
  obtain ⟨w, hw, -⟩ := exists_extension_norm_eq periodicSpace v
  let q := (qvE w).bilinearComp periodicSpace.subtypeL periodicSpace.subtypeL
  let J := JE.comp periodicSpace.subtypeL
  have he (a h : periodicSpace) : q a h = ⟪a.val.snd, h.val.snd⟫_ℝ + v (periodicProduct a h) := by
    change qvE w a.val h.val = _
    rw [qvE_apply, ← hw (periodicProduct a h)]
    rfl
  obtain ⟨φ, lam, b, hm, ht, hJ, hq, hb⟩ := exists_formEigenbasis (J := J) (q := q)
    not_finiteDimensional_HL (isCompactOperator_JE.comp_clm periodicSpace.subtypeL)
    (JE_injective.comp Subtype.val_injective) periodic_dense (fun a h => qvE_symm w a.val h.val)
    (by norm_num : (0 : ℝ) < 2 / 5) (fun a => qvE_coercive w a.val)
  refine ⟨φ, lam, b, hm, ht, hJ, fun k g => ?_, fun N g => ?_⟩
  · rw [← he, hq, ← hJ]
    rfl
  · simpa only [he, real_inner_self_eq_norm_sq, J, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply] using hb N g

end DFT.Continuum.Torus.GroundState
