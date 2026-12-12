/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import ForMathlib.Analysis.Sobolev.CompactLipschitz
import QM.Schrodinger.HVZ.FermionicFormDomain

/-!
# Compactly supported Lipschitz tests for molecular H¹ wavefunctions

The weak integration-by-parts identity extends from Schwartz tests to compact
Lipschitz tests by approximation in the Fourier Sobolev norm.
-/

namespace QM.Schrodinger.HVZ
open QuantumMechanics QuantumMechanics.SpaceDQuantumSystem SpaceDHilbertSpace
open MeasureTheory SchwartzMap Filter Topology
open scoped ComplexConjugate NNReal

/-- The L² weak derivative of a compactly supported Lipschitz function. -/
lemma isFormDerivative_of_compact_lipschitz {d : ℕ} {f : Space d → ℝ} {K : ℝ≥0} (h : LipschitzWith K f) (hc : HasCompactSupport f)
    (i : Fin d) :
    let hf := (h.continuous.memLp_of_hasCompactSupport (μ := volume) (p := 2) hc).ofReal (K := ℂ)
    let hd := (h.memLp_directional_fderiv hc (Space.basis i)).ofReal (K := ℂ)
    IsFormDerivative (hf.toLp _) i (hd.toLp _) := by
  intro hf hd θ
  rw [inner_schwartzIncl_eq, inner_schwartzIncl_eq]
  have a := congrArg (conj : ℂ → ℂ) (h.integral_schwartz_direction hc (Space.basis i) θ)
  rw [map_neg, ← integral_conj, ← integral_conj] at a
  convert a using 1
  · apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx,dB_apply, RCLike.real_smul_eq_coe_mul, map_mul]
    change _ = conj (Complex.ofReal _) * _
    rw [Complex.conj_ofReal,mul_comm]; rfl
  · congr 1
    apply integral_congr_ae
    filter_upwards [hd.coeFn_toLp] with x hx
    rw [hx,RCLike.real_smul_eq_coe_mul, map_mul]
    change _ = conj (Complex.ofReal _) * _
    rw [Complex.conj_ofReal,mul_comm]; rfl

/-- Test the weak derivative of an H¹ state against another H¹ state. -/
lemma inner_formDerivative {d : ℕ} {u w : SpaceDHilbertSpace d}
    (hu : u ∈ SobolevSubmodule d 1) (hw : w ∈ SobolevSubmodule d 1) (i : Fin d) :
    inner ℂ (formDerivative hw i) u = -inner ℂ w (formDerivative hu i) := by
  obtain ⟨g,b,hg,hx⟩ := exists_formSmooth_tendsto hw
  obtain ⟨v,hv,hl⟩ := smooth_derivatives hg hx i
  rw [hv.unique (exists_formDerivative hw i).choose_spec] at hl
  apply tendsto_nhds_unique (hl.inner tendsto_const_nhds)
  exact (hx.inner (tendsto_const_nhds (x := formDerivative hu i))).neg.congr
    fun n => ((exists_formDerivative hu i).choose_spec (formSmooth (g n))).symm

end QM.Schrodinger.HVZ
