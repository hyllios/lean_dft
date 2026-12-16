/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Onsite.LocalData
import QM.Green.Thermal
import QM.ManyBody.Pairing.ThermalGenerator

/-!
# The Fermi function of the doubled generator

Invert the logarithmic relation in the Nambu thermal theorem.
A left eigenspace can then be evaluated without choosing a
basis in any degenerate level.

## Main results

* `thermal_matrix` evaluates the generalized density.
* `left_cfc` evaluates a function on a matrix of left eigenvectors.
-/

namespace DFT.Lattice.Bridge.Staggered

noncomputable section
open Matrix QM.ManyBody PairedSites Onsite
open scoped ComplexOrder
open Nambu QM.Green QM.Finite
open scoped Matrix.Norms.L2Operator

lemma flip_fermi (β x : ℝ) : fermi β 0 (-x) = 1 - fermi β 0 x := by
  simp only [fermi,sub_zero,mul_neg,Real.exp_neg]
  field_simp
  ring

lemma thermal_matrix {β : ℝ} (hb : 0 < β) {H : FockOp 4} (hh : H.IsHermitian)
    (hq : QuadraticFermion H) :
    generalizedRDM (gibbs H β) = cfc (fermi β 0) (generator H) := by
  let G := generalizedRDM (gibbs H β)
  have hc : Compatible G := compatible (trace_gibbs hh β)
  have hp : G.PosDef := strict_lower (gibbs_posDef hh β)
  have hf : (spectrum ℝ G).Finite := by
    rw [hp.isHermitian.spectrum_real_eq_range_eigenvalues]
    exact Set.finite_range _
  rw [functional_calculus hh hq hb]
  change G = cfc (fermi β 0) (cfc (level β) G)
  have hcont : Continuous (fermi β 0) := by unfold fermi; fun_prop (disch := intro; positivity)
  rw [← cfc_comp _ _ _ hp.isHermitian.isSelfAdjoint hcont.continuousOn (hf.continuousOn _)]
  conv_lhs => rw [← cfc_id ℝ G hp.isHermitian.isSelfAdjoint]
  apply cfc_congr
  intro p h
  rw [hp.isHermitian.spectrum_real_eq_range_eigenvalues] at h
  obtain ⟨i,rfl⟩ := h
  obtain ⟨ha,hb'⟩ := occupations hp hc i
  change hp.isHermitian.eigenvalues i = fermi β 0 (level β (hp.isHermitian.eigenvalues i))
  simp only [fermi,level,sub_zero,mul_div_cancel₀ _ hb.ne',
    Real.exp_log (div_pos (sub_pos.mpr hb') ha)]
  field_simp
  ring

lemma left_cfc {P B : Doubled} {e : ℝ} (hh : B.IsHermitian)
    (he : P * B = (e : ℂ) • P) (f : ℝ → ℝ) :
    P * cfc f B = (f e : ℂ) • P := by
  let V : Doubled := hh.eigenvectorUnitary
  have hv : V * Vᴴ = 1 := mem_unitaryGroup_iff.mp hh.eigenvectorUnitary.property
  have hd : B * V = V * diagonal (fun i => (hh.eigenvalues i : ℂ)) := by
    ext i j
    rw [Matrix.mul_apply,Matrix.mul_diagonal,mul_comm]
    exact eigenbasis hh j i
  have hh' (i j : Fin 4 ⊕ Fin 4) :
      (P*V) i j * (hh.eigenvalues j : ℂ) = e * (P*V) i j := by
    have h : P * V * diagonal (fun k => (hh.eigenvalues k : ℂ)) = (e : ℂ) • (P * V) := by
      rw [Matrix.mul_assoc,← hd,← Matrix.mul_assoc,he,Matrix.smul_mul]
    simpa only [Matrix.mul_diagonal,Matrix.smul_apply,smul_eq_mul] using congrFun (congrFun h i) j
  have hk : P * V * diagonal (fun i => (f (hh.eigenvalues i) : ℂ)) = (f e : ℂ) • (P * V) := by
    ext i j
    rw [Matrix.mul_diagonal,Matrix.smul_apply,smul_eq_mul,mul_comm]
    by_cases hz : (P*V) i j = 0
    · simp [hz]
    have h := hh' i j
    rw [mul_comm] at h
    rw [Complex.ofReal_injective (mul_right_cancel₀ hz h)]
  rw [hh.cfc_eq]
  change P * (V * diagonal (fun i => (f (hh.eigenvalues i) : ℂ)) * Vᴴ) = _
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hk,Matrix.smul_mul,Matrix.mul_assoc,hv,Matrix.mul_one]

end

end DFT.Lattice.Bridge.Staggered
