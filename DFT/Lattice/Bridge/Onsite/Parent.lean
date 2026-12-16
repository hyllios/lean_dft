/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Onsite.SourceOperator

/-!
# Realization at fixed hopping by purely onsite sources

A scalar shift relates the explicit physical Hamiltonian to a
positive penalty with simple kernel. The intersite anomalous
expectation is nonzero even though its conjugate source vanishes.

## Main results

* `fixed_hopping` realizes the completion at every positive hopping.
-/

namespace DFT.Lattice.Bridge.Onsite

noncomputable section
open Matrix QM.ManyBody PairedSites Nambu
open scoped ComplexOrder

private lemma shift_eq {H K : FockOp 4} (hq : QuadraticFermion H) (hk : QuadraticFermion K)
    (hh : H.IsHermitian) (hh' : K.IsHermitian) (he : generator H = generator K) :
    ∃ e : ℝ, H - e • (1 : FockOp 4) = K := by
  obtain ⟨a,ha⟩ := reconstruct hq
  obtain ⟨b,hb⟩ := reconstruct hk
  have hd : H - K = (a-b) • (1 : FockOp 4) := by
    rw [ha,hb,he,sub_smul]
    abel
  have hc := (hh.sub hh').eq
  rw [hd, conjTranspose_smul, conjTranspose_one] at hc
  have hr : ((a-b).re : ℂ) = a-b := by
    apply Complex.conj_eq_iff_re.mp
    simpa [Complex.star_def] using congrFun (congrFun hc ∅) ∅
  refine ⟨(a-b).re, ?_⟩
  rw [← Complex.coe_smul, hr, ← hd, sub_sub_cancel]

theorem fixed_hopping {t : ℝ} (ht : 0 < t) :
    ∃ (e : ℝ) (Ψ : Fock 4) (U : Doubled), SimpleBottom (t • model) e Ψ ∧
      IsBogoliubovVacuum Ψ U ∧ rdm1 Ψ = γFit ∧ pairingMatrix (fockDensity Ψ) = αFit := by
  have h := completion.1
  obtain ⟨K,Ψ,hq,hp,hk,hu,hG,hx,hs⟩ :=
    weighted_parent h.selfadjoint h.idem h.compatible (weight_pos.smul ht)
      (by intro i j; simp only [Matrix.smul_apply, ← weight_even i j])
      (by rw [Matrix.smul_mul, Matrix.mul_smul,
        ← show fit = nambuMatrix γFit αFit from rfl, weight_commutes])
  have hg : generator (t • model) = generator K := by
    rw [← Complex.coe_smul, map_smul, Complex.coe_smul, local_generator, hk,
      Matrix.mul_smul, ← weighted_blocks, fit]
  obtain ⟨e,he⟩ := shift_eq (model_quad.smul_real t) hq
    (model_herm.smul (by simp [IsSelfAdjoint])) hp.isHermitian hg
  have hf (x : Finset (Fin 4) → ℂ) : (t • model) *ᵥ x = e • x ↔ K *ᵥ x = 0 := by
    rw [← he, sub_mulVec, smul_mulVec, smul_mulVec, one_mulVec, sub_eq_zero]
  obtain ⟨U,hv⟩ := hq.vacuum (e := 0) hu (by simpa using hx) (by simpa using hp)
    (by simpa using hs)
  rw [generalizedRDM_blocks hu,nambuMatrix,nambuMatrix,fromBlocks_inj] at hG
  exact ⟨e,Ψ,U,⟨hu,(hf _).mpr hx,he.symm ▸ hp,fun y hy => hs y ((hf y).mp hy)⟩,
    hv,hG.1,hG.2.2.1⟩

end

end DFT.Lattice.Bridge.Onsite
