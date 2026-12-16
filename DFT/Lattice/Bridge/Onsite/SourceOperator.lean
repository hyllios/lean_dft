/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Onsite.Fields
import DFT.Lattice.Bridge.PairingStability
import QM.ManyBody.Pairing.WeightedParent

/-!
# The four-mode Hamiltonian with local sources only

Use the convention that a real pair source multiplies the sum
of the down-up annihilator and its adjoint.

## Main results

* `local_generator` computes the generator in the doubled field.
-/

namespace DFT.Lattice.Bridge.Onsite

noncomputable section
open Matrix QM.ManyBody PairedSites Nambu

def model : FockOp 4 :=
  hop + (vA : ℂ) • countA + (vB : ℂ) • countB +
    (source : ℂ) • (pairA + pairAᴴ + (pairB + pairBᴴ))

lemma model_quad : QuadraticFermion model := by
  have h : QuadraticFermion (cre (0 : Fin 4) * ann 2 + cre 1 * ann 3) :=
    .add (.normal _ _) (.normal _ _)
  have a : QuadraticFermion pairA := .anomalous _ _
  have b : QuadraticFermion pairB := .anomalous _ _
  exact .add (.add (.add (.neg (.add h h.adjoint)) (.smul _ (.add (.normal _ _) (.normal _ _))))
    (.smul _ (.add (.normal _ _) (.normal _ _))))
    (.smul _ (.add (.add a a.adjoint) (.add b b.adjoint)))

lemma model_herm : model.IsHermitian := by
  have hn (i : Fin 4) : (num i)ᴴ = num i := by
    simp [num, ann]
  simp only [model, IsHermitian, conjTranspose_add, hop_hermitian.eq, conjTranspose_smul,
    countA, countB, hn, conjTranspose_conjTranspose, Complex.conj_ofReal, Complex.star_def]
  rw [add_comm pairAᴴ, add_comm pairBᴴ]

set_option maxHeartbeats 1600000 in -- heartbeats: expand all twelve bilinears in four blocks.
theorem local_generator : generator model = target := by
  have ha (k : Fin 4) : ann k = doubledField (.inl k) := rfl
  have hc (k : Fin 4) : cre k = doubledField (.inr k) := rfl
  ext i j
  cases i with | inl i | inr i =>
    cases j with | inl j | inr j =>
      simp only [model, hop, countA, countB, num, pairA, pairB, ha, hc, conjTranspose_add,
        conjTranspose_mul, adj, map_add, map_neg, map_smul, Matrix.add_apply, Matrix.neg_apply,
        Matrix.smul_apply, smul_eq_mul, generator_pair, Sum.swap_inl, Sum.swap_inr,
        Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ↓reduceIte, sub_zero, sub_self,
        add_zero, zero_add, target, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
        fromBlocks_apply₂₁, fromBlocks_apply₂₂, conjTranspose_apply]
      fin_cases i <;> fin_cases j <;> norm_num [kinetic, gap, normal, anomalous]

end

end DFT.Lattice.Bridge.Onsite
