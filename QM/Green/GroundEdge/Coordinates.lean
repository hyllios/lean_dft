/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.Green.FixedInteraction

/-!
# Coordinates of one-particle states

## Main results

* `orbital_rdm` expresses the density of a one-particle state as an outer product.
* `addition_mem_orbitalSpan` localizes a threshold addition amplitude in orbital space.
-/

namespace QM.Green
open Matrix Complex QM.ManyBody

variable {M : ℕ}

/-- The coefficients of the single-occupancy configurations. -/
def orbital : Fock M →ₗ[ℂ] (Fin M → ℂ) where
  toFun ψ i := ψ {i}
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma ann_empty (i : Fin M) (ψ : Fock M) : annOp i ψ ∅ = orbital ψ i := by
  change (ann i *ᵥ ψ.ofLp) ∅ = ψ {i}
  simp [ann_mulVec, jwSign, below]

lemma ann_eq_orbital_vacuum {ψ : Fock M} (hn : IsNState 1 ψ) (i : Fin M) :
    annOp i ψ = orbital ψ i • vacuum := by
  ext s
  by_cases hs : s = ∅
  · subst s; simp [ann_empty, vacuum]
  · rw [annOp_apply_eq_zero (fun t ht => isNState_apply_eq_zero hn ht) i
        (by simpa using hs : s.card + 1 ≠ 1)]
    simp [vacuum, hs]

lemma orbital_rdm {ψ : Fock M} (hn : IsNState 1 ψ) :
    (rdm1 ψ)ᵀ = vecMulVec (orbital ψ) (star (orbital ψ)) := by
  ext i j
  change inner ℂ ψ (creOp j (annOp i ψ)) = _
  rw [inner_creOp, ann_eq_orbital_vacuum hn, ann_eq_orbital_vacuum hn,
    inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, isNState_vacuum.1]
  simp [vecMulVec_apply, mul_comm]

lemma inner_orbital {ψ : Fock M} (hn : IsNState 1 ψ) (φ : Fock M) :
    inner ℂ ψ φ = ∑ i, star (orbital ψ i) * orbital φ i := by
  let P := fun s : Finset (Fin M) => s.card = 0 + 1
  have rep : ψ = sectorVec P (fun a => ψ a.val) := by
    ext s
    by_cases hs : P s
    · simp [sectorVec_apply, hs]
    · simp [sectorVec_apply, hs, isNState_apply_eq_zero hn hs]
  conv_lhs => rw [rep, inner_sectorVec]
  exact (singletonEquiv.symm.sum_comp (fun a => star (ψ a.val) * φ a.val)).symm

lemma addition_mem_orbitalSpan {ψ φ : Fock M} (hn : IsNState 1 ψ)
    {S : Submodule ℂ (Fock M)} (hφ : ∀ i, annOp i φ ∈ S) :
    (fun i => star (inner ℂ φ (creOp i ψ))) ∈ S.map orbital := by
  have hv : (fun i => star (inner ℂ φ (creOp i ψ))) =
      ∑ j, (-star (orbital ψ j)) • orbital (annOp j φ) := by
    funext i
    rw [inner_creOp, Complex.star_def, inner_conj_symm, inner_orbital hn]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, neg_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [← ann_empty j (annOp i φ), annOp_annOp, ← ann_empty i (annOp j φ)]
    simp
  rw [hv]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ⟨_, hφ j, rfl⟩

end QM.Green
