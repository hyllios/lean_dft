/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.HardCore.Reduction

/-!
# Product density matrices on the hard-core occupation basis

Use the Schur product theorem on the local kernels pulled back along
the occupation bits. Summing the diagonal factors over the other bits
then recovers each prescribed local density matrix.

## Main results

* `tensor_pos` and `tensor_trace` construct a density matrix.
* `tensor_reduced` recovers the local matrices, including their phases.
-/

namespace DFT.Lattice.Bridge.HardCore

noncomputable section
open Matrix QM.ManyBody Finset DFT.Scope
open scoped ComplexOrder

variable {L : ℕ}

def bits (L : ℕ) : Config L ≃ (Fin L → Fin 2) where
  toFun u i := if i ∈ u then 1 else 0
  invFun v := univ.filter fun i => v i = 1
  left_inv u := by ext i; simp
  right_inv v := by
    ext i
    simp only [mem_filter, mem_univ, true_and]
    generalize v i = b
    fin_cases b <;> simp

lemma bit (u : Config L) (i : Fin L) : bits L u i = if i ∈ u then 1 else 0 := rfl

def tensor (R : Fin L → Local) : FockOp L :=
  Matrix.of fun u v => ∏ i, R i (bits L u i) (bits L v i)

theorem tensor_pos {R : Fin L → Local} (h : ∀ i, (R i).PosSemidef) :
    (tensor R).PosSemidef := by
  suffices ∀ s : Finset (Fin L), (Matrix.of fun u v : Config L =>
      ∏ i ∈ s, R i (bits L u i) (bits L v i)).PosSemidef from this univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    have he := posSemidef_vecMulVec_self_star (fun _ : Config L => (1 : ℂ))
    convert he using 1
    ext u v
    simp [vecMulVec_apply]
  | @insert i s hi ih =>
    have hp := ((h i).submatrix (fun u => bits L u i)).hadamard ih
    convert hp using 1
    ext u v
    simp [hadamard_apply, prod_insert hi]

private lemma normalized (f : Fin L → Fin 2 → ℂ) (h : ∀ i, ∑ b, f i b = 1) :
    (∑ u : Config L, ∏ i, f i (bits L u i)) = 1 := by
  rw [(bits L).sum_comp (fun v => ∏ i, f i (v i)), ← Fintype.prod_sum]
  simp [h]

theorem tensor_trace {R : Fin L → Local} (h : ∀ i, (R i).trace = 1) :
    (tensor R).trace = 1 :=
  normalized (fun i b => R i b b) h

private lemma others {R : Fin L → Local} (h : ∀ i, (R i).trace = 1) (i : Fin L) :
    (∑ u ∈ emptyAt i, ∏ j ∈ univ.erase i, R j (bits L u j) (bits L u j)) = 1 := by
  let f (j : Fin L) (b : Fin 2) : ℂ :=
    if j = i then if b = 0 then 1 else 0 else R j b b
  have hf (j : Fin L) : ∑ b, f j b = 1 := by
    by_cases hj : j = i
    · simp [f, hj]
    · simpa [f, hj, trace, Matrix.diag] using h j
  rw [← normalized f hf, emptyAt, sum_filter]
  apply sum_congr rfl
  intro u _
  rw [← mul_prod_erase _ _ (mem_univ i)]
  have he : ∏ j ∈ univ.erase i, f j (bits L u j) =
      ∏ j ∈ univ.erase i, R j (bits L u j) (bits L u j) :=
    prod_congr rfl fun j hj => by simp [f, (mem_erase.mp hj).1]
  rw [he]
  by_cases hu : i ∈ u <;> simp [f, bit, hu]

theorem tensor_reduced {R : Fin L → Local} (h : ∀ i, (R i).trace = 1) (i : Fin L) :
    reduced (tensor R) i = R i := by
  ext j k
  rw [reduced, Matrix.sum_apply]
  conv_rhs => rw [← mul_one (R i j k), ← others h i, Finset.mul_sum]
  apply sum_congr rfl
  intro u hu
  have hi := (mem_filter.mp hu).2
  have hb (l : Fin 2) : bits L (![u,insert i u] l) i = l := by
    fin_cases l <;> simp [bit,hi]
  have ho (l : Fin 2) (p : Fin L) (hp : p ≠ i) :
      bits L (![u,insert i u] l) p = bits L u p := by
    fin_cases l <;> simp [bit,hp]
  rw [submatrix_apply, tensor, Matrix.of_apply, ← mul_prod_erase _ _ (mem_univ i), hb, hb]
  congr 1
  exact prod_congr rfl fun p hp => by rw [ho _ p (mem_erase.mp hp).1, ho _ p (mem_erase.mp hp).1]

end

end DFT.Lattice.Bridge.HardCore
