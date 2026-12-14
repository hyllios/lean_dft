/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Lattice.Order.Links

/-!
# Identification of the two XXZ Hamiltonians

## Main results

* The rotation Hamiltonian differs from the free wall Hamiltonian only by
  the energy of the aligned exchange bonds.
-/
namespace QM.ManyBody.XXZ.Half
open QM.ManyBody.Ising QM.ManyBody.MerminWagner Matrix Finset Complex
noncomputable section
variable {N : ℕ}

def shiftEnergy (N : ℕ) (Δ : ℝ) : ℝ := (links N).card * ((1 + Δ) / 4)

lemma split_ham (N : ℕ) (Δ h : ℝ) :
    hamiltonian (spins N) J Δ h =
      -(∑ p ∈ links N, pair Δ p.1 p.2) - (h : ℂ) • ∑ x, (spins N).Z x := by
  have he : (∑ p ∈ links N, pair Δ p.1 p.2) =
      ∑ x : Vertex N, ∑ y : Vertex N, (J x y : ℂ) • pair Δ x y := by
    rw [links, sum_filter, Fintype.sum_prod_type]
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    unfold J
    by_cases h : across (edge x y) = y.val <;> simp [h]
  rw [hamiltonian, magnet, he]
  simp only [pair, smul_add, sum_add_distrib, Finset.smul_sum, smul_comm (Δ : ℂ)]
  abel

lemma pair_sum (Δ : ℝ) (a b : Basis N) :
    (∑ p ∈ links N, pair Δ p.1 p.2) a b =
    (shiftEnergy N Δ : ℂ) * (if a = b then 1 else 0) +
      (1 / 2 : ℂ) * hopping N a b - (1 + (Δ : ℂ)) / 2 *
        ((walls a.val \ walls (Ising.box N)).card : ℂ) * (if a = b then 1 else 0) := by
  let f (e : Edge) : ℂ := 1 / 2 * (if exchange e a.val = b.val then 1 else 0) -
    (1 + (Δ : ℂ)) / 2 * (if a = b then 1 else 0)
  rw [Matrix.sum_apply]
  have he (p : Vertex N × Vertex N) (hp : p ∈ links N) :
      pair Δ p.1 p.2 a b = (1 + (Δ : ℂ)) / 4 * (if a = b then 1 else 0) +
        if ¬ (p.1.val ∈ a.val ↔ p.2.val ∈ a.val) then f (edge p.1 p.2) else 0 := by
    have hu : across (edge p.1 p.2) = p.2.val := (mem_filter.mp hp).2
    have hn : p.1 ≠ p.2 := fun hh => diff (edge p.1 p.2)
      ((congrArg Subtype.val hh).trans hu.symm)
    rw [pair_entry Δ hn]
    by_cases hw : ¬ (p.1.val ∈ a.val ↔ p.2.val ∈ a.val)
    · rw [ite_eq_left hw, ite_eq_left hw]
      unfold f
      simp only [swap_toggle a hu hw, Subtype.val_inj]
    · simp only [ite_eq_right hw]
  rw [sum_congr rfl he, sum_add_distrib, link_sum a f, hop_internal]
  simp only [f, sum_sub_distrib, ← Finset.mul_sum, sum_const, nsmul_eq_mul, shiftEnergy,
    ofReal_sum, ofReal_mul, ofReal_natCast, ofReal_add, ofReal_div, ofReal_one,
    ofReal_ofNat, apply_ite Complex.ofReal, ofReal_zero]
  ring

lemma field_sum (a b : Basis N) :
    (∑ x, (spins N).Z x) a b = (totalZ a : ℂ) * (if a = b then 1 else 0) := by
  rw [Matrix.sum_apply, totalZ, sum_subtype (p := (· ∈ Ising.box N)) _ (fun _ => Iff.rfl),
    ofReal_sum, Finset.sum_mul]
  refine sum_congr rfl fun x _ => ?_
  change half (Z x) a b = _
  by_cases he : a = b
  · subst b; by_cases hx : x.val ∈ a.val <;> norm_num [half, Z, sign, hx]
  · simp [half, Z, he]

theorem identify (N : ℕ) (Δ h : ℝ) :
    hamiltonian (spins N) J Δ h =
      liftC (freeHamiltonian N Δ h - shiftEnergy N Δ • 1) := by
  ext a b
  rw [split_ham, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, pair_sum, field_sum]
  change _ = (((freeHamiltonian N Δ h - shiftEnergy N Δ • 1) a b : ℝ) : ℂ)
  simp only [freeHamiltonian, Matrix.sub_apply, Matrix.smul_apply, diagonal_apply,
    Matrix.one_apply, smul_eq_mul]
  split <;> push_cast <;> ring

end
end QM.ManyBody.XXZ.Half
