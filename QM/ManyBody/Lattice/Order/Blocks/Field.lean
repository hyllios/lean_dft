/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Lattice.Order.Free

/-!
# Longitudinal fields in a free XXZ box

## Main results

* Exchange conserves the total spin along the easy axis.
* `field_weight` expresses each diagonal Gibbs weight at field h as its
  zero-field value multiplied by the corresponding scalar exponential.
-/

namespace QM.ManyBody.XXZ.Blocks
open QM.ManyBody.Ising Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
noncomputable section

variable {N : ℕ}

def fieldGen (N : ℕ) (β Δ h : ℝ) := (-β) • freeHamiltonian N Δ h

lemma field_symm (N : ℕ) (β Δ h : ℝ) : (fieldGen N β Δ h).IsSymm :=
  (free_symm N Δ h).smul _

lemma field_off (N : ℕ) (hb : 0 ≤ β) (Δ h : ℝ) : positiveOff (fieldGen N β Δ h) := by
  intro i j hij
  have he : fieldGen N β Δ h i j = generator N β Δ i j := by
    simp [fieldGen, freeHamiltonian, generator, pinned, hij]
  rw [he]
  exact gen_off hb N Δ i j hij

def fieldZ (N : ℕ) (β Δ h : ℝ) := trace (exp (fieldGen N β Δ h))

lemma field_pos (N : ℕ) (β Δ h : ℝ) : 0 < fieldZ N β Δ h := by
  let : Nonempty (Basis N) := ⟨plus N⟩
  exact trace_positive _ (field_symm N β Δ h)

lemma totalZ_count (a : Basis N) :
    totalZ a = (Ising.box N).card / (2 : ℝ) - a.val.card := by
  have he : (Ising.box N).filter (· ∈ a.val) = a.val := by
    ext x
    exact mem_filter.trans (and_iff_right_of_imp fun hx => mem_powerset.mp a.property hx)
  rw [totalZ, sum_sub_distrib, ← sum_filter, he, sum_const, sum_const, nsmul_eq_mul,
    nsmul_eq_mul]
  ring

/-- The diagonal of any function of particle number commutes with the exchange. -/
lemma commute_number (β Δ : ℝ) (v : Basis N → ℝ)
    (hv : ∀ a b : Basis N, a.val.card = b.val.card → v a = v b) :
    Commute (diagonal v) (fieldGen N β Δ 0) := by
  change diagonal v * fieldGen N β Δ 0 = fieldGen N β Δ 0 * diagonal v
  ext i j
  rw [diagonal_mul, mul_diagonal]
  by_cases hij : i = j
  · subst j; exact mul_comm _ _
  by_cases hh : hopping N i j = 0
  · simp [fieldGen, freeHamiltonian, hij, hh]
  obtain ⟨e, _, he⟩ := exists_ne_zero_of_sum_ne_zero hh
  have hu : exchange e i.val = j.val := by by_contra hn; simp [hn] at he
  rw [hv i j (by rw [← hu, exchange, card_image_of_injective _ (Equiv.swap _ _).injective]),
    mul_comm]

lemma field_split (N : ℕ) (β Δ h : ℝ) :
    fieldGen N β Δ h = diagonal (fun a => β * h * totalZ a) + fieldGen N β Δ 0 := by
  ext i j
  simp only [fieldGen, freeHamiltonian, Matrix.add_apply, Matrix.smul_apply,
    Matrix.sub_apply, diagonal_apply, smul_eq_mul]
  split <;> subst_vars <;> ring

/-- On each fixed-particle sector the field is a scalar. -/
theorem field_weight (β Δ h : ℝ) (a : Basis N) :
    exp (fieldGen N β Δ h) a a =
      Real.exp (β * h * totalZ a) * exp (fieldGen N β Δ 0) a a := by
  let v (b : Basis N) := β * h * totalZ b
  have he : fieldGen N β Δ h = diagonal v + fieldGen N β Δ 0 := field_split N β Δ h
  have hc := commute_number β Δ v (fun a b hab => by simp [v, totalZ_count, hab])
  rw [he, Matrix.exp_add_of_commute _ _ hc, Matrix.exp_diagonal, diagonal_mul, Pi.coe_exp,
    ← Real.exp_eq_exp_ℝ]

end
end QM.ManyBody.XXZ.Blocks
