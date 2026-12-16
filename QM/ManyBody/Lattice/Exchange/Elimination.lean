/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Lattice.Exchange.Bond

/-!
# The effective Heisenberg quadratic form

The coefficient of minus the inverse interaction is a sum of singlet
projectors. Each undirected edge contributes four times the square of
its hopping. Only the cubic cancellation needs bipartiteness.

## Main results

* `second_order` identifies the spin Hamiltonian as a quadratic form.
* `third_order` proves exact cancellation on bipartite clusters.
-/

namespace QM.ManyBody.Exchange

noncomputable section
open Matrix Finset
open scoped InnerProductSpace

variable {M : ℕ}

def exchange (t : Bonds M) : Op M :=
  ∑ i, ∑ j, (2*(t i j : ℂ)^2) • singlet i j

variable {q p : State M} {t : Bonds M} {A : Finset (Fin M)}

theorem first_order (hq : Single q) (hp : Single p) (h0 : ∀ i, t i i = 0) :
    ⟪q, toFockCLM (kinetic t) p⟫_ℂ = 0 := by
  change entry q p (kinetic t) = 0
  simp only [kinetic,map_sum,map_smul]
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
  by_cases hij : i = j
  · subst j
    simp [h0]
  · rw [no_single hq hp hij,smul_zero]

lemma return_sum (hq : Single q) (hp : Single p) {i j : Fin M} (h : i ≠ j) :
    entry q p (transfer i j * kinetic t) =
      (t j i : ℂ) • entry q p ((2 : ℂ) • singlet i j) := by
  simp only [kinetic,Finset.mul_sum,mul_smul_comm,map_sum,map_smul]
  rw [sum_eq_single j]
  · rw [sum_eq_single i]
    · have he : entry q p (transfer i j * transfer j i) =
          entry q p ((2 : ℂ) • singlet i j) :=
        congrArg (fun x => ⟪q,x⟫_ℂ) (bond_action h hp)
      rw [he,map_smul]
    · intro l _ hl
      rw [show entry q p (transfer i j * transfer j l) = 0 by
        by_contra hn
        exact hl (return_pair hq hp h hn).2,smul_zero]
    · simp
  · intro k _ hk
    refine sum_eq_zero fun l _ => ?_
    rw [show entry q p (transfer i j * transfer k l) = 0 by
      by_contra hn
      exact hk (return_pair hq hp h hn).1,smul_zero]
  · simp

theorem second_order (hq : Single q) (hp : Single p) (ht : t.IsSymm)
    (h0 : ∀ i, t i i = 0) :
    ⟪toFockCLM (kinetic t) q,toFockCLM (kinetic t) p⟫_ℂ = entry q p (exchange t) := by
  have he := entry_prod (kinetic t) (kinetic t) q p
  rw [(kinetic_hermitian ht).eq] at he
  rw [← he,exchange,kinetic,Finset.sum_mul,map_sum,map_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [Finset.sum_mul,smul_mul_assoc,map_sum,map_smul]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : i = j
  · subst j
    simp [h0]
  · rw [← kinetic,return_sum hq hp h,show t j i = t i j from congrFun (congrFun ht.eq i) j,
      map_smul,smul_smul,smul_smul]
    ring_nf

theorem third_order (hq : Single q) (hp : Single p) (ht : t.IsSymm) (ha : Crosses t A) :
    ⟪toFockCLM (kinetic t) q,toFockCLM (kinetic t) (toFockCLM (kinetic t) p)⟫_ℂ = 0 := by
  have he := entry_prod (kinetic t) (kinetic t * kinetic t) q p
  rw [(kinetic_hermitian ht).eq,apply_prod] at he
  rw [← he]
  simp only [kinetic,Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,map_sum,map_smul]
  refine sum_eq_zero fun m _ => sum_eq_zero fun n _ => ?_
  by_cases hmn : t m n = 0
  · simp [hmn]
  refine smul_eq_zero_of_right _ (sum_eq_zero fun k _ => sum_eq_zero fun l _ => ?_)
  by_cases hkl : t k l = 0
  · simp [hkl]
  refine smul_eq_zero_of_right _ (sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_)
  by_cases hij : t i j = 0
  · simp [hij]
  rw [no_triangle hq hp (ha _ _ hij) (ha _ _ hkl) (ha _ _ hmn),smul_zero]

end

end QM.ManyBody.Exchange
