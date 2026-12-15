/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Marginal

/-!
# Adjoining an orbital to an antisymmetric continuum state

## Main results

* `exchange_bound` bounds one exchange overlap by antisymmetrizing
  the additional coordinate against all the old ones.
-/

namespace QM.ManyBody.LiebThirring
open MeasureTheory Marginal Equiv
open scoped RealInnerProductSpace
noncomputable section

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ] {m : ℕ}

lemma permuting (μ : Measure X) [SigmaFinite μ] (σ : Perm (Fin m)) :
    MeasurePreserving (fun x : Fin m → X => x ∘ σ) (configMeasure μ m) (configMeasure μ m) := by
  have he : (fun x : Fin m → X => x ∘ σ) =
      MeasurableEquiv.piCongrLeft (fun _ => X) σ.symm := by
    funext x i
    have hh := MeasurableEquiv.piCongrLeft_apply_apply σ.symm (β := fun _ => X) x (σ i)
    simpa using hh.symm
  rw [he]
  exact measurePreserving_piCongrLeft (fun _ => μ) σ.symm

def action (σ : Perm (Fin m)) :
    ConfigL2 μ m →ₗᵢ[ℝ] ConfigL2 μ m :=
  Lp.compMeasurePreservingₗᵢ ℝ _ (permuting μ σ)

lemma action_ae (σ : Perm (Fin m)) (u : ConfigL2 μ m) :
    ⇑(action σ u) =ᵐ[configMeasure μ m] fun x => u (x ∘ σ) :=
  Lp.coeFn_compMeasurePreserving u (permuting μ σ)

lemma action_mul (σ τ : Perm (Fin m)) (u : ConfigL2 μ m) :
    action σ (action τ u) = action (σ * τ) u := by
  apply Lp.ext
  filter_upwards [action_ae σ (action τ u), action_ae (σ * τ) u,
    (permuting μ σ).quasiMeasurePreserving.ae_eq_comp (action_ae τ u)] with x he hf hg
  exact he.trans (hg.trans hf.symm)

def exchange (i j : Fin m) : ConfigL2 μ m →ₗᵢ[ℝ] ConfigL2 μ m := action (swap i j)

lemma involution (i j : Fin m) (u : ConfigL2 μ m) : exchange i j (exchange i j u) = u := by
  rw [exchange, action_mul, swap_mul_self]
  exact Lp.ext (action_ae 1 u)

lemma move (i j : Fin m) (u v : ConfigL2 μ m) :
    ⟪exchange i j u, v⟫ = ⟪u, exchange i j v⟫ := by
  rw [← (exchange i j).inner_map_map u (exchange i j v), involution]

private lemma cross {i j : Fin (m + 1)} (hi : i ≠ 0) (hij : i ≠ j)
    (u : ConfigL2 μ (m + 1)) :
    exchange 0 i (exchange 0 j u) = exchange 0 j (exchange i j u) := by
  rw [exchange, exchange, exchange, action_mul, action_mul]
  have he := swap_mul_swap_mul_swap (x := i) (y := 0) (z := j) hi hij
  rw [swap_comm i 0, swap_comm j i] at he
  congr 2
  rw [← he, ← mul_assoc, ← mul_assoc, swap_mul_self, one_mul]

variable {n : ℕ} {u : ConfigL2 μ (n + 1)}

def TailSkew (u : ConfigL2 μ (n + 1)) :=
  ∀ i j : Fin n, i ≠ j → exchange i.succ j.succ u = -u

private lemma same (hu : TailSkew u) (i j : Fin n) :
    ⟪u, exchange 0 i.succ u⟫ = ⟪u, exchange 0 j.succ u⟫ := by
  by_cases h : i = j
  · rw [h]
  have he := swap_mul_swap_mul_swap (x := (0 : Fin (n + 1))) (y := i.succ) (z := j.succ)
    (Fin.succ_ne_zero _).symm (Fin.succ_ne_zero _).symm
  rw [swap_comm j.succ 0] at he
  have hh : exchange i.succ j.succ (exchange 0 i.succ (exchange i.succ j.succ u)) =
      exchange 0 j.succ u := by
    simp only [exchange, action_mul, ← mul_assoc, he]
  rw [← hh, ← move i.succ j.succ, hu i j h, map_neg, inner_neg_left, inner_neg_right, neg_neg]

private def alt (u : ConfigL2 μ (n + 1)) := u - ∑ i : Fin n, exchange 0 i.succ u

private lemma swap_alt (hu : TailSkew u) (i : Fin n) :
    exchange 0 i.succ (alt u) = -alt u := by
  have hh (j : Fin n) : exchange 0 i.succ (exchange 0 j.succ u) =
      (if j = i then u + exchange 0 i.succ u else 0) - exchange 0 j.succ u := by
    by_cases hj : j = i
    · subst j
      simp [involution]
    rw [cross (Fin.succ_ne_zero i) (fun h => hj (Fin.succ_injective n h.symm)),
      hu i j (Ne.symm hj), map_neg, ite_eq_right hj, zero_sub]
  rw [alt, map_sub, map_sum]
  simp_rw [hh, Finset.sum_sub_distrib]
  rw [Finset.sum_ite_eq' _ i, ite_eq_left (Finset.mem_univ _)]
  abel

theorem exchange_bound (hu : TailSkew u) (i : Fin n) :
    (n : ℝ) * ⟪u, exchange 0 i.succ u⟫ ≤ ‖u‖ ^ 2 := by
  have hh (j : Fin n) : ⟪exchange 0 j.succ u, alt u⟫ = -⟪u, alt u⟫ := by
    rw [move, swap_alt hu, inner_neg_right]
  have he : ⟪alt u, alt u⟫ = (1 + (n : ℝ)) * ⟪u, alt u⟫ := by
    conv_lhs => lhs; rw [alt]
    rw [inner_sub_left, sum_inner]
    simp only [hh, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hp := nonneg_of_mul_nonneg_right
    (he ▸ real_inner_self_nonneg (x := alt u)) (by positivity : 0 < 1 + (n : ℝ))
  rw [alt, inner_sub_right, inner_sum, real_inner_self_eq_norm_sq] at hp
  simp_rw [fun j => same hu j i] at hp
  simpa [nsmul_eq_mul] using sub_nonneg.mp hp

end
end QM.ManyBody.LiebThirring
