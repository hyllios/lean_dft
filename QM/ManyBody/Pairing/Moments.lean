/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Pairing.ProjectorInverse
import QM.ManyBody.Pairing.Exchange

/-!
# Many-body moments from natural occupations

## Main results

* `Exchange.moments` gives every trace power of a quadratic Gibbs limit,
  provided a full half of its natural occupations lie below one half.
-/

namespace QM.ManyBody.Nambu
open Matrix
open scoped ComplexOrder
noncomputable section

variable {M : ℕ}
local notation "I" => Fin M ⊕ Fin M
local notation "Mat" => Matrix (I) (I) ℂ
local notation "Op" => FockOp M

private lemma exchange_pow {ρ A : Op} {r : ℂ} (h : A * ρ = r • (ρ * A)) (n : ℕ) :
    A * ρ ^ n = r ^ n • (ρ ^ n * A) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.smul_mul, Matrix.mul_assoc, h,
      Matrix.mul_smul, smul_smul, ← pow_succ, ← Matrix.mul_assoc, ← pow_succ]

private lemma factor_step {ρ A P : Op} {r : ℂ} (h : A * ρ = r • (ρ * A))
    (ha : Aᴴ * A + A * Aᴴ = 1) (hc : Commute P A) (n : ℕ) :
    trace (ρ ^ n * P) = (1 + r ^ n) * trace (ρ ^ n * (P * (A * Aᴴ))) := by
  have he : trace (ρ ^ n * P * (Aᴴ * A)) =
      r ^ n * trace (ρ ^ n * (P * (A * Aᴴ))) := by
    rw [← Matrix.mul_assoc, trace_mul_comm _ A, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      exchange_pow h, Matrix.smul_mul, Matrix.smul_mul, trace_smul, smul_eq_mul,
      Matrix.mul_assoc _ A, ← hc.eq, Matrix.mul_assoc, Matrix.mul_assoc]
  have hs := congrArg (fun B : Op => trace (ρ ^ n * P * B)) ha
  rw [Matrix.mul_add, trace_add, Matrix.mul_one, he, Matrix.mul_assoc] at hs
  rw [← hs, add_mul, one_mul, add_comm]

private lemma vacuum_weight {ρ P : Op} {V : Mat} {s : Finset (I)} {r : (I) → ℂ}
    (hex : ∀ i ∈ s, mode V i * ρ = r i • (ρ * mode V i)) (hh : P.IsHermitian)
    (ht : P.trace = 1) (hk : ∀ i ∈ s, mode V i * P = 0)
    (hf : ∀ x, (∀ i ∈ s, mode V i *ᵥ x = 0) → P *ᵥ x = x) :
    ∃ a : ℂ, ∀ n : ℕ, (ρ ^ n * P).trace = a ^ n := by
  have hi : P * P = P := by
    apply mulVec_injective
    funext x
    rw [← mulVec_mulVec]
    exact hf _ fun i h => by rw [mulVec_mulVec, hk i h, zero_mulVec]
  obtain ⟨Ψ, _, he, hd⟩ := pure_projection hh hi ht
  have hv : P *ᵥ (ρ *ᵥ Ψ.ofLp) = ρ *ᵥ Ψ.ofLp := by
    apply hf
    intro i hi
    rw [mulVec_mulVec, hex i hi, smul_mulVec, ← mulVec_mulVec, ← he, mulVec_mulVec _ (mode V i),
      hk i hi, zero_mulVec, mulVec_zero, smul_zero]
  let a := star Ψ.ofLp ⬝ᵥ (ρ *ᵥ Ψ.ofLp)
  have heig : ρ *ᵥ Ψ.ofLp = a • Ψ.ofLp := by
    rw [hd, fockDensity, vecMulVec_mulVec] at hv
    refine hv.symm.trans ?_
    ext
    exact mul_comm _ _
  have hpow (n : ℕ) : ρ ^ n * P = a ^ n • P := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Matrix.mul_assoc, ih, Matrix.mul_smul, hd, fockDensity, mul_vecMulVec,
        heig, smul_vecMulVec, smul_smul, pow_succ]
  exact ⟨a, fun n => by rw [hpow, trace_smul, ht, smul_eq_mul, mul_one]⟩

private lemma trace_products {ρ : Op} {V : Mat} {s : Finset (I)} {r : (I) → ℂ}
    (hu : V ∈ unitaryGroup (I) ℂ)
    (hs : ∀ i ∈ s, ∀ j ∈ s, overlap V i j = 0) (hn : s.card = M)
    (hex : ∀ i ∈ s, mode V i * ρ = r i • (ρ * mode V i)) :
    ∃ a : ℂ, ∀ n : ℕ, (ρ ^ n).trace = (∏ i ∈ s, (1 + r i ^ n)) * a ^ n := by
  let C := fun (t : Finset (I)) (P : Op) => t ⊆ s → ∀ n : ℕ,
    (ρ ^ n).trace = (∏ i ∈ t, (1 + r i ^ n)) * (ρ ^ n * P).trace
  have h0 : C ∅ 1 := by simp [C]
  have step (i : I) (t : Finset (I)) (P : Op) (hi : i ∉ t) (h : C t P)
      (hc : Commute P (mode V i)) : C (insert i t) (P * (mode V i * (mode V i)ᴴ)) := by
    intro ht n
    have h' := Finset.insert_subset_iff.mp ht
    have ha := mixed hu i i
    rw [ite_eq_left rfl] at ha
    rw [h h'.2 n, factor_step (hex i h'.1) ha hc, Finset.prod_insert hi, mul_left_comm,
      mul_assoc]
  obtain ⟨P, hC, hh, ht, hk, hf, _⟩ := empty_induction hu C h0 step s hs
  rw [hn] at ht
  have htr : P.trace = 1 := mul_left_cancel₀ (by norm_num : (2 : ℂ) ^ M ≠ 0)
    (ht.trans (mul_one _).symm)
  obtain ⟨a, ha⟩ := vacuum_weight hex hh htr hk hf
  exact ⟨a, fun n => by rw [hC (Finset.Subset.refl _) n, ha]⟩

/-- The probability moments factor over any complete system of low-occupation modes. -/
theorem Exchange.moments {ρ : Op} {V : Mat} {s : Finset (I)} {p : (I) → ℝ}
    (he : Exchange ρ) (ht : ρ.trace = 1) (hu : V ∈ unitaryGroup (I) ℂ)
    (hd : Diagonalizes (generalizedRDM ρ) V p) (hn : s.card = M)
    (hp : ∀ i ∈ s, p i < 1 / 2) (n : ℕ) :
    (ρ ^ n).trace = ↑(∏ i ∈ s, ((1 - p i) ^ n + p i ^ n)) := by
  let r := fun i => (p i : ℂ) / (1 - (p i : ℂ))
  have hs : ∀ i ∈ s, ∀ j ∈ s, overlap V i j = 0 := by
    intro i hi j hj
    by_contra h
    linarith [partners (compatible ht) hd i j h, hp i hi, hp j hj]
  have hne (i) (hi : i ∈ s) : (1 - (p i : ℂ)) ≠ 0 := by
    exact_mod_cast (show 1 - p i ≠ 0 by linarith [hp i hi])
  have hex (i) (hi : i ∈ s) : mode V i * ρ = r i • (ρ * mode V i) := by
    rw [show r i = _ from div_eq_inv_mul _ _, ← smul_smul, ← he.natural hd,
      inv_smul_smul₀ (hne i hi)]
  obtain ⟨a, ha⟩ := trace_products hu hs hn hex
  have ha1 := ha 1
  simp only [pow_one, ht] at ha1
  have heq : a = ∏ i ∈ s, (1 - (p i : ℂ)) := by
    rw [eq_comm, ← inv_eq_of_mul_eq_one_right ha1.symm, ← Finset.prod_inv_distrib]
    apply Finset.prod_congr rfl
    intro i hi
    apply eq_inv_of_mul_eq_one_left
    unfold r
    field_simp [hne i hi]
    ring
  rw [ha, heq, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  push_cast
  apply Finset.prod_congr rfl
  intro i hi
  rw [add_mul, one_mul, ← mul_pow, show r i * (1 - (p i : ℂ)) = p i from
    div_mul_cancel₀ _ (hne i hi)]

end
end QM.ManyBody.Nambu
