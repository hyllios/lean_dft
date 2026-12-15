/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Pairing.ProjectorInverse
import QM.ManyBody.Pairing.Generator

/-!
# Number penalties on empty natural modes

## Main results

* `penalty_diagonalizes` identifies the one-particle energies of the empty-mode penalty.
* `two_penalty` gives the polynomial and trace identities for two such modes.
-/

namespace QM.ManyBody.Nambu
open Matrix
open scoped ComplexOrder
noncomputable section

variable {M : ℕ}
local notation "I" => Fin M ⊕ Fin M
local notation "Mat" => Matrix (I) (I) ℂ
local notation "Op" => FockOp M

def side (x : ℝ) : ℝ := if x = 0 then 1 else if x = 1 then -1 else 0

variable {G V : Matrix (Fin M ⊕ Fin M) (Fin M ⊕ Fin M) ℂ}
  {p : (Fin M ⊕ Fin M) → ℝ} (hu : V ∈ unitaryGroup (Fin M ⊕ Fin M) ℂ)
  (hc : Compatible G) (hd : Diagonalizes G V p)

include hu hc hd in
lemma penalty_diagonalizes (c : ℝ) :
    let s := Finset.univ.filter fun i => p i = 0
    Diagonalizes (generator (c • penalty V s)) V (fun i => c * side (p i)) := by
  intro s
  apply generator_basis
  intro j
  have he : ∑ i ∈ s, overlap V i j • (mode V i)ᴴ =
      if p j = 1 then mode V j else 0 := by
    split
    · rename_i h
      rw [← expand hu j]
      apply Finset.sum_subset (Finset.subset_univ s)
      intro i _ hi
      have hz : overlap V i j = 0 := by
        by_contra hn
        exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          linarith [partners hc hd i j hn]⟩)
      rw [hz, zero_smul]
    · rename_i h
      apply Finset.sum_eq_zero
      intro i hi
      have hz : overlap V i j = 0 := by
        by_contra hn
        exact h (by linarith [partners hc hd i j hn, (Finset.mem_filter.mp hi).2])
      rw [hz, zero_smul]
  rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, penalty, Matrix.sum_mul,
    Matrix.mul_sum, ← Finset.sum_sub_distrib]
  simp_rw [number_commutator hu, Finset.sum_sub_distrib, he, Finset.sum_ite_eq',
    show j ∈ s ↔ p j = 0 by simp [s]]
  by_cases h : p j = 0
  · simp [side, h, Complex.coe_smul]
  by_cases h1 : p j = 1 <;> simp [side, h, h1, Complex.coe_smul]

private lemma projection {A : Op} (ha : Aᴴ * A + A * Aᴴ = 1)
    (hz : A * A + A * A = 0) : Aᴴ * A * (Aᴴ * A) = Aᴴ * A := by
  have he : A * A = 0 := by
    have hh := congrArg (fun B => (2⁻¹ : ℂ) • B) hz
    rw [← two_smul ℂ, inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0), smul_zero] at hh
    exact hh
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc A, eq_sub_of_add_eq' ha, Matrix.sub_mul,
    Matrix.one_mul, Matrix.mul_assoc, he, Matrix.mul_zero, sub_zero]

private lemma tr_number {A X : Op} (ha : Aᴴ * A + A * Aᴴ = 1)
    (hc : Commute X A) : 2 * trace (X * (Aᴴ * A)) = trace X := by
  have he := congrArg (fun B : Op => trace (X * B)) ha
  rw [Matrix.mul_add, trace_add, Matrix.mul_one, ← Matrix.mul_assoc,
    trace_mul_comm _ A, ← Matrix.mul_assoc, ← hc.eq, Matrix.mul_assoc] at he
  rw [← he, ← Matrix.mul_assoc, trace_mul_comm _ A, ← Matrix.mul_assoc, ← hc.eq,
    Matrix.mul_assoc, two_mul]

private lemma power {X Y : Op} (hx : X * X = X) (hy : Y * Y = Y)
    (hc : Commute X Y) (n : ℕ) :
    (X + Y) ^ (n + 1) = X + Y + ((2 : ℂ) ^ (n + 1) - 2) • (X * Y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_add (X * Y),
      Matrix.mul_assoc X Y X, ← hc.eq, ← Matrix.mul_assoc X X Y, hx, Matrix.mul_assoc X Y Y, hy,
      Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hx, hy, ← hc.eq, pow_succ _ (n + 1)]
    module

include hu in
/-- Trace moments of the sum of two independent number projections. -/
theorem two_penalty (s : Finset (I)) (hs : s.card = 2)
    (hz : ∀ i ∈ s, ∀ j ∈ s, overlap V i j = 0) (n : ℕ) :
    4 * (penalty V s ^ (n + 1)).trace = ((2 : ℂ) ^ (n + 1) + 2) * 2 ^ M := by
  obtain ⟨i, j, hn, rfl⟩ := Finset.card_eq_two.mp hs
  let X := (mode V i)ᴴ * mode V i
  let Y := (mode V j)ᴴ * mode V j
  have ha (k : I) := mixed hu k k
  simp only [ite_true] at ha
  have hb (k) (hk : k ∈ ({i,j} : Finset (I))) :
      mode V k * mode V k + mode V k * mode V k = 0 := by
    rw [anticommutator, hz k hk k hk, zero_smul]
  have hx : X * X = X := projection (ha i) (hb i (by simp))
  have hy : Y * Y = Y := projection (ha j) (hb j (by simp))
  have hc : Commute X (mode V j) := by
    apply sub_eq_zero.mp
    rw [show X = _ from rfl, number_commutator hu, hz i (by simp) j (by simp),
      zero_smul, ite_eq_right hn, sub_zero]
  have hh : X.IsHermitian := (posSemidef_conjTranspose_mul_self (mode V i)).isHermitian
  have hc' : Commute Xᴴ (mode V j)ᴴ := hc.star_star
  rw [hh.eq] at hc'
  have hc'' : Commute X Y := hc'.mul_right hc
  have he : penalty V {i,j} = X + Y := by rw [penalty, Finset.sum_pair hn]
  have ht (k : I) : 2 * trace ((mode V k)ᴴ * mode V k) = (2 : ℂ) ^ M := by
    simpa [Fintype.card_finset] using tr_number (ha k) (Commute.one_left _)
  have ht' : 2 * (X * Y).trace = X.trace := tr_number (ha j) hc
  rw [he, power hx hy hc'', trace_add, trace_add, trace_smul, smul_eq_mul]
  have hi : 2 * X.trace = (2 : ℂ) ^ M := ht i
  have hj : 2 * Y.trace = (2 : ℂ) ^ M := ht j
  linear_combination (2 : ℂ) ^ (n + 1) * hi + 2 * hj +
    2 * ((2 : ℂ) ^ (n + 1) - 2) * ht'

end
end QM.ManyBody.Nambu
