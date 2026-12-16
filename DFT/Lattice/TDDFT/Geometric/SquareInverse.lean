/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.TDDFT.Geometric.Square

/-!
# Geometric multipliers on the square at fixed density

Three contrasts describe an arbitrary conserved rate difference. Two
have scalar inverses depending on the determinant, whereas the third
uses a fixed field independent of the two orbital parameters.

## Main results

* `action` and `solve` evaluate the Gram map and invert it at regular states.
* `bounded_iff` characterizes uniform boundedness of these instantaneous fits.
-/

namespace DFT.Lattice.TDDFT.Geometric.SquareInverse

open Matrix DFT.Lattice.HK
noncomputable section

abbrev Sites := Fin 4 → ℝ

/-- Components along the three orthogonal zero-sum sign patterns. -/
def rate (A B C : ℝ) : Sites := ![A+B+C, A-B-C, -A+B-C, -A-B+C]

/-- The third direction has unequal magnitudes on the two pairs of sites. -/
def potential (P Q C : ℝ) : Sites :=
  ![P+Q+5*C/2, P-Q-5*C/8, -P+Q-5*C/8, -P-Q+5*C/2]

variable {a b : ℝ}

theorem action (hc : a^2 + b^2 = 1) (P Q C : ℝ) :
    (2 : ℝ) • (gram occ4 (square a b) *ᵥ potential P Q C) =
      rate (16*a^2*P/25) (16*b^2*Q/25) C := by
  rw [← half_normal]
  change (2 : ℝ) • half occ4 (square a b)
    (act (potW occ4 (potential P Q C)) (square a b)) = _
  funext i
  fin_cases i <;>
    norm_num [half, act, pair, dotProduct, Fin.sum_univ_succ, square, occ4, potW,
      potential, rate] <;> linarith only [congrArg (fun x => x * C) hc]

theorem solve (hc : a^2 + b^2 = 1) (ha : a ≠ 0) (hb : b ≠ 0) (A B C : ℝ) (u : Sites) :
    (2 : ℝ) • (gram occ4 (square a b) *ᵥ u) = rate A B C ↔
      u = potential (25/16 * (A/a^2)) (25/16 * (B/b^2)) C := by
  have he := action hc (25/16 * (A/a^2)) (25/16 * (B/b^2)) C
  rw [show 16*a^2*(25/16*(A/a^2))/25 = A by field_simp,
      show 16*b^2*(25/16*(B/b^2))/25 = B by field_simp] at he
  constructor
  · intro hu
    have h := smul_right_injective Sites (show (2 : ℝ) ≠ 0 by norm_num) (hu.trans he.symm)
    have hi := congrArg (fun z => (gram occ4 (square a b))⁻¹ *ᵥ z) h
    simpa only [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr
      (square_regular a b ha hb)), one_mulVec] using hi
  · rintro rfl
    exact he

private lemma recover {P Q C K : ℝ} (h : ∀ i, |potential (25/16*P) (25/16*Q) C i| ≤ K) :
    |P| ≤ K ∧ |Q| ≤ K ∧ |C| ≤ K := by
  have h0 := abs_le.mp (h 0)
  have h1 := abs_le.mp (h 1)
  have h2 := abs_le.mp (h 2)
  have h3 := abs_le.mp (h 3)
  norm_num [potential] at h0 h1 h2 h3
  simp only [abs_le]
  constructor <;> [skip; constructor] <;> constructor <;> linarith

private lemma estimate {P Q C K : ℝ} (hP : |P| ≤ K) (hQ : |Q| ≤ K) (hC : |C| ≤ K)
    (i : Fin 4) : |potential (25/16*P) (25/16*Q) C i| ≤ 6*K := by
  rw [abs_le] at hP hQ hC ⊢
  fin_cases i <;> norm_num [potential] <;> constructor <;> linarith

theorem bounded_iff {ι : Type*} (a b A B C : ι → ℝ) (u : ι → Sites)
    (hc : ∀ k, a k ^ 2 + b k ^ 2 = 1) (ha : ∀ k, a k ≠ 0) (hb : ∀ k, b k ≠ 0)
    (hu : ∀ k, (2 : ℝ) • (gram occ4 (square (a k) (b k)) *ᵥ u k) =
      rate (A k) (B k) (C k)) :
    (∃ K : ℝ, ∀ k i, |u k i| ≤ K) ↔
      ∃ K : ℝ, ∀ k, |A k / a k ^ 2| ≤ K ∧ |B k / b k ^ 2| ≤ K ∧ |C k| ≤ K := by
  have he (k : ι) := (solve (hc k) (ha k) (hb k) _ _ _ _).mp (hu k)
  constructor
  · rintro ⟨K,hK⟩
    exact ⟨K, fun k => recover (by rw [← he k]; exact hK k)⟩
  · rintro ⟨K,hK⟩
    refine ⟨6*K, fun k i => ?_⟩
    rw [he k]
    exact estimate (hK k).1 (hK k).2.1 (hK k).2.2 i

end
end DFT.Lattice.TDDFT.Geometric.SquareInverse
