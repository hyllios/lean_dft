/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Collective.Tower

/-!
# The normalized pair source in the number basis

The source connects different pair numbers. Its norm is at
most the number of sites, as follows from the sign spectrum.

## Main results

* `number_action` represents the physical operator in the collective sector.
* `zero_diag` shows it has no diagonal matrix elements.
* `contraction` proves the operator bound after division by size.
-/

namespace DFT.Lattice.Bridge.Collective

noncomputable section
open Matrix QM.ManyBody Finset HardCore

variable {L : ℕ}
open scoped ComplexOrder

def field (L : ℕ) : Small L := (dicke L)ᴴ * source L * dicke L
def B (L : ℕ) : Small L := (L : ℂ)⁻¹ • field L

lemma small_inverse (L : ℕ) : small L * (small L)ᴴ = 1 := by
  simpa only [small_herm] using small_iso L

lemma field_form (L : ℕ) : field L = small L * levels L * (small L)ᴴ := by
  have he : field L * small L = small L * levels L := by
    rw [field,Matrix.mul_assoc,Matrix.mul_assoc,source_spectrum,
      ← Matrix.mul_assoc,← Matrix.mul_assoc,dicke_iso,Matrix.one_mul]
  rw [← he,Matrix.mul_assoc,small_inverse,Matrix.mul_one]

theorem number_action (L : ℕ) : etaSource L * numberBasis L = numberBasis L * field L := by
  have he := congrArg (fun A => A * (small L)ᴴ) (tower_spectrum L)
  simp only [modes, Matrix.mul_assoc,small_inverse,Matrix.mul_one] at he
  rw [field_form,Matrix.mul_assoc]
  exact he

private lemma empty_diag (i : Fin L) (k : Level L) :
    ((dicke L)ᴴ * flip i * dicke L) k k = 0 := by
  rw [Matrix.mul_apply]
  apply sum_eq_zero
  intro s _
  have he : ((dicke L)ᴴ * flip i) k s =
      star (dicke L (if i ∈ s then s.erase i else insert i s) k) := by
    have hh := congrArg (fun v => ((dicke L)ᴴ *ᵥ v) k) (flip_single i s)
    rw [mulVec_mulVec,mulVec_single_one,mulVec_single_one] at hh
    exact hh
  rw [he]
  by_cases hk : s.card = k.val
  · by_cases hi : i ∈ s
    · have hne : (s.erase i).card ≠ k.val := by
        have := card_erase_add_one hi
        omega
      simp only [hi,ite_true,dicke,Matrix.of_apply,ite_eq_right hne,star_zero,zero_mul]
    simp [hi,dicke,card_insert_of_notMem hi,hk]
  simp [dicke,hk]

theorem zero_diag (k : Level L) : B L k k = 0 := by
  simp only [B,field,source,Matrix.mul_sum,Matrix.sum_mul,Matrix.smul_apply,Matrix.sum_apply,
    empty_diag,sum_const_zero,smul_zero]

lemma B_herm (L : ℕ) : (B L)ᴴ = B L := by
  simp [B,field_form,conjTranspose_mul,levels,Matrix.mul_assoc]
  congr 4

theorem contraction (L : ℕ) : ((1 : Small L) - B L * B L).PosSemidef := by
  let f (k : Level L) := level L k.val / L
  let D : Small L := diagonal fun k => (f k : ℂ)
  have he : B L = small L * D * (small L)ᴴ := by
    have hd : D = (L : ℂ)⁻¹ • levels L := by
      simp only [D,f,levels,← diagonal_smul]
      congr 1
      ext k
      simp [div_eq_inv_mul]
    rw [B,field_form,hd,Matrix.mul_smul,Matrix.smul_mul]
  have hp : ((1 : Small L) - D*D).PosSemidef := by
    unfold D
    rw [diagonal_mul_diagonal,← diagonal_one,diagonal_sub]
    apply PosSemidef.diagonal
    intro k
    change 0 ≤ (1 : ℂ) - (f k : ℂ) * f k
    rw [← Complex.ofReal_mul,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.zero_le_real]
    have hb : |f k| ≤ 1 := by
      by_cases hl : L = 0
      · simp [f,hl]
      have h : (0 : ℝ) < L := by positivity
      have hk : (k.val : ℝ) ≤ L := by exact_mod_cast Nat.le_of_lt_succ k.isLt
      unfold f
      rw [level,abs_div,abs_of_pos h,div_le_iff₀ h,abs_le]
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) k.val]
    nlinarith [sq_abs (f k),abs_nonneg (f k)]
  convert hp.mul_mul_conjTranspose_same (small L) using 1
  rw [he,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,small_inverse]
  simp only [Matrix.mul_assoc,← Matrix.mul_assoc (small L)ᴴ (small L),small_iso,Matrix.one_mul]

end

end DFT.Lattice.Bridge.Collective
