/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Lattice.XXZGap

/-!
# A localized one-magnon trial profile

## Main results

* A quartic profile on an interval of length d loses at most 12/d²
  times its value under the negative second difference.
* The product profile vanishes on the grid separating the squares.
-/

namespace QM.ManyBody.XXZ.Magnon
open QM.ManyBody.Ising Finset
noncomputable section

def productAt (u : Point → ℝ) (A : Finset Point) := ∏ x ∈ A, u x

def move (e : Edge) := Equiv.swap e.2 (across e)

lemma ends (e : Edge) : e.2 ≠ across e := by
  rcases e with ⟨_|_, x, y⟩ <;> simp [across] <;> omega

end
end QM.ManyBody.XXZ.Magnon

namespace QM.ManyBody.XXZ.Blocks.Packet
open QM.ManyBody.Ising Finset
noncomputable section

variable {N d m : ℕ} {x y : Point}

private def poly (d z : ℝ) := z * (d - z) * (d ^ 2 + z * (d - z))

private lemma poly_step (d z : ℝ) (hd : 0 < d) :
    (2 - 12 / d ^ 2) * poly d z ≤ poly d (z - 1) + poly d (z + 1) := by
  field_simp
  unfold poly
  linarith only [sq_nonneg d, sq_nonneg (z * (d - z))]

def wave (d : ℕ) (z : ℤ) := poly d (z % (d : ℤ) : ℤ)

lemma wave_nonneg (hd : 2 ≤ d) (z : ℤ) : 0 ≤ wave d z := by
  have hp : (0 : ℤ) < d := by omega
  have hl : (0 : ℝ) ≤ (z % (d : ℤ) : ℤ) := by exact_mod_cast Int.emod_nonneg z hp.ne'
  have hu : ((z % (d : ℤ) : ℤ) : ℝ) < d := by exact_mod_cast Int.emod_lt_of_pos z hp
  unfold wave poly
  have := sub_pos.mpr hu
  positivity

private lemma residue {z : ℤ} (hd : 2 ≤ d) (hz : 0 < wave d z) :
    0 < z % (d : ℤ) ∧ z % (d : ℤ) < d := by
  have hp : (0 : ℤ) < d := by omega
  refine ⟨lt_of_le_of_ne (Int.emod_nonneg z hp.ne') ?_, Int.emod_lt_of_pos z hp⟩
  intro he
  simp [wave, he.symm, poly] at hz

private lemma local_wave (z i : ℤ) (hl : 0 ≤ i) (hu : i ≤ d) :
    wave d (i + d * z) = poly d i := by
  rw [wave, Int.add_mul_emod_self_left]
  rcases hu.eq_or_lt with h|h
  · subst i
    simp [poly]
  · rw [Int.emod_eq_of_lt hl h]

private lemma wave_step {z : ℤ} (hd : 2 ≤ d) (hz : 0 < wave d z) :
    (2 - 12 / (d : ℝ) ^ 2) * wave d z ≤ wave d (z - 1) + wave d (z + 1) := by
  obtain ⟨hl,hu⟩ := residue hd hz
  let i := z % (d : ℤ)
  let q := z / (d : ℤ)
  have he : i + d * q = z := Int.emod_add_mul_ediv _ _
  rw [show z - 1 = i - 1 + d * q by omega, show z + 1 = i + 1 + d * q by omega,
    local_wave q _ (by unfold i; omega) (by unfold i; omega),
    local_wave q _ (by unfold i; omega) (by unfold i; omega)]
  push_cast
  exact poly_step _ _ (by positivity)

private lemma same_interval {z w : ℤ} (hd : 2 ≤ d) (hz : 0 < wave d z)
    (hw : 0 < wave d w) (h : z - 1 ≤ w ∧ w ≤ z + 1) : z / (d : ℤ) = w / (d : ℤ) := by
  obtain ⟨hl,hu⟩ := residue hd hz
  obtain ⟨hl',hu'⟩ := residue hd hw
  have he := Int.emod_add_mul_ediv z d
  have he' := Int.emod_add_mul_ediv w d
  have hp : (0 : ℤ) < d := by omega
  rcases lt_trichotomy (z / (d : ℤ)) (w / (d : ℤ)) with hh|hh|hh
  · have := mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt hh) hp.le
    rw [mul_add, mul_one] at this
    omega
  · exact hh
  · have := mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt hh) hp.le
    rw [mul_add, mul_one] at this
    omega

def tile (N d : ℕ) (x : Point) : Point :=
  ((x.1 + N) / (d : ℤ), (x.2 + N) / (d : ℤ))

def cells (m : ℕ) : Finset Point := Ico 0 (m : ℤ) ×ˢ Ico 0 (m : ℤ)

lemma cells_card (m : ℕ) : (cells m).card = m ^ 2 := by
  simp [cells, Int.card_Ico, sq]

def bump (N d : ℕ) (x : Point) := wave d (x.1 + N) * wave d (x.2 + N)

lemma bump_nonneg (hd : 2 ≤ d) (x : Point) : 0 ≤ bump N d x :=
  mul_nonneg (wave_nonneg hd _) (wave_nonneg hd _)

lemma tile_eq (hd : 2 ≤ d) (hx : 0 < bump N d x) (hy : 0 < bump N d y)
    (h : x.1 - 1 ≤ y.1 ∧ y.1 ≤ x.1 + 1 ∧ x.2 - 1 ≤ y.2 ∧ y.2 ≤ x.2 + 1) :
    tile N d x = tile N d y := by
  have hp (z : Point) (hz : 0 < bump N d z) :
      0 < wave d (z.1 + N) ∧ 0 < wave d (z.2 + N) :=
    ⟨pos_of_mul_pos_left hz (wave_nonneg hd _), pos_of_mul_pos_right hz (wave_nonneg hd _)⟩
  exact Prod.ext (same_interval hd (hp x hx).1 (hp y hy).1 (by omega))
    (same_interval hd (hp x hx).2 (hp y hy).2 (by omega))

lemma in_box (hd : 2 ≤ d) (hm : d * m ≤ 2 * N + 1) (hx : tile N d x ∈ cells m) :
    x ∈ Ising.box N := by
  have hi (z : ℤ) (hz : (z + N) / (d : ℤ) ∈ Ico 0 (m : ℤ)) :
      -(N : ℤ) ≤ z ∧ z ≤ N := by
    obtain ⟨hl,hu⟩ := mem_Ico.mp hz
    have hp : (0 : ℤ) < d := by omega
    have hw : (d : ℤ) * m ≤ 2 * (N : ℤ) + 1 := by exact_mod_cast hm
    have := Int.emod_add_mul_ediv (z + N) d
    have := mul_nonneg hp.le hl
    have hk := mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt hu) hp.le
    rw [mul_add, mul_one] at hk
    have := Int.emod_nonneg (z + N) hp.ne'
    have := Int.emod_lt_of_pos (z + N) hp
    omega
  simpa [Ising.box, square] using And.intro (hi x.1 (mem_product.mp hx).1)
    (hi x.2 (mem_product.mp hx).2)

def anchor (N d : ℕ) (z : Point) : Point :=
  (1 + d * z.1 - N, 1 + d * z.2 - N)

lemma anchor_eq (hd : 2 ≤ d) (N : ℕ) (z : Point) :
    tile N d (anchor N d z) = z := by
  have he (i : ℤ) : (1 + (d : ℤ) * i) / d = i :=
    ((Int.ediv_emod_unique (a := 1 + (d : ℤ) * i) (q := i) (r := 1)
      (by omega : (0 : ℤ) < d)).mpr ⟨rfl, by norm_num, by omega⟩).1
  simp [tile, anchor, he]

lemma anchor_pos (hd : 2 ≤ d) (N : ℕ) (z : Point) : 0 < bump N d (anchor N d z) := by
  have he (i : ℤ) : 0 < wave d (1 + d * i) := by
    rw [local_wave i 1 (by norm_num) (by omega)]
    have ht : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
    simp only [poly, Int.cast_one, one_mul]
    have := sub_pos.mpr ht
    positivity
  simpa [bump, anchor] using mul_pos (he z.1) (he z.2)

open Magnon

lemma near {e : Edge} (he : e ∈ shell x) :
    x.1 - 1 ≤ (move e x).1 ∧ (move e x).1 ≤ x.1 + 1 ∧
    x.2 - 1 ≤ (move e x).2 ∧ (move e x).2 ≤ x.2 + 1 := by
  rw [mem_shell] at he
  rcases he with rfl | rfl <;> rcases e with ⟨_|_,i,j⟩ <;> simp [move, across] <;> omega

lemma bump_sum (hd : 2 ≤ d) (hx : 0 < bump N d x) :
    (4 - 24 / (d : ℝ) ^ 2) * bump N d x ≤ ∑ e ∈ shell x, bump N d (move e x) := by
  rcases x with ⟨i,j⟩
  change 0 < wave d (i + N) * wave d (j + N) at hx
  have hi := pos_of_mul_pos_left hx (wave_nonneg hd _)
  have hj := pos_of_mul_pos_right hx (wave_nonneg hd _)
  simp [shell, move, across, sum_insert, bump,
    show i - 1 + N = i + N - 1 by ring, show i + 1 + N = i + N + 1 by ring,
    show j - 1 + N = j + N - 1 by ring, show j + 1 + N = j + N + 1 by ring]
  have hu := mul_le_mul_of_nonneg_right (wave_step hd hi) hj.le
  have hv := mul_le_mul_of_nonneg_left (wave_step hd hj) hi.le
  simp only [div_eq_mul_inv] at hu hv ⊢
  linarith only [hu, hv]

end
end QM.ManyBody.XXZ.Blocks.Packet
