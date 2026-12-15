/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.UniformGas.Lower
import QM.ManyBody.UniformGas.Uniform
import QM.ManyBody.UniformGas.Boxes

/-! # Exact and partial tiling at fixed density -/

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Real
open QM.ManyBody.Localization.Interface

namespace QM.ManyBody.UniformGas

/-- An upper bound attained or improved by a single law. -/
def Trial (A : Set X) (r : ℝ) := ∃ L : Law A, L.energy ≤ r

variable {A B : Set X} {r s : ℝ}

lemma Trial.upper (h : Trial A r) : energy A ≤ r := by
  obtain ⟨L, hL⟩ := h
  exact L.upper.trans hL

lemma Trial.join (ha : Trial A r) (hb : Trial B s) (hd : Disjoint A B) :
    Trial (A ∪ B) (r + s) := by
  obtain ⟨L, hL⟩ := ha
  obtain ⟨K, hK⟩ := hb
  exact ⟨L.join K hd, by rw [Law.energy_join]; exact add_le_add hL hK⟩

lemma Trial.translate (h : Trial A r) (v : X) : Trial (UniformGas.translate v A) r := by
  obtain ⟨L, hL⟩ := h
  exact ⟨L.shift v, by rwa [Law.energy_shift]⟩

lemma Trial.adjoin {d : Fin 3 → ℕ} {i : Fin 3} {k l : ℕ}
    (h : Trial (slab d i k) r) (g : Trial (slab d i l) s) :
    Trial (slab d i (k + l)) (r + s) := by
  rw [split]
  exact h.join (g.translate _) (separate d i k l)

lemma Trial.repeat_slab {d : Fin 3 → ℕ} {i : Fin 3} {k : ℕ}
    (h : Trial (slab d i k) r) (m : ℕ) : Trial (slab d i (m * k)) (m * r) := by
  induction m with
  | zero =>
    rw [zero_mul, zero_slab, Nat.cast_zero, zero_mul]
    exact ⟨vacuum, vacuum_energy.le⟩
  | succ m ih =>
    rw [Nat.succ_mul, Nat.cast_succ, add_mul, one_mul]
    exact ih.adjoin h

lemma Trial.repeat_box {d : Fin 3 → ℕ} (h : Trial (box d) r) (i : Fin 3) (m : ℕ) :
    Trial (box (Function.update d i (m * d i))) (m * r) := by
  have he : Trial (slab d i (d i)) r := by simpa [slab]
  exact he.repeat_slab m

lemma unit_volume : volume (cube 1) = 1 := by simp [volume_cube]

lemma unit_negative : ∃ L : Law (cube 1), L.energy < 0 :=
  ⟨single (box_measurable _) unit_volume, single_negative _ _⟩

lemma free_box (d : Fin 3 → ℕ) : Trial (box d) 0 := by
  obtain ⟨L, hL⟩ := unit_negative
  have h : Trial (box (fun _ ↦ 1)) 0 := ⟨L, hL.le⟩
  have hh := ((h.repeat_box 0 (d 0)).repeat_box 1 (d 1)).repeat_box 2 (d 2)
  simp only [mul_zero] at hh
  convert hh using 2
  funext i
  fin_cases i <;> simp [Function.update]

lemma Trial.extend {d : Fin 3 → ℕ} (h : Trial (box d) r) (i : Fin 3) (n : ℕ) :
    Trial (box (Function.update d i n)) ((n / d i : ℕ) * r) := by
  have hr : Trial (slab d i (n % d i)) 0 := free_box _
  have ht : Trial (slab d i (n / d i * d i)) ((n / d i : ℕ) * r) :=
    h.repeat_box i (n / d i)
  have he := hr.adjoin ht
  rwa [Nat.mul_comm, Nat.mod_add_div, zero_add] at he

/-- Fill the remainder strips with independent unit boxes. -/
theorem tile (n k : ℕ) (L : Law (cube k)) :
    energy (cube n) ≤ (↑(n / k : ℕ) : ℝ) ^ 3 * L.energy := by
  have h : Trial (box (fun _ ↦ k)) L.energy := ⟨L, le_rfl⟩
  have hh := ((h.extend 0 n).extend 1 n).extend 2 n
  apply Trial.upper
  convert hh using 1
  · unfold cube
    congr 1
    funext i
    fin_cases i <;> simp [Function.update]
  · simp [Function.update]
    ring

end QM.ManyBody.UniformGas
end
