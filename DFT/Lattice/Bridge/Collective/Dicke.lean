/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.HardCore.Product
import QM.ManyBody.EtaPairing

/-!
# The symmetric hard-core sector

A column of the Dicke matrix is constant on configurations
with a given pair number and zero elsewhere. Its range is
exactly the vectors constant on every number sector.

## Main results

* `dicke_iso` normalizes the number basis.
* `radial_project` gives a criterion for the range.
-/

namespace DFT.Lattice.Bridge.Collective

noncomputable section
open Matrix QM.ManyBody Finset HardCore

variable {L : ℕ}

abbrev Level (L : ℕ) := Fin (L+1)
abbrev Columns (L : ℕ) := Matrix (Config L) (Level L) ℂ
abbrev Small (L : ℕ) := Matrix (Level L) (Level L) ℂ

def factor (L : ℕ) (k : Level L) := ((Real.sqrt (L.choose k.val) : ℝ) : ℂ)⁻¹

def dicke (L : ℕ) : Columns L :=
  Matrix.of fun s k => if s.card = k.val then factor L k else 0

lemma factor_norm (k : Level L) :
    (L.choose k.val : ℂ) * (star (factor L k) * factor L k) = 1 := by
  have hp := Nat.choose_pos (show k.val ≤ L from Nat.le_of_lt_succ k.isLt)
  have he : ((Real.sqrt (L.choose k.val) : ℝ) : ℂ)^2 = (L.choose k.val : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity), Complex.ofReal_natCast]
  rw [factor,star_inv₀,Complex.star_def,Complex.conj_ofReal,← sq,inv_pow,he,
    mul_inv_cancel₀ (by exact_mod_cast hp.ne')]

lemma count (k : Level L) (z : ℂ) :
    (∑ s : Config L, if s.card = k.val then z else 0) = (L.choose k.val : ℂ) * z := by
  rw [← sum_filter, ← powerset_univ, ← powersetCard_eq_filter, sum_const,
    card_powersetCard, card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem dicke_iso (L : ℕ) : (dicke L)ᴴ * dicke L = 1 := by
  ext i j
  rw [Matrix.mul_apply,Matrix.one_apply]
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl,← factor_norm i,← count]
    apply sum_congr rfl
    intro s _
    by_cases h : s.card = i.val <;> simp [dicke,h]
  rw [ite_eq_right h]
  apply sum_eq_zero
  intro s _
  simp only [dicke,conjTranspose_apply,Matrix.of_apply]
  split_ifs with ha hb <;> first | exact (h (Fin.ext (ha.symm.trans hb))).elim | simp

def Radial (f : Config L → ℂ) : Prop := ∀ u v, u.card = v.card → f u = f v

lemma radial_project {f : Config L → ℂ} (h : Radial f) :
    dicke L *ᵥ (dicke L)ᴴ *ᵥ f = f := by
  funext s
  let k : Level L := ⟨s.card,Nat.lt_succ_of_le (by simpa using card_le_univ s)⟩
  have he : ∀ i : Level L, s.card = i.val ↔ i = k := by
    intro i
    exact ⟨fun hs => Fin.ext hs.symm, by rintro rfl; rfl⟩
  rw [mulVec,dotProduct]
  simp only [dicke,Matrix.of_apply,he,ite_mul,zero_mul,sum_ite_eq',mem_univ,ite_true]
  have hv : ((dicke L)ᴴ *ᵥ f) k = (L.choose k.val : ℂ) * (star (factor L k) * f s) := by
    rw [← count, mulVec,dotProduct]
    apply sum_congr rfl
    intro u _
    by_cases hu : u.card = k.val
    · simp [dicke,hu,h u s hu]
    simp [dicke,hu]
  change factor L k * ((dicke L)ᴴ *ᵥ f) k = _
  rw [hv,← one_mul (f s)]
  linear_combination f s * (factor_norm k)

end

end DFT.Lattice.Bridge.Collective
