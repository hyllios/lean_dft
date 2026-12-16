/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.KohnSham.Pinning.Penalty

/-!
# An exact finite-field criterion

Remove the common kernel and normalize on a complementary
subspace. Compactness gives a single penalty sufficient for
all competing configurations. Every larger penalty excludes
additional zero modes.

## Main results

* `criterion` characterizes finite penalization.
* `strict_penalty` identifies the entire kernel at higher fields.
-/

namespace DFT.Lattice.KohnSham.Pinning

noncomputable section
open Matrix QM.Finite DFT.Lattice.HK

variable {C : Type*} [Fintype C] [DecidableEq C]
variable {H : Matrix C C ℝ} {w : C → ℝ} {x : C → ℝ} {a E : ℝ}

omit [DecidableEq C] in
lemma homogeneous (H : Matrix C C ℝ) (x : C → ℝ) (a : ℝ) :
    qf H (a • x) = a ^ 2 * qf H x := by
  rw [qf,mulVec_smul,smul_dotProduct,dotProduct_smul]
  simp [qf,smul_eq_mul,sq,mul_assoc]

omit [DecidableEq C] in
lemma ignore (hH : H.IsSymm) {y : C → ℝ} (hy : H *ᵥ y = 0) :
    qf H (y+x) = qf H x := by
  rw [qf,mulVec_add,hy,zero_add,add_dotProduct,dotProduct_mulVec,
    ← mulVec_transpose,hH.eq,hy,zero_dotProduct,zero_add]
  rfl

omit [DecidableEq C] in
lemma unit_extend (S : Submodule ℝ (C → ℝ)) (H : Matrix C C ℝ)
    (hu : ∀ x ∈ S, ‖x‖ = 1 → 0 ≤ qf H x) (hx : x ∈ S) : 0 ≤ qf H x := by
  by_cases hn : x = 0
  · simp [hn,qf]
  have hh := norm_pos_iff.mpr hn
  have he := hu _ (S.smul_mem ‖x‖⁻¹ hx) (by rw [norm_smul,Real.norm_of_nonneg
    (by positivity),inv_mul_cancel₀ hh.ne'])
  rw [homogeneous] at he
  exact nonneg_of_mul_nonneg_right he (by positivity)

theorem criterion (hH : H.IsSymm) (hw : ∀ i, 0 ≤ w i)
    (hr : ∀ x, Allowed w x → 0 ≤ qf H x) :
    (∃ a : ℝ, 0 ≤ a ∧ ∀ x, 0 ≤ qf (H + a • diagonal w) x) ↔ Decoupled H w := by
  constructor
  · rintro ⟨_,_,hh⟩
    exact necessary hH hh
  intro hd
  obtain ⟨S,hS⟩ := Submodule.exists_isCompl (common H w)
  obtain ⟨B,hB⟩ := compact_bound hw hr hd S hS
  let a := max B 0
  have ha : 0 ≤ a := le_max_right _ _
  have hu (x : C → ℝ) (hx : x ∈ S) (hn : ‖x‖ = 1) :
      0 ≤ qf (H + a • diagonal w) x := by
    rw [form]
    rcases le_total 0 (qf H x) with h|h
    · exact add_nonneg h (mul_nonneg ha (penalty_nonneg hw x))
    have hc := (hB x hx hn h).trans (mul_le_mul_of_nonneg_right
      (show B ≤ a from le_max_left _ _) (penalty_nonneg hw x))
    linarith
  refine ⟨a,ha,fun x => ?_⟩
  have hx : x ∈ common H w ⊔ S := by rw [hS.sup_eq_top]; trivial
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
  have h1 : H *ᵥ y = 0 := hy.1
  have h2 : diagonal w *ᵥ y = 0 := hy.2
  have h3 : (H + a • diagonal w) *ᵥ y = 0 := by
    rw [add_mulVec,smul_mulVec,h1,h2,smul_zero,add_zero]
  rw [ignore (hH.add ((isSymm_diagonal w).smul a)) h3]
  exact unit_extend S _ hu hz

theorem strict_penalty (hw : ∀ i, 0 ≤ w i)
    (ha : ∀ y, 0 ≤ qf (H + a • diagonal w) y) {b : ℝ} (hb : a < b) (x : C → ℝ) :
    0 ≤ qf (H + b • diagonal w) x ∧
    (qf (H + b • diagonal w) x = 0 ↔ Allowed w x ∧ qf H x = 0) := by
  have hl := ha x
  rw [form] at hl ⊢
  have hp := penalty_nonneg hw x
  rw [allowed_iff hw]
  refine ⟨by linarith [mul_le_mul_of_nonneg_right hb.le hp],?_,?_⟩
  · intro he
    have hz : penalty w x = 0 := by
      by_contra hn
      linarith [mul_lt_mul_of_pos_right hb (lt_of_le_of_ne hp (Ne.symm hn))]
    exact ⟨hz,by rw [hz] at he; simpa using he⟩
  rintro ⟨hz,he⟩
  rw [hz,he,mul_zero,add_zero]

end

end DFT.Lattice.KohnSham.Pinning
