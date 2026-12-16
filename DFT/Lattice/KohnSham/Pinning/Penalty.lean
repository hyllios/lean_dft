/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.KohnSham.Duality
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Finite penalties on a face of the occupation polytope

Work with energies measured from the restricted minimum.
A finite field cannot protect the face if any restricted
minimizer couples to a configuration outside the face.

## Main results

* `necessary` proves that every restricted zero mode must decouple.
* `compact_bound` bounds the required penalty on a complement of the common kernel.
-/

namespace DFT.Lattice.KohnSham.Pinning

noncomputable section
open Matrix QM.Finite DFT.Lattice.HK

variable {C : Type*} [Fintype C] [DecidableEq C]
variable {H : Matrix C C ℝ} {w : C → ℝ} {x : C → ℝ} {a E : ℝ}

def penalty (w : C → ℝ) (x : C → ℝ) := qf (diagonal w) x
def Allowed (w : C → ℝ) (x : C → ℝ) := diagonal w *ᵥ x = 0

def Decoupled (H : Matrix C C ℝ) (w : C → ℝ) :=
  ∀ x, Allowed w x → qf H x = 0 → H *ᵥ x = 0

lemma penalty_nonneg (hw : ∀ i, 0 ≤ w i) (x : C → ℝ) : 0 ≤ penalty w x := by
  simp only [penalty,qf,dotProduct,mulVec_diagonal]
  exact Finset.sum_nonneg fun i _ => by nlinarith [mul_nonneg (hw i) (sq_nonneg (x i))]

lemma allowed_iff (hw : ∀ i, 0 ≤ w i) : Allowed w x ↔ penalty w x = 0 := by
  constructor
  · intro h
    rw [penalty,qf,show diagonal w *ᵥ x = 0 from h,dotProduct_zero]
  intro h
  exact mulVec_eq_zero_of_psd (isSymm_diagonal w).eq (penalty_nonneg hw) h

lemma form (H : Matrix C C ℝ) (w x : C → ℝ) (a : ℝ) :
    qf (H + a • diagonal w) x = qf H x + a * penalty w x := by
  rw [qf,add_mulVec,smul_mulVec,dotProduct_add,dotProduct_smul]
  rfl

theorem necessary (hH : H.IsSymm)
    (hh : ∀ x, 0 ≤ qf (H + a • diagonal w) x) : Decoupled H w := by
  intro x hx he
  have ha : diagonal w *ᵥ x = 0 := hx
  have hz : qf (H + a • diagonal w) x = 0 := by
    rw [form,he,penalty,qf,ha,dotProduct_zero,mul_zero,add_zero]
  have hb := mulVec_eq_zero_of_psd (hH.add ((isSymm_diagonal w).smul a)).eq hh hz
  rwa [add_mulVec,smul_mulVec,ha,smul_zero,add_zero] at hb

omit [DecidableEq C] in
lemma continuous_form (H : Matrix C C ℝ) : Continuous (qf H) := by
  unfold qf dotProduct mulVec
  simp only [dotProduct]
  fun_prop

def common (H : Matrix C C ℝ) (w : C → ℝ) :=
  LinearMap.ker H.mulVecLin ⊓ LinearMap.ker (diagonal w).mulVecLin

theorem compact_bound (hw : ∀ i, 0 ≤ w i) (hr : ∀ x, Allowed w x → 0 ≤ qf H x)
    (hd : Decoupled H w) (S : Submodule ℝ (C → ℝ)) (hc : IsCompl (common H w) S) :
    ∃ B : ℝ, ∀ x ∈ S, ‖x‖ = 1 → qf H x ≤ 0 → -qf H x ≤ B * penalty w x := by
  let K := (Metric.sphere (0 : C → ℝ) 1 ∩ (S : Set (C → ℝ))) ∩ {x | qf H x ≤ 0}
  have hk : IsCompact K :=
    ((isCompact_sphere _ _).inter_right S.isClosed_of_finiteDimensional).inter_right
      (isClosed_le (continuous_form H) continuous_const)
  have hp (x : C → ℝ) (hx : x ∈ K) : 0 < penalty w x := by
    refine lt_of_le_of_ne (penalty_nonneg hw x) fun he => ?_
    have ha := (allowed_iff hw).mpr he.symm
    have hh : x ∈ common H w := ⟨hd x ha (le_antisymm hx.2 (hr x ha)),ha⟩
    have hz : x = 0 := (Submodule.disjoint_def.mp hc.disjoint) x hh hx.1.2
    have hn := hx.1.1
    simp [hz] at hn
  have hf : ContinuousOn (fun x => -qf H x / penalty w x) K :=
    (continuous_form H).neg.continuousOn.div (continuous_form _).continuousOn
      fun x hx => (hp x hx).ne'
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn hf
  refine ⟨B,fun x hx hn hq => ?_⟩
  have ha : x ∈ K := ⟨⟨by simpa using hn,hx⟩,hq⟩
  apply (div_le_iff₀ (hp x ha)).mp
  exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hB x ha)

end

end DFT.Lattice.KohnSham.Pinning
