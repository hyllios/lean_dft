/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Scope.WeightedSearch

/-!
# Hohenberg–Kohn implications at prescribed ensemble weights

Density equality passes the entire variational equality criterion from
one potential to the other. The distinguished subspaces are cumulative
at drops of the weights. Individual orbitals inside a tied block need
not be fixed.

## Main results

* `cross_fits` includes partial occupation of a degenerate multiplet.
* `common_block` identifies the same subspace at gapped strict drops.
* `unique_mod_scalar` gives a sufficient condition for potential uniqueness.
* `flat_weights` describes the completely mixed obstruction.
-/

namespace DFT.Scope.GOK

noncomputable section
open Matrix QM.Finite QM.Finite.Ensemble

variable {d m : Type*} [Fintype d] [Fintype m] {n : ℕ}
local notation "Frame" => OrthonormalBasis (Fin (n + 1)) ℂ (EuclideanSpace ℂ d)

structure Levels (S : Scope ℂ d m) (v : m → ℝ) (n : ℕ) where
  basis : OrthonormalBasis (Fin (n + 1)) ℂ (EuclideanSpace ℂ d)
  E : Fin (n + 1) → ℝ
  sorted : Monotone E
  eigen : ∀ i, S.ham v *ᵥ (basis i).ofLp = (E i : ℂ) • (basis i).ofLp

variable {S : Scope ℂ d m} {v u : m → ℝ} (a : Levels S v n) (b : Levels S u n)
  (w : Weights (n + 1))

theorem cross_fits {φ ψ : Frame}
    (hφ : Fits a.E w a.basis φ) (hψ : Fits b.E w b.basis ψ)
    (hd : S.dens (state w φ) = S.dens (state w ψ)) :
    Fits a.E w a.basis ψ ∧ Fits b.E w b.basis φ := by
  have ha := (equality_iff (S.isHermitian_ham v) a.sorted a.eigen w φ).mpr hφ
  have hb := (equality_iff (S.isHermitian_ham u) b.sorted b.eigen w ψ).mpr hψ
  have hv := (minimum (S.isHermitian_ham v) a.sorted a.eigen w).2 ⟨ψ, rfl⟩
  have hu := (minimum (S.isHermitian_ham u) b.sorted b.eigen w).2 ⟨φ, rfl⟩
  rw [← equality_iff (S.isHermitian_ham v) a.sorted a.eigen,
    ← equality_iff (S.isHermitian_ham u) b.sorted b.eigen]
  have ht (x : m → ℝ) (f : Frame) :
      energy (S.ham x) w f = trv S.H0 (state w f) + S.dens (state w f) ⬝ᵥ x :=
    S.trv_ham x _
  rw [ht, hd] at ha hu
  rw [ht] at hb hv
  rw [ht, ht, hd]
  constructor <;> linarith

theorem self_fits : Fits a.E w a.basis a.basis := by
  intro k _ j
  have h : (∑ i ∈ Finset.Iic k.castSucc, ‖inner ℂ (a.basis j) (a.basis i)‖ ^ 2) =
      if j ≤ k.castSucc then (1 : ℝ) else 0 := by
    simp [orthonormal_iff_ite.mp a.basis.orthonormal, apply_ite norm]
  rw [h]
  exact ⟨fun hj => ite_eq_left (le_of_not_gt fun h' => hj.not_ge (a.sorted h'.le)),
    fun hj => ite_eq_right (fun h' => hj.not_ge (a.sorted h'))⟩

omit [Fintype m] in
def block (φ : Frame) (k : Fin n) : Submodule ℂ (d → ℂ) :=
  Submodule.span ℂ ((fun i => (φ i).ofLp) '' {i | i ≤ k.castSucc})

def Preserves (P : Submodule ℂ (d → ℂ)) (H : Matrix d d ℂ) : Prop :=
  ∀ x ∈ P, H *ᵥ x ∈ P

theorem block_le {φ : Frame} (k : Fin n) (h : Fits a.E w a.basis φ)
    (hw : w.w k.succ < w.w k.castSucc) (hg : a.E k.castSucc < a.E k.succ) :
    block φ k ≤ block a.basis k := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, hi, rfl⟩
  have hr : (φ i).ofLp = ∑ j, inner ℂ (a.basis j) (φ i) • (a.basis j).ofLp := by
    conv_lhs => rw [← a.basis.sum_repr' (φ i)]
    simp
  change (φ i).ofLp ∈ block a.basis k
  rw [hr]
  apply Submodule.sum_mem
  intro j _
  by_cases hj : j ≤ k.castSucc
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,hj,rfl⟩)
  have he := (h k hw j).2 (hg.trans_le (a.sorted (show k.succ ≤ j from lt_of_not_ge hj)))
  have hz := (Finset.sum_eq_zero_iff_of_nonneg
    (fun l _ => sq_nonneg ‖inner ℂ (a.basis j) (φ l)‖)).mp he i (Finset.mem_Iic.mpr hi)
  have ho : inner ℂ (a.basis j) (φ i) = 0 := by simpa using hz
  rw [ho, zero_smul]
  exact Submodule.zero_mem _

theorem common_block (hd : S.dens (state w a.basis) = S.dens (state w b.basis))
    (k : Fin n) (hw : w.w k.succ < w.w k.castSucc)
    (ha : a.E k.castSucc < a.E k.succ) (hb : b.E k.castSucc < b.E k.succ) :
    block a.basis k = block b.basis k := by
  obtain ⟨hx,hy⟩ := cross_fits a b w (self_fits a w) (self_fits b w) hd
  exact le_antisymm (block_le b w k hy hw hb) (block_le a w k hx hw ha)

lemma block_invariant (k : Fin n) : Preserves (block a.basis k) (S.ham v) := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,hi,rfl⟩ := hx
    rw [a.eigen]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,hi,rfl⟩)
  | zero => rw [mulVec_zero]; exact Submodule.zero_mem _
  | add x y _ _ h g => rw [mulVec_add]; exact Submodule.add_mem _ h g
  | smul z x _ h => rw [mulVec_smul]; exact Submodule.smul_mem _ z h

theorem difference_preserves (hd : S.dens (state w a.basis) = S.dens (state w b.basis))
    (k : Fin n) (hw : w.w k.succ < w.w k.castSucc)
    (ha : a.E k.castSucc < a.E k.succ) (hb : b.E k.castSucc < b.E k.succ) :
    Preserves (block a.basis k) (S.pot (v-u)) := by
  have hh := block_invariant b k
  rw [← common_block a b w hd k hw ha hb] at hh
  intro x hx
  rw [show S.pot (v-u) = S.ham v - S.ham u by rw [pot_sub, ham, ham]; abel, sub_mulVec]
  exact Submodule.sub_mem _ (block_invariant a k x hx) (hh x hx)

theorem unique_mod_scalar [DecidableEq d]
    (hd : S.dens (state w a.basis) = S.dens (state w b.basis))
    (hr : ∀ x, (∀ k : Fin n, w.w k.succ < w.w k.castSucc →
      a.E k.castSucc < a.E k.succ → b.E k.castSucc < b.E k.succ →
      Preserves (block a.basis k) (S.pot x)) → ∃ c : ℝ, S.pot x = (c : ℂ) • 1) :
    ∃ c : ℝ, S.pot (v-u) = (c : ℂ) • 1 :=
  hr _ (difference_preserves a b w hd)

omit [Fintype m] in
theorem flat_weights [DecidableEq d] (φ : Frame) (r : ℝ) (h : ∀ i, w.w i = r) :
    state w φ = (r : ℂ) • 1 := by
  simp only [state, h, ← Finset.smul_sum, sum_proj_eq_one]

end

end DFT.Scope.GOK
