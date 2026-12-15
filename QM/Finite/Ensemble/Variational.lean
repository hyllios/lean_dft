/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Finite.GibbsVariational

/-!
# Gross–Oliveira–Kohn variational principle

For a fixed list of decreasing weights, the lowest energy is attained
by placing them on a basis of increasing energy. Only strict weight
drops constrain the trial subspaces. No gap at a cutoff is needed.

## Main results

* `minimum` gives the attained ensemble minimum.
* `equality_iff` characterizes all minimizing bases, including degeneracies.
* `two_weight_minimum` reads an excitation gap from the weight dependence.
-/

namespace QM.Finite.Ensemble

open Matrix Finset
open scoped ComplexOrder
noncomputable section

variable {d : ℕ}

private lemma summation_by_parts (w z : Fin (d + 1) → ℝ)
    (ht : ∑ j, z j = 0) :
    ∑ i, w i * z i = ∑ k : Fin d, (w k.castSucc - w k.succ) *
      ∑ i ∈ Iic k.castSucc, z i := by
  let f := fun k : Fin (d + 1) => w k * ∑ i ∈ Iic k, z i
  have step (k : Fin d) : (w k.castSucc - w k.succ) * (∑ i ∈ Iic k.castSucc, z i) =
      f k.castSucc - f k.succ + w k.succ * z k.succ := by
    have hi : Iic k.succ = insert k.succ (Iic k.castSucc) := by
      ext t
      simp only [mem_Iic, mem_insert, Fin.ext_iff, Fin.le_def, Fin.val_succ, Fin.val_castSucc]
      omega
    have hn : k.succ ∉ Iic k.castSucc := by simp
    unfold f
    rw [hi, sum_insert hn]
    ring
  have htel : (∑ k : Fin d, f k.castSucc) + f (Fin.last d) = f 0 + ∑ k : Fin d, f k.succ :=
    (Fin.sum_univ_castSucc f).symm.trans (Fin.sum_univ_succ f)
  have hall : Iic (Fin.last d) = univ := by ext; simp [Fin.le_last]
  have hlast : f (Fin.last d) = 0 := by simp [f, hall, ht]
  have hzero : f 0 = w 0 * z 0 := by simp [f]
  simp_rw [step]
  rw [Fin.sum_univ_succ, sum_add_distrib, sum_sub_distrib]
  linarith

section Comparison

variable {P : Fin d → Fin d → ℝ} {E : Fin d → ℝ}

/-- Weight of energy eigenvector j in the first k+1 trial vectors. -/
private def mass (P : Fin d → Fin d → ℝ) (k j : Fin d) := ∑ i ∈ Iic k, P i j

private def excess (P : Fin d → Fin d → ℝ) (E : Fin d → ℝ) (i : Fin d) :=
  (∑ j, P i j * E j) - E i

private lemma excess_sum (hc : ∀ j, ∑ i, P i j = 1) :
    ∑ i, excess P E i = 0 := by
  unfold excess
  rw [sum_sub_distrib, sum_comm]
  simp only [← sum_mul, hc, one_mul, sub_self]

private lemma prefix_bound (hE : Monotone E) (hp : ∀ i j, 0 ≤ P i j)
    (hr : ∀ i, ∑ j, P i j = 1) (hc : ∀ j, ∑ i, P i j = 1) (k : Fin d) :
    0 ≤ ∑ i ∈ Iic k, excess P E i ∧
    ((∑ i ∈ Iic k, excess P E i) = 0 ↔
      ∀ j, (E j < E k → mass P k j = 1) ∧ (E k < E j → mass P k j = 0)) := by
  let a := fun j => if j ∈ Iic k then (1 : ℝ) else 0
  let b := mass P k
  let f := fun j => (b j - a j) * (E j - E k)
  have hb (j) : b j ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨sum_nonneg (fun i _ => hp i j),
      (sum_le_sum_of_subset_of_nonneg (subset_univ (Iic k)) (fun i _ _ => hp i j)).trans_eq (hc j)⟩
  have hsum : ∑ j, b j = ∑ j, a j := by
    unfold b mass a
    rw [sum_comm]
    simp only [hr, sum_ite_mem, univ_inter]
  have he : ∑ i ∈ Iic k, excess P E i = ∑ j, f j := by
    have hcut : ∑ j, a j * E j = ∑ i ∈ Iic k, E i := by
      simp only [a, ite_mul, one_mul, zero_mul, sum_ite_mem, univ_inter]
    have hzero : (∑ j, (b j - a j)) = 0 := by rw [sum_sub_distrib, hsum, sub_self]
    unfold excess f
    simp only [mul_sub]
    rw [sum_sub_distrib, sum_comm, ← hcut, sum_sub_distrib,
      ← sum_mul, hzero, zero_mul, sub_zero]
    simp only [sub_mul, sum_sub_distrib, b, mass, sum_mul]
  have hf (j) : 0 ≤ f j ∧ (f j = 0 ↔
      (E j < E k → b j = 1) ∧ (E k < E j → b j = 0)) := by
    obtain ⟨h0, h1⟩ := hb j
    rcases lt_trichotomy (E j) (E k) with h | h | h
    · have ha : a j = 1 := ite_eq_left (mem_Iic.mpr (hE.reflect_lt h).le)
      unfold f; rw [ha]
      exact ⟨mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith),
        by simp [mul_eq_zero, sub_eq_zero, h, h.ne, h.not_gt]⟩
    · simp [f, h]
    · have ha : a j = 0 := ite_eq_right (by rw [mem_Iic]; exact (hE.reflect_lt h).not_ge)
      simp [f, ha, mul_nonneg h0 (sub_nonneg.mpr h.le), h, h.not_gt, h.ne',
        mul_eq_zero, sub_eq_zero]
  rw [he, sum_eq_zero_iff_of_nonneg (fun j _ => (hf j).1)]
  exact ⟨sum_nonneg fun j _ => (hf j).1, by simp only [mem_univ, forall_const, (hf _).2, b]⟩

end Comparison

/-- The prescribed spectrum in decreasing order, including all zero weights. -/
structure Weights (m : ℕ) where
  w : Fin m → ℝ
  ordered : Antitone w
  nonneg : ∀ i, 0 ≤ w i
  total : ∑ i, w i = 1

variable {α : Type*} [Fintype α]
local notation "Basis " m => OrthonormalBasis (Fin m) ℂ (EuclideanSpace ℂ α)

/-- Fixed weights in a trial basis. -/
def state (p : Weights d) (φ : Basis d) : Matrix α α ℂ :=
  ∑ i, (p.w i : ℂ) • proj (φ i)

theorem is_state (p : Weights d) (φ : Basis d) :
    (state p φ).PosSemidef ∧ trace (state p φ) = 1 := by
  constructor
  · apply posSemidef_sum
    intro i _
    exact (posSemidef_vecMulVec_self_star (φ i).ofLp).smul (by exact_mod_cast p.nonneg i)
  · rw [state, trace_sum]
    simp_rw [trace_smul, proj, IsHermitian.trace_vecMulVec_star (φ.orthonormal.1 _),
      smul_eq_mul, mul_one]
    rw [← Complex.ofReal_sum, p.total, Complex.ofReal_one]

/-- Trial ensemble energy. -/
def energy (H : Matrix α α ℂ) (p : Weights d) (φ : Basis d) : ℝ :=
  (trace (state p φ * H)).re

private def overlap (u φ : Basis d) (i j : Fin d) : ℝ :=
  ‖inner ℂ (u j) (φ i)‖ ^ 2

private lemma rows (u φ : Basis d) (i : Fin d) : ∑ j, overlap u φ i j = 1 := by
  unfold overlap
  rw [u.sum_sq_norm_inner_right, φ.orthonormal.1 i, one_pow]

private lemma cols (u φ : Basis d) (j : Fin d) : ∑ i, overlap u φ i j = 1 := by
  unfold overlap
  rw [φ.sum_sq_norm_inner_left, u.orthonormal.1 j, one_pow]

variable {H : Matrix α α ℂ} {E : Fin (d + 1) → ℝ}
  {u : OrthonormalBasis (Fin (d + 1)) ℂ (EuclideanSpace ℂ α)}

private lemma expansion (hH : H.IsHermitian)
    (hu : ∀ j, H *ᵥ (u j).ofLp = (E j : ℂ) • (u j).ofLp)
    (p : Weights (d + 1)) (φ : Basis (d + 1)) :
    energy H p φ = ∑ i, p.w i * ∑ j, overlap u φ i j * E j := by
  rw [energy, state, Matrix.sum_mul, trace_sum, Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.smul_mul, trace_smul, smul_eq_mul, trace_proj_mul,
    hH.dotProduct_mulVec_eq_sum u hu, Complex.mul_re]
  change p.w i * (↑(∑ j, overlap u φ i j * E j) : ℂ).re -
    0 * (↑(∑ j, overlap u φ i j * E j) : ℂ).im = _
  rw [Complex.ofReal_re, zero_mul, sub_zero]

/-- At each strict weight drop the trial space contains the spectral space
below the cutoff and excludes the one above. The boundary energy is free. -/
def Fits (E : Fin (d + 1) → ℝ) (p : Weights (d + 1)) (u φ : Basis (d + 1)) : Prop :=
  ∀ k : Fin d, p.w k.succ < p.w k.castSucc → ∀ j,
    (E j < E k.castSucc → (∑ i ∈ Iic k.castSucc, ‖inner ℂ (u j) (φ i)‖ ^ 2) = 1) ∧
    (E k.castSucc < E j → (∑ i ∈ Iic k.castSucc, ‖inner ℂ (u j) (φ i)‖ ^ 2) = 0)

private lemma comparison (hH : H.IsHermitian) (hE : Monotone E)
    (hu : ∀ j, H *ᵥ (u j).ofLp = (E j : ℂ) • (u j).ofLp)
    (p : Weights (d + 1)) (φ : Basis (d + 1)) :
    (∑ i, p.w i * E i) ≤ energy H p φ ∧
    (energy H p φ = ∑ i, p.w i * E i ↔ Fits E p u φ) := by
  let z := excess (overlap u φ) E
  let f := fun k : Fin d => (p.w k.castSucc - p.w k.succ) * ∑ i ∈ Iic k.castSucc, z i
  have he : energy H p φ - ∑ i, p.w i * E i = ∑ k, f k := by
    rw [expansion hH hu, ← sum_sub_distrib]
    simpa only [z, f, excess, mul_sub] using
      summation_by_parts p.w (excess (overlap u φ) E) (excess_sum (cols u φ))
  have hk (k : Fin d) := prefix_bound hE (P := overlap u φ) (fun i j => sq_nonneg _)
    (rows u φ) (cols u φ) k.castSucc
  have hf (k : Fin d) (_ : k ∈ univ) : 0 ≤ f k :=
    mul_nonneg (sub_nonneg.mpr (p.ordered (Fin.castSucc_le_succ k))) (hk k).1
  rw [← sub_nonneg, ← sub_eq_zero, he, sum_eq_zero_iff_of_nonneg hf]
  refine ⟨sum_nonneg hf, ?_⟩
  constructor
  · intro h k hlt
    exact (hk k).2.mp ((mul_eq_zero.mp (h k (mem_univ k))).resolve_left
      (sub_pos.mpr hlt).ne')
  · intro h k _
    rcases (p.ordered (Fin.castSucc_le_succ k)).eq_or_lt with ht | ht
    · exact mul_eq_zero_of_left (sub_eq_zero.mpr ht.symm) _
    · exact mul_eq_zero_of_right _ ((hk k).2.mpr (h k ht))

/-- The equality criterion tests only the cumulative subspaces at strict drops. -/
theorem equality_iff (hH : H.IsHermitian) (hE : Monotone E)
    (hu : ∀ j, H *ᵥ (u j).ofLp = (E j : ℂ) • (u j).ofLp)
    (p : Weights (d + 1)) (φ : Basis (d + 1)) :
    energy H p φ = ∑ i, p.w i * E i ↔ Fits E p u φ :=
  (comparison hH hE hu p φ).2

/-- Gross–Oliveira–Kohn minimum for an arbitrary ordered spectrum of weights. -/
theorem minimum (hH : H.IsHermitian) (hE : Monotone E)
    (hu : ∀ j, H *ᵥ (u j).ofLp = (E j : ℂ) • (u j).ofLp)
    (p : Weights (d + 1)) :
    IsLeast (Set.range (energy H p)) (∑ i, p.w i * E i) := by
  refine ⟨⟨u, ?_⟩, ?_⟩
  · rw [energy, state, Matrix.sum_mul, trace_sum, Complex.re_sum]
    refine sum_congr rfl fun i _ => ?_
    have hn : star (u i).ofLp ⬝ᵥ (u i).ofLp = 1 := by
      rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
        inner_self_eq_one_of_norm_eq_one (u.orthonormal.1 i)]
    rw [Matrix.smul_mul, trace_smul, smul_eq_mul, trace_proj_mul,
      hu i, dotProduct_smul, smul_eq_mul, hn, mul_one, ← Complex.ofReal_mul,
      Complex.ofReal_re]
  · rintro _ ⟨φ, rfl⟩
    exact (comparison hH hE hu p φ).1

/-- The ground and first excited levels carry all the weight. -/
def twoWeights (d : ℕ) (p : ℝ) (hp : 0 ≤ p) (hh : p ≤ 1 / 2) : Weights (d + 2) where
  w i := if i.val = 0 then 1 - p else if i.val = 1 then p else 0
  ordered := by
    intro i j hij
    rw [Fin.le_def] at hij
    dsimp only
    split_ifs <;> first | omega | linarith
  nonneg := by
    intro i
    split_ifs <;> linarith
  total := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp

/-- The minimum is affine in the second weight, with slope the excitation gap. -/
theorem two_weight_minimum {F : Fin (d + 2) → ℝ} {b : Basis (d + 2)}
    (hH : H.IsHermitian) (hF : Monotone F)
    (hb : ∀ j, H *ᵥ (b j).ofLp = (F j : ℂ) • (b j).ofLp)
    (p : ℝ) (hp : 0 ≤ p) (hh : p ≤ 1 / 2) :
    IsLeast (Set.range (energy H (twoWeights d p hp hh))) (F 0 + p * (F 1 - F 0)) := by
  have he : ∑ i, (twoWeights d p hp hh).w i * F i = F 0 + p * (F 1 - F 0) := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp [twoWeights]
    ring
  rw [← he]
  exact minimum hH hF hb (twoWeights d p hp hh)

end

end QM.Finite.Ensemble
