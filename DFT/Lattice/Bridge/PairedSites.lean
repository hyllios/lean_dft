/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.ModeRotation
import QM.ManyBody.Pairing

/-!
# An interacting pair source on two spinful sites

## Main results

* `ground_formula` expresses the normalized vector using pair creation operators.
* `ground_energy` proves that the ground energy on the full Fock space is −5.
* `ground_unique` identifies the entire ground eigenspace.
-/

namespace DFT.Lattice.Bridge.PairedSites

open Matrix QM.ManyBody
open scoped ComplexOrder
noncomputable section

private abbrev Config := Finset (Fin 4)
private abbrev Vec := Config → ℂ

/-- Site A precedes B, and up precedes down on each site. -/
def pairA : FockOp 4 := ann 1 * ann 0

def pairB : FockOp 4 := ann 3 * ann 2

def countA : FockOp 4 := num 0 + num 1

def countB : FockOp 4 := num 2 + num 3

/-- Repulsive intersite interaction, unit pair sources, and zero hopping. -/
def K : FockOp 4 :=
  (-5 / 4 : ℂ) • countA + (-5 / 3 : ℂ) • countB +
    (25 / 48 : ℂ) • (countA * countB) - (pairAᴴ + pairA + (pairBᴴ + pairB))

private def shift : FockOp 4 := K + (5 : ℂ) • 1

private lemma hermitian : shift.IsHermitian := by
  have hc : countB * countA = countA * countB := by
    apply Matrix.ext_of_mulVec_single
    intro i
    simp only [countA, countB, ← mulVec_mulVec, add_mulVec, mulVec_add, num_mulVec_single,
      mulVec_smul]
    module
  have hA : countAᴴ = countA := (num_isHermitian _).add (num_isHermitian _)
  have hB : countBᴴ = countB := (num_isHermitian _).add (num_isHermitian _)
  unfold IsHermitian shift K
  simp only [conjTranspose_add, conjTranspose_smul, conjTranspose_sub,
    conjTranspose_mul, conjTranspose_conjTranspose, hA, hB, hc, conjTranspose_one]
  simp [add_comm pairA, add_comm pairB]

/-- Unnormalized vector in the occupation basis. -/
def raw : Vec :=
  Pi.single ∅ 1 + (2 : ℂ) • Pi.single {0, 1} 1 + (3 : ℂ) • Pi.single {2, 3} 1 +
    (4 : ℂ) • Pi.single {0, 1, 2, 3} 1

def ground : Fock 4 := WithLp.toLp 2 ((↑(Real.sqrt 30) : ℂ)⁻¹ • raw)

theorem ground_formula :
    ground.ofLp = (↑(Real.sqrt 30) : ℂ)⁻¹ •
      ((1 + (2 : ℂ) • pairAᴴ + (3 : ℂ) • pairBᴴ +
        (4 : ℂ) • (pairAᴴ * pairBᴴ)) *ᵥ vac) := by
  simp only [ground, WithLp.ofLp_toLp, add_mulVec, one_mulVec, smul_mulVec, ← mulVec_mulVec,
    pairA, pairB, ann, conjTranspose_mul, conjTranspose_conjTranspose]
  norm_num [vac, raw, jwSign, below, Finset.filter_insert, Finset.filter_singleton,
    cre_mulVec_single, mulVec_smul, -Matrix.mulVec_single,
    ← mulVec_mulVec]

private lemma adj_ann (i : Fin 4) : (ann i)ᴴ = cre i := conjTranspose_conjTranspose _

local macro "rows" : tactic => `(tactic|
  (simp only [shift, K, countA, countB, pairA, pairB, add_mulVec, sub_mulVec,
     smul_mulVec, one_mulVec, ← mulVec_mulVec, num_mulVec, conjTranspose_mul, adj_ann,
     Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ann_mulVec, cre_mulVec]
   norm_num [jwSign, below, Finset.filter_insert, Finset.filter_singleton,
     Finset.erase_insert, Finset.erase_insert_of_ne, Finset.insert_comm]))

private lemma rows_paired (x : Vec) :
    (shift *ᵥ x) ∅ = 5 * x ∅ - (x {0, 1} + x {2, 3}) ∧
    (shift *ᵥ x) {0, 1} = 5 / 2 * x {0, 1} - (x ∅ + x {0, 1, 2, 3}) ∧
    (shift *ᵥ x) {2, 3} = 5 / 3 * x {2, 3} - (x ∅ + x {0, 1, 2, 3}) ∧
    (shift *ᵥ x) {0, 1, 2, 3} = 5 / 4 * x {0, 1, 2, 3} - (x {0, 1} + x {2, 3}) := by
  rows
  rw [show ({0, 2, 3, 1} : Config) = {0, 1, 2, 3} by decide]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

private def outside (s : Config) : Prop :=
  s ≠ ∅ ∧ s ≠ {0, 1} ∧ s ≠ {2, 3} ∧ s ≠ {0, 1, 2, 3}

private lemma enumerate (s : Config) (h : outside s) :
    s = {0} ∨ s = {1} ∨ s = {2} ∨ s = {3} ∨
    s = {0, 2} ∨ s = {0, 3} ∨ s = {1, 2} ∨ s = {1, 3} ∨
    s = {0, 1, 2} ∨ s = {0, 1, 3} ∨ s = {0, 2, 3} ∨ s = {1, 2, 3} := by
  revert h s
  unfold outside
  decide

-- In a sector with a single occupation, at most one pair can move.
set_option maxHeartbeats 800000 in -- heartbeats: check fermionic signs in twelve rows.
private lemma rows_outside (x : Vec) {s : Config} (h : outside s) :
    ∃ d : ℝ, 1 < d ∧ ((shift *ᵥ x) s = ↑d * x s ∨
      ∃ t, outside t ∧ (shift *ᵥ x) s = ↑d * x s - x t) := by
  rcases enumerate s h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl
  · refine ⟨15 / 4, by norm_num, .inr ⟨{2, 3, 0}, by unfold outside; decide, ?_⟩⟩
    rows; ring
  · refine ⟨15 / 4, by norm_num, .inr ⟨{2, 3, 1}, by unfold outside; decide, ?_⟩⟩
    rows; ring
  · refine ⟨10 / 3, by norm_num, .inr ⟨{0, 1, 2}, by unfold outside; decide, ?_⟩⟩
    rows; ring
  · refine ⟨10 / 3, by norm_num, .inr ⟨{0, 1, 3}, by unfold outside; decide, ?_⟩⟩
    rows; ring
  · refine ⟨125 / 48, by norm_num, .inl ?_⟩
    rows; ring
  · refine ⟨125 / 48, by norm_num, .inl ?_⟩
    rows; ring
  · refine ⟨125 / 48, by norm_num, .inl ?_⟩
    rows; ring
  · refine ⟨125 / 48, by norm_num, .inl ?_⟩
    rows; ring
  · refine ⟨15 / 8, by norm_num, .inr ⟨{2}, by unfold outside; decide, ?_⟩⟩
    rows; ring
  · refine ⟨15 / 8, by norm_num, .inr ⟨{3}, by unfold outside; decide, ?_⟩⟩
    rows; ring
  · refine ⟨35 / 24, by norm_num, .inr ⟨{0}, by unfold outside; decide, ?_⟩⟩
    rows; ring
  · refine ⟨35 / 24, by norm_num, .inr ⟨{1}, by unfold outside; decide, ?_⟩⟩
    rows; ring

lemma raw_values : raw ∅ = 1 ∧ raw {0, 1} = 2 ∧ raw {2, 3} = 3 ∧ raw {0, 1, 2, 3} = 4 := by
  norm_num [raw, Pi.single_apply, Finset.ext_iff, Fin.forall_fin_succ]

private lemma raw_zero {s : Config} (h : outside s) : raw s = 0 := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  simp [raw, h₁, h₂, h₃, h₄]

private lemma raw_kernel : shift *ᵥ raw = 0 := by
  obtain ⟨h₀, ha, hb, hf⟩ := rows_paired raw
  obtain ⟨v₀, va, vb, vf⟩ := raw_values
  funext s
  by_cases hs : outside s
  · obtain ⟨d, _, h | ⟨t, ht, h⟩⟩ := rows_outside raw hs
    · simp [h, raw_zero hs]
    · simp [h, raw_zero hs, raw_zero ht]
  · unfold outside at hs
    simp only [not_and_or, not_not] at hs
    rcases hs with rfl | rfl | rfl | rfl <;> norm_num [h₀, ha, hb, hf, v₀, va, vb, vf]

private lemma shift_norm {d E : ℝ} (hd : 0 < d) (hE : E ≤ 0) {x y : ℂ}
    (h : (d : ℂ) * x - y = E • x) :
    (d - E) * ‖x‖ = ‖y‖ := by
  have he : (↑(d - E) : ℂ) * x = y := by
    rw [Complex.real_smul] at h
    rw [Complex.ofReal_sub, sub_mul]
    linear_combination h
  have hh := congrArg norm he
  rwa [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < d - E)] at hh

-- A largest coefficient outside the paired sector contradicts strict diagonal dominance.
private lemma vanish_outside {E : ℝ} (hE : E ≤ 0) {x : Vec} (hx : shift *ᵥ x = E • x)
    {s : Config} (hs : outside s) : x s = 0 := by
  classical
  let T := Finset.univ.filter outside
  have mem (i) (hi : outside i) : i ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
  obtain ⟨r, hr, hm⟩ := T.exists_max_image (fun i => ‖x i‖) ⟨s, mem s hs⟩
  obtain ⟨d, hd, he⟩ := rows_outside x (Finset.mem_filter.mp hr).2
  have hu : (d - E) * ‖x r‖ ≤ ‖x r‖ := by
    rcases he with he | ⟨t, ht, he⟩
    · have h := shift_norm (d := d) (x := x r) (y := 0) (by linarith) hE
        (by rw [sub_zero, ← he, hx, Pi.smul_apply])
      rw [h, norm_zero]
      exact norm_nonneg _
    · rw [shift_norm (d := d) (x := x r) (y := x t) (by linarith) hE
        (by rw [← he, hx, Pi.smul_apply])]
      exact hm t (mem t ht)
  by_contra hn
  have hp := (norm_pos_iff.mpr hn).trans_le (hm s (mem s hs))
  exact hu.not_gt (lt_mul_of_one_lt_left hp (by linarith))

private lemma bound {E d : ℝ} (hd : 0 < d) (hE : E ≤ 0) {x y z : ℂ}
    (h : (d : ℂ) * x - (y + z) = E • x) :
    (d - E) * ‖x‖ ≤ ‖y‖ + ‖z‖ := (shift_norm hd hE h).trans_le (norm_add_le y z)

private lemma vanish {E : ℝ} (hE : E ≤ 0) {x : Vec} (hx : shift *ᵥ x = E • x)
    (hz : E < 0 ∨ x ∅ = 0) : x = 0 := by
  obtain ⟨h₀, ha, hb, hf⟩ := rows_paired x
  rw [hx] at h₀ ha hb hf
  have u := bound (d := 5) (by norm_num) hE (x := x ∅) (y := x {0, 1}) (z := x {2, 3})
    (by push_cast; exact h₀.symm)
  have v := bound (d := 5 / 2) (by norm_num) hE (x := x {0, 1}) (y := x ∅)
    (z := x {0, 1, 2, 3}) (by push_cast; exact ha.symm)
  have w := bound (d := 5 / 3) (by norm_num) hE (x := x {2, 3}) (y := x ∅)
    (z := x {0, 1, 2, 3}) (by push_cast; exact hb.symm)
  have z := bound (d := 5 / 4) (by norm_num) hE (x := x {0, 1, 2, 3}) (y := x {0, 1})
    (z := x {2, 3}) (by push_cast; exact hf.symm)
  have weak (s : Config) : E * ‖x s‖ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hE (norm_nonneg _)
  have ev : x ∅ = 0 := by
    rcases hz with h | h
    · by_contra hn
      have hh := mul_neg_of_neg_of_pos h (norm_pos_iff.mpr hn)
      linarith only [u, v, w, z, hh, weak {0, 1}, weak {2, 3}, weak {0, 1, 2, 3}]
    · exact h
  rw [ev, norm_zero] at v w
  funext s
  by_cases hs : outside s
  · exact vanish_outside hE hx hs
  unfold outside at hs
  simp only [not_and_or, not_not] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact ev
  all_goals
    apply norm_le_zero_iff.mp
    linarith only [v, w, z, weak {0, 1}, weak {2, 3}, weak {0, 1, 2, 3},
      norm_nonneg (x {0, 1}), norm_nonneg (x {2, 3}), norm_nonneg (x {0, 1, 2, 3})]

lemma raw_dot (y : Vec) :
    star raw ⬝ᵥ y = y ∅ + 2 * y {0, 1} + 3 * y {2, 3} + 4 * y {0, 1, 2, 3} := by
  have he : star raw = raw := by
    funext s
    simp [raw, Pi.single_apply, apply_ite (star : ℂ → ℂ)]
  rw [he, raw]
  simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, single_dotProduct, one_mul]

lemma ground_expectation (T : FockOp 4) :
    star ground.ofLp ⬝ᵥ T *ᵥ ground.ofLp = (star raw ⬝ᵥ T *ᵥ raw) / 30 := by
  have hs : (↑(Real.sqrt 30) : ℂ) ^ 2 = 30 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 30)
  have hn : (↑(Real.sqrt 30) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 30)).ne'
  simp only [ground, WithLp.ofLp_toLp, star_smul, mulVec_smul, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, star_inv₀, Complex.star_def, Complex.conj_ofReal]
  field_simp
  rw [hs, mul_comm]

lemma ground_unit : ‖ground‖ = 1 := by
  have h := ground_expectation 1
  obtain ⟨v₀, va, vb, vf⟩ := raw_values
  rw [one_mulVec, one_mulVec, raw_dot, v₀, va, vb, vf, dotProduct_comm,
    ← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K] at h
  have hs : (↑‖ground‖ : ℂ) ^ 2 = 1 := h.trans (by norm_num)
  have ht : ‖ground‖ ^ 2 = 1 := by exact_mod_cast hs
  nlinarith [norm_nonneg ground]

private lemma shift_zero (x : Vec) :
    shift *ᵥ x = 0 ↔ K *ᵥ x = (-5 : ℂ) • x := by
  rw [shift, add_mulVec, smul_mulVec, one_mulVec, neg_smul, eq_neg_iff_add_eq_zero]

/-- A normalized eigenvector and a positive semidefinite shift on all sixteen configurations. -/
theorem ground_energy :
    ‖ground‖ = 1 ∧ K *ᵥ ground.ofLp = (-5 : ℂ) • ground.ofLp ∧
    (K + (5 : ℂ) • 1).PosSemidef := by
  refine ⟨ground_unit, (shift_zero _).mp ?_, hermitian.posSemidef_iff_eigenvalues_nonneg.mpr ?_⟩
  · rw [ground, WithLp.ofLp_toLp, mulVec_smul, raw_kernel, smul_zero]
  · intro i
    change 0 ≤ hermitian.eigenvalues i
    by_contra! h
    have hz := vanish h.le (hermitian.mulVec_eigenvectorBasis i) (Or.inl h)
    exact hermitian.eigenvectorBasis.orthonormal.ne_zero i ((WithLp.ofLp_eq_zero 2).mp hz)

/-- The ground eigenspace is precisely the complex line spanned by the displayed state. -/
theorem ground_unique (x : Vec) :
    K *ᵥ x = (-5 : ℂ) • x ↔ ∃ z : ℂ, x = z • ground.ofLp := by
  rw [← shift_zero]
  constructor
  · intro hx
    have hk : shift *ᵥ (x - x ∅ • raw) = (0 : ℝ) • (x - x ∅ • raw) := by
      rw [mulVec_sub, hx, mulVec_smul, raw_kernel, smul_zero, sub_zero, zero_smul]
    have hz := vanish le_rfl hk (Or.inr (by simp [raw_values.1]))
    have hn : (↑(Real.sqrt 30) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 30)).ne'
    refine ⟨x ∅ * ↑(Real.sqrt 30), ?_⟩
    rw [ground, WithLp.ofLp_toLp, smul_smul, mul_assoc, mul_inv_cancel₀ hn, mul_one]
    exact sub_eq_zero.mp hz
  · rintro ⟨z, rfl⟩
    rw [mulVec_smul, (shift_zero _).mpr ground_energy.2.1, smul_zero]

end

end DFT.Lattice.Bridge.PairedSites
