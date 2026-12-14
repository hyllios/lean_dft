/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Lattice.Order.Blocks.Criterion

/-!
# Entropy cost near full polarization

## Main results

* A product lower bound on the zero-field partition function competes
  with the entropy of sectors close to saturation.
-/

namespace QM.ManyBody.XXZ.Blocks
open QM.ManyBody.Ising Finset Matrix NormedSpace Filter
open scoped Matrix.Norms.Operator
noncomputable section

variable {N : ℕ} {β Δ r t : ℝ}

def sitePressure (t : ℝ) := Real.log (1 + Real.exp (-t))

private lemma product_sum (N : ℕ) (t : ℝ) :
    (∑ a : Basis N, Real.exp (-t * a.val.card)) =
      Real.exp (sitePressure t * (Ising.box N).card) := by
  have he := prod_one_add (f := fun _ : Point => Real.exp (-t)) (Ising.box N)
  simp only [prod_const] at he
  rw [mul_comm (sitePressure t), Real.exp_nat_mul, sitePressure, Real.exp_log (by positivity),
    he, ← show configs N = (Ising.box N).powerset from rfl,
    sum_subtype (p := (· ∈ configs N)) _ (fun _ => Iff.rfl)]
  · simp only [← Real.exp_nat_mul, mul_comm (-t)]
  · exact inferInstanceAs (Fintype (Basis N))

private lemma wall_bound (a : Basis N) :
    ((walls a.val \ walls (Ising.box N)).card : ℝ) ≤ 4 * a.val.card := by
  have hs : (walls a.val \ walls (Ising.box N)) ⊆ frame a.val :=
    sdiff_subset.trans (filter_subset _ _)
  have he : (frame a.val).card ≤ a.val.card * 4 := by
    apply card_biUnion_le_card_mul
    intro x _
    unfold shell
    exact (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
      (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))))
  rw [mul_comm]
  exact_mod_cast (card_le_card hs).trans he

private lemma weight_lower (hb : 0 < β) (hd : 0 ≤ Δ) (a : Basis N) :
    Real.exp (-(2 * β * (1 + Δ)) * a.val.card) ≤ weight β Δ 0 a := by
  let v (i : Basis N) := -(2 * β * (1 + Δ)) * i.val.card
  have he := diagonal_compare (diagonal v) (fieldGen N β Δ 0) (isSymm_diagonal _)
    (field_symm _ _ _ _) (by intro i j hij; simp [hij]) (field_off N hb.le Δ 0)
    (fun _ => 0) (by
      intro t _ i j
      by_cases hij : i = j
      · subst j
        simp only [mul_zero, Real.exp_zero, one_mul, ↓reduceIte, add_zero, diagonal_apply_eq,
          fieldGen, freeHamiltonian, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, v]
        linarith only [mul_le_mul_of_nonneg_left (wall_bound i)
          (show 0 ≤ β * (1 + Δ) by positivity), mul_nonneg hb.le (hop_nonneg i i)]
      · simpa [hij] using field_off N hb.le Δ 0 i j hij) a
  rw [Matrix.exp_diagonal, diagonal_apply_eq, Pi.coe_exp, ← Real.exp_eq_exp_ℝ,
    Real.exp_zero, one_mul] at he
  exact he

theorem partition_floor (N : ℕ) (hb : 0 < β) (hd : 0 ≤ Δ) :
    Real.exp (sitePressure (2 * β * (1 + Δ)) * (Ising.box N).card) ≤ fieldZ N β Δ 0 := by
  rw [← product_sum]
  exact sum_le_sum fun a _ => weight_lower hb hd a

private lemma zero_rows (hb : 0 < β) (hd : 0 ≤ Δ) (a : Basis N) :
    ∑ b, fieldGen N β Δ 0 a b ≤ 0 := by
  have he : ∑ b, hopping N a b ≤ ((walls a.val \ walls (Ising.box N)).card : ℝ) := by
    simp_rw [Half.hop_internal]
    rw [sum_comm]
    refine le_trans (sum_le_sum (g := fun _ => (1:ℝ)) ?_) (by simp)
    intro e _
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    norm_cast
    exact card_le_one.mpr fun b hb c hc => Subtype.ext
      ((mem_filter.mp hb).2.symm.trans (mem_filter.mp hc).2)
  simp only [fieldGen, freeHamiltonian, Matrix.smul_apply, Matrix.sub_apply,
    diagonal_apply, zero_mul, sub_zero, smul_eq_mul, ← Finset.mul_sum, sum_sub_distrib,
    sum_ite_eq, mem_univ, ↓reduceIte]
  apply mul_nonpos_of_nonpos_of_nonneg (by linarith)
  linarith [mul_nonneg hd (Nat.cast_nonneg (α := ℝ)
    (walls a.val \ walls (Ising.box N)).card)]

private lemma tilted_sum (N : ℕ) (hb : 0 < β) (hd : 0 ≤ Δ) (t : ℝ) :
    (∑ a : Basis N, Real.exp (-t * a.val.card) * weight β Δ 0 a) ≤
      Real.exp (sitePressure t * (Ising.box N).card) := by
  let : Nonempty (Basis N) := ⟨plus N⟩
  let v (a : Basis N) := -t * a.val.card
  let H := fieldGen N β Δ 0
  have hs := field_symm N β Δ 0
  have hc : Commute (diagonal v) H :=
    commute_number β Δ v (fun a b hab => by simp [v, hab])
  have hl := log_rows (diagonal v) H (isSymm_diagonal _) hs (field_off N hb.le Δ 0)
    (fun _ => 0) (zero_rows hb hd)
  simp only [zero_mul, sum_const_zero, zero_div, sub_zero] at hl
  have he := (Real.log_le_log_iff (trace_positive _ ((isSymm_diagonal _).add hs))
    (trace_positive _ (isSymm_diagonal _))).mp hl
  rw [Matrix.exp_add_of_commute _ _ hc, Matrix.exp_diagonal] at he
  rw [← product_sum]
  simpa only [Matrix.trace, diag_apply, diagonal_mul, diagonal_apply_eq, Pi.coe_exp,
    ← Real.exp_eq_exp_ℝ, weight, H, v] using he

lemma tail_of_pressure (N : ℕ) (hb : 0 < β) (hd : 0 ≤ Δ) (ht : 0 < t) (r : ℝ) {p : ℝ}
    (hp : Real.exp (p * (Ising.box N).card) ≤ fieldZ N β Δ 0) :
    upperTail N β Δ r ≤
      Real.exp ((t * (1 / 2 - r) + sitePressure t - p) * (Ising.box N).card) := by
  let V : ℝ := (Ising.box N).card
  let u := t * (1 / 2 - r) * V
  let S := univ.filter (fun a : Basis N => r * V ≤ totalZ a)
  have he : (∑ a ∈ S, weight β Δ 0 a) ≤ Real.exp u * Real.exp (sitePressure t * V) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (tilted_sum N hb hd t) (Real.exp_pos _).le)
    rw [Finset.mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (show S ⊆ univ from subset_univ _)
      (fun a _ _ => mul_nonneg (Real.exp_pos _).le
        (mul_nonneg (Real.exp_pos _).le (weight_pos hb Δ 0 a))))
    apply sum_le_sum
    intro a ha
    rw [← mul_assoc, ← Real.exp_add]
    apply le_mul_of_one_le_left (weight_pos hb Δ 0 a)
    apply Real.one_le_exp_iff.mpr
    have hh := (mem_filter.mp ha).2
    rw [totalZ_count] at hh
    unfold u V at *
    linarith only [mul_le_mul_of_nonneg_left hh ht.le]
  rw [upperTail, div_le_iff₀ (field_pos _ _ _ _)]
  refine he.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hp
    (Real.exp_pos _).le))
  rw [← Real.exp_add, ← Real.exp_add]
  unfold u V
  exact le_of_eq (congrArg Real.exp (by ring))

/-- Zero-field measurements very close to saturation have an extensive
cost. The positive parameter t can be optimized at each threshold. -/
theorem tail_ceiling (N : ℕ) (hb : 0 < β) (hd : 0 ≤ Δ) (ht : 0 < t) (r : ℝ) :
    upperTail N β Δ r ≤ Real.exp ((t * (1 / 2 - r) + sitePressure t -
      sitePressure (2 * β * (1 + Δ))) * (Ising.box N).card) :=
  tail_of_pressure N hb hd ht r (partition_floor N hb hd)

lemma deficit_of_pressure (hb : 0 < β) (hd : 0 ≤ Δ) (ht : 0 < t) {p : ℝ}
    (hp : ∀ᶠ N in atTop, Real.exp (p * (Ising.box N).card) ≤ fieldZ N β Δ 0) :
    (p - sitePressure t) / t ≤ 1 / 2 - freeSpontaneous β Δ := by
  rw [div_le_iff₀ ht]
  by_contra! h
  let u := 1 / 2 - (p - sitePressure t) / t
  have hu : u < freeSpontaneous β Δ := by
    unfold u
    linarith [(lt_div_iff₀ ht).mpr h]
  obtain ⟨r,hur,hr⟩ := exists_between hu
  let d := p - sitePressure t - t * (1 / 2 - r)
  have hpos : 0 < d := by
    unfold u at hur
    unfold d
    linarith [(lt_div_iff₀ ht).mp (show 1 / 2 - r <
      (p - sitePressure t) / t by linarith)]
  obtain ⟨N,hN,hpN⟩ := (((spontaneous_iff hb).mp (le_refl (freeSpontaneous β Δ))
    r hr (d / 2) (by positivity)).and hp).exists
  have he := Real.exp_le_exp.mp (hN.trans (tail_of_pressure N hb hd ht r hpN))
  have hi := mul_pos hpos (volume_pos N)
  unfold d at he hi
  linarith only [hi, he]

/-- The gap to full saturation is positive at every finite temperature. -/
theorem deficit_bound (hb : 0 < β) (hd : 0 ≤ Δ) (ht : 0 < t) :
    (sitePressure (2 * β * (1 + Δ)) - sitePressure t) / t ≤
      1 / 2 - freeSpontaneous β Δ := by
  exact deficit_of_pressure hb hd ht (Eventually.of_forall fun N => partition_floor N hb hd)

theorem strict_deficit (hb : 0 < β) (hd : 0 ≤ Δ) : freeSpontaneous β Δ < 1 / 2 := by
  let b := 2 * β * (1 + Δ)
  have hh : 0 < b + 1 := by unfold b; positivity
  have hl : sitePressure (b + 1) < sitePressure b := by
    apply Real.log_lt_log (by positivity)
    exact add_lt_add_right (Real.exp_lt_exp.mpr (by linarith)) _
  exact sub_pos.mp ((div_pos (sub_pos.mpr hl) hh).trans_le (deficit_bound hb hd hh))

end
end QM.ManyBody.XXZ.Blocks
