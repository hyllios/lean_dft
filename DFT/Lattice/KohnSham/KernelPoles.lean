/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Interlacing and finite poles of scalar response kernels

The variable is squared frequency. A spectrum with n gaps has n+1 distinct
bright transitions, after combining coincident lines and omitting dark ones.
All singularities are tested by punctured limits on the real axis.

## Main results

* `unique_zero` and `zero_derivative` give one simple zero per gap.
* `kernel_residue` and `removable_iff` characterize cancellation at every point.
* `single_transition_count` counts the poles for one Kohn–Sham transition.
-/

namespace DFT.Lattice.KohnSham.ScalarResponse

open Filter Topology Set
noncomputable section

/-- Finite Lehmann data with positive strengths in squared frequency. -/
structure Spectrum (n : ℕ) where
  b : Fin (n + 1) → ℝ
  a : Fin (n + 1) → ℝ
  ordered : StrictMono b
  positive : ∀ i, 0 < b i
  bright : ∀ i, 0 < a i

variable {n m : ℕ} (S : Spectrum n) (K : Spectrum m)

/-- Scalar response away from its transition energies. -/
def response (z : ℝ) : ℝ := ∑ i, S.a i / (z - S.b i)

/-- Exclude transition energies explicitly, since division in Lean is total. -/
def Regular (x : ℝ) : Prop := ∀ i, x ≠ S.b i

/-- The gap after transition i. -/
def gap (i : Fin n) : Set ℝ := Ioo (S.b i.castSucc) (S.b i.succ)

private lemma side (i : Fin n) (k : Fin (n + 1)) :
    S.b k ≤ S.b i.castSucc ∨ S.b i.succ ≤ S.b k := by
  by_cases h : k ≤ i.castSucc
  · exact .inl (S.ordered.monotone h)
  · exact .inr (S.ordered.monotone (show i.val + 1 ≤ k.val from lt_of_not_ge h))

private lemma regular_gap {i : Fin n} {x : ℝ} (hx : x ∈ gap S i) : Regular S x := by
  intro k
  rcases side S i k with h | h
  · exact (h.trans_lt hx.1).ne'
  · exact (hx.2.trans_le h).ne

private lemma continuous_response {x : ℝ} (hx : Regular S x) :
    ContinuousAt (response S) x := by
  unfold response
  fun_prop (disch := exact sub_ne_zero.mpr (hx _))

private lemma decreasing (i : Fin n) : StrictAntiOn (response S) (gap S i) := by
  intro x hx y hy hxy
  apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
  intro k _
  have hp : 0 < (x - S.b k) * (y - S.b k) := by
    rcases side S i k with h | h
    · exact mul_pos (sub_pos.mpr (h.trans_lt hx.1)) (sub_pos.mpr (h.trans_lt hy.1))
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr (hx.2.trans_le h))
        (sub_neg.mpr (hy.2.trans_le h))
  have he : S.a k / (x - S.b k) - S.a k / (y - S.b k) =
      S.a k * (y - x) / ((x - S.b k) * (y - S.b k)) := by
    field_simp [sub_ne_zero.mpr (regular_gap S hx k), sub_ne_zero.mpr (regular_gap S hy k)]
    ring
  exact sub_pos.mp (he.symm ▸ div_pos (mul_pos (S.bright k) (sub_pos.mpr hxy)) hp)

-- Removing the line at i leaves a function continuous through its transition.
private lemma transition (i : Fin (n + 1)) :
    Tendsto (fun z => (z - S.b i) * response S z) (𝓝[≠] S.b i) (𝓝 (S.a i)) := by
  let R (z : ℝ) := ∑ j ∈ Finset.univ.erase i, S.a j / (z - S.b j)
  have hc : ContinuousAt R (S.b i) := by
    refine tendsto_finsetSum _ fun j hj => ?_
    exact continuousAt_const.div (continuousAt_id.sub continuousAt_const)
      (sub_ne_zero.mpr (S.ordered.injective.ne (Finset.mem_erase.mp hj).1.symm))
  have h : ContinuousAt (fun z => (z - S.b i) * R z + S.a i) (S.b i) := by fun_prop
  have ht := h.tendsto.mono_left (nhdsWithin_le_nhds (s := {S.b i}ᶜ))
  simp only [sub_self, zero_mul, zero_add] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  change z ≠ S.b i at hz
  unfold response
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), mul_add, mul_div_cancel₀ _ (sub_ne_zero.mpr hz)]

/-- Exactly one zero strictly between successive transitions. -/
theorem unique_zero (i : Fin n) : ∃! x, x ∈ gap S i ∧ response S x = 0 := by
  obtain ⟨c, hl, hr⟩ := exists_between (S.ordered (show i.castSucc < i.succ from Fin.castSucc_lt_succ))
  have pos (j) := (transition S j).eventually (lt_mem_nhds (S.bright j))
  obtain ⟨u, hu, hu', hu''⟩ := ((pos i.castSucc).filter_mono
    (nhdsGT_le_nhdsNE _) |>.and (show ∀ᶠ z in 𝓝[>] S.b i.castSucc,
      z ∈ Ioo (S.b i.castSucc) c from Ioo_mem_nhdsGT hl)).exists
  obtain ⟨v, hv, hv'', hv'⟩ := ((pos i.succ).filter_mono
    (nhdsLT_le_nhdsNE _) |>.and (show ∀ᶠ z in 𝓝[<] S.b i.succ,
      z ∈ Ioo c (S.b i.succ) from Ioo_mem_nhdsLT hr)).exists
  have sub : Icc u v ⊆ gap S i := fun _ h => ⟨hu'.trans_le h.1, h.2.trans_lt hv'⟩
  have hc : ContinuousOn (response S) (Icc u v) :=
    fun _ h => (continuous_response S (regular_gap S (sub h))).continuousWithinAt
  have hp : 0 < response S u := pos_of_mul_pos_right hu (sub_nonneg.mpr hu'.le)
  have hn : response S v < 0 := lt_of_not_ge fun h =>
    (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hv'.le) h)) hv
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc' (hu''.trans hv'').le hc
    (show (0 : ℝ) ∈ Icc (response S v) (response S u) from ⟨hn.le, hp.le⟩)
  exact ⟨x, ⟨sub hx, he⟩, fun y hy =>
    (decreasing S i).injOn hy.1 (sub hx) (hy.2.trans he.symm)⟩

/-- Conversely, each regular zero lies between successive transitions. -/
theorem gap_of_zero {x : ℝ} (hx : Regular S x) (hz : response S x = 0) :
    ∃ i, x ∈ gap S i := by
  let A := Finset.univ.filter fun k => S.b k < x
  have ha : A.Nonempty := by
    by_contra he
    have h (k) : x < S.b k := lt_of_le_of_ne (le_of_not_gt fun h =>
      he ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩) (hx k)
    exact (Finset.sum_neg (fun k _ => div_neg_of_pos_of_neg (S.bright k)
      (sub_neg.mpr (h k))) Finset.univ_nonempty).ne hz
  let j := A.max' ha
  have hj : S.b j < x := (Finset.mem_filter.mp (A.max'_mem ha)).2
  have hjn : j.val < n := by
    by_contra h
    have hlt (k : Fin (n + 1)) : S.b k < x := (S.ordered.monotone (show k ≤ j by omega)).trans_lt hj
    exact (Finset.sum_pos (fun k _ => div_pos (S.bright k) (sub_pos.mpr (hlt k)))
      Finset.univ_nonempty).ne' hz
  let i : Fin n := ⟨j.val, hjn⟩
  refine ⟨i, hj, lt_of_le_of_ne (le_of_not_gt fun h => ?_) (hx _)⟩
  have hb : i.succ ≤ j := Finset.le_max' A _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  exact (not_le_of_gt (show i.castSucc < i.succ from Fin.castSucc_lt_succ)) hb

-- A divided difference that extends through the diagonal at a regular point.
private def factor (x z : ℝ) :=
  ∑ i, -S.a i / ((x - S.b i) * (z - S.b i))

private lemma factor_diff {x : ℝ} (hx : Regular S x) :
    DifferentiableAt ℝ (factor S x) x := by
  unfold factor
  fun_prop (disch := exact mul_ne_zero (sub_ne_zero.mpr (hx _)) (sub_ne_zero.mpr (hx _)))

private lemma factor_eq {x z : ℝ} (hx : Regular S x) (hz : Regular S z) :
    response S z - response S x = (z - x) * factor S x z := by
  unfold response factor
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  field_simp [sub_ne_zero.mpr (hx i), sub_ne_zero.mpr (hz i)]
  ring

private lemma nearby {x : ℝ} (hx : Regular S x) : ∀ᶠ z in 𝓝[≠] x, Regular S z := by
  unfold Regular
  exact eventually_all.mpr fun i => eventually_nhdsWithin_of_eventually_nhds
    (eventually_ne_nhds (hx i))

private lemma deriv_eq {x : ℝ} (hx : Regular S x) :
    deriv (response S) x = factor S x x := by
  suffices HasDerivAt (response S) (factor S x x) x from this.deriv
  rw [hasDerivAt_iff_tendsto_slope]
  apply ((factor_diff S hx).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [nearby S hx, self_mem_nhdsWithin] with z hz hne
  change z ≠ x at hne
  rw [slope_def_field, factor_eq S hx hz, mul_div_cancel_left₀ _ (sub_ne_zero.mpr hne)]

/-- The derivative is negative at every regular argument, in particular at each zero. -/
theorem zero_derivative {x : ℝ} (hx : Regular S x) : deriv (response S) x < 0 := by
  rw [deriv_eq S hx]
  exact Finset.sum_neg (fun i _ => div_neg_of_neg_of_pos (neg_neg_of_pos (S.bright i))
    (mul_self_pos.mpr (sub_ne_zero.mpr (hx i)))) Finset.univ_nonempty

/-- Coefficient of the singular term of the inverse response. -/
def inverseResidue (x : ℝ) : ℝ := by
  classical
  exact if Regular S x ∧ response S x = 0 then (deriv (response S) x)⁻¹ else 0

private lemma inverse_ne_zero (x : ℝ) :
    inverseResidue S x ≠ 0 ↔ Regular S x ∧ response S x = 0 := by
  classical
  unfold inverseResidue
  split
  · next h => exact iff_of_true (inv_ne_zero (zero_derivative S h.1).ne) h
  · next h => simp [h]

private lemma offset_limit (x : ℝ) :
    Tendsto (fun z => z - x) (𝓝[≠] x) (𝓝 0) := by
  simpa using (tendsto_nhdsWithin_of_tendsto_nhds
    (s := {x}ᶜ) (tendsto_id (x := 𝓝 x))).sub_const x

-- After subtracting the singular term, even a shared zero admits a finite limit.
private lemma inverse_regular_part (x : ℝ) :
    ∃ c : ℝ, Tendsto (fun z => (response S z)⁻¹ - inverseResidue S x / (z - x))
      (𝓝[≠] x) (𝓝 c) := by
  classical
  by_cases hx : Regular S x
  · by_cases he : response S x = 0
    · have hne : factor S x x ≠ 0 := (deriv_eq S hx) ▸ (zero_derivative S hx).ne
      have hd := ((factor_diff S hx).inv hne).hasDerivAt.tendsto_slope
      refine ⟨_, hd.congr' ?_⟩
      filter_upwards [nearby S hx] with z hz
      have h := factor_eq S hx hz
      rw [he, sub_zero] at h
      rw [slope_def_field, h, inverseResidue, ite_eq_left ⟨hx, he⟩, deriv_eq S hx]
      rw [mul_inv_rev, sub_div]
      simp only [Pi.inv_apply, div_eq_mul_inv]
    · refine ⟨(response S x)⁻¹, ?_⟩
      simp only [inverseResidue, he, and_false, ite_false, zero_div, sub_zero]
      exact ((continuous_response S hx).inv₀ he).continuousWithinAt
  · obtain ⟨i, rfl⟩ := not_forall.mp hx |>.imp fun i h => not_ne_iff.mp h
    have h := (transition S i).inv₀ (S.bright i).ne'
    have h0 := offset_limit (S.b i)
    refine ⟨0, ?_⟩
    have hlim := h.mul h0
    rw [mul_zero] at hlim
    apply hlim.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    change z ≠ S.b i at hz
    simp only [inverseResidue, hx, false_and, ite_false, zero_div, sub_zero, mul_inv_rev,
      mul_assoc, inv_mul_cancel₀ (sub_ne_zero.mpr hz), mul_one]

/-- Scalar Dyson kernel with Kohn–Sham spectrum K and interacting spectrum S. -/
def kernel (z : ℝ) := (response K z)⁻¹ - (response S z)⁻¹

private lemma regular_part (x : ℝ) :
    ∃ c : ℝ, Tendsto (fun z => kernel S K z -
      (inverseResidue K x - inverseResidue S x) / (z - x)) (𝓝[≠] x) (𝓝 c) := by
  obtain ⟨s, hs⟩ := inverse_regular_part S x
  obtain ⟨k, hk⟩ := inverse_regular_part K x
  refine ⟨k - s, (hk.sub hs).congr' ?_⟩
  filter_upwards with z
  rw [kernel, sub_div]
  ring

/-- Residue with respect to squared frequency, including shared zeros. -/
theorem kernel_residue (x : ℝ) :
    Tendsto (fun z => (z - x) * kernel S K z) (𝓝[≠] x)
      (𝓝 (inverseResidue K x - inverseResidue S x)) := by
  obtain ⟨c, hc⟩ := regular_part S K x
  have h0 := offset_limit x
  have h := (h0.mul hc).add_const (inverseResidue K x - inverseResidue S x)
  rw [zero_mul, zero_add] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  change z ≠ x at hz
  rw [mul_sub, mul_div_cancel₀ _ (sub_ne_zero.mpr hz), sub_add_cancel]

/-- The singularity is removable precisely when the two inverse residues agree. -/
theorem removable_iff (x : ℝ) :
    (∃ c : ℝ, Tendsto (kernel S K) (𝓝[≠] x) (𝓝 c)) ↔
      inverseResidue K x = inverseResidue S x := by
  constructor
  · rintro ⟨c, hc⟩
    have h0 := offset_limit x
    have h := tendsto_nhds_unique (kernel_residue S K x) (h0.mul hc)
    exact sub_eq_zero.mp (h.trans (zero_mul c))
  · intro h
    simpa only [h, sub_self, zero_div, sub_zero] using regular_part S K x

/-- A real simple pole is detected by its nonzero punctured residue. -/
def IsPole (f : ℝ → ℝ) (x : ℝ) : Prop :=
  ∃ r : ℝ, r ≠ 0 ∧ Tendsto (fun z => (z - x) * f z) (𝓝[≠] x) (𝓝 r)

theorem pole_iff (x : ℝ) :
    IsPole (kernel S K) x ↔ inverseResidue K x ≠ inverseResidue S x := by
  constructor
  · rintro ⟨r, hr, ht⟩ he
    exact hr ((tendsto_nhds_unique ht (kernel_residue S K x)).trans (sub_eq_zero.mpr he))
  · exact fun h => ⟨_, sub_ne_zero.mpr h, kernel_residue S K x⟩

/-- A single bright Kohn–Sham transition leaves one finite real pole per gap. -/
theorem single_transition_count (K₁ : Spectrum 0) :
    {x | IsPole (kernel S K₁) x}.ncard = n := by
  have poles (x : ℝ) : IsPole (kernel S K₁) x ↔ Regular S x ∧ response S x = 0 := by
    have h : inverseResidue K₁ x = 0 := by
      by_contra hn
      obtain ⟨hr, hz⟩ := (inverse_ne_zero K₁ x).mp hn
      obtain ⟨i, _⟩ := gap_of_zero K₁ hr hz
      exact Fin.elim0 i
    rw [pole_iff, h, ne_comm, inverse_ne_zero]
  choose z hz using fun i => (unique_zero S i).exists
  have mono : StrictMono z := by
    intro i j hij
    exact (hz i).1.2.trans_le (S.ordered.monotone (show i.succ ≤ j.castSucc from hij))
      |>.trans (hz j).1.1
  have hset : {x | IsPole (kernel S K₁) x} = range z := by
    ext x
    rw [mem_ofPred, poles]
    constructor
    · rintro ⟨hr, he⟩
      obtain ⟨i, hi⟩ := gap_of_zero S hr he
      exact ⟨i, (unique_zero S i).unique (hz i) ⟨hi, he⟩⟩
    · rintro ⟨i, rfl⟩
      exact ⟨regular_gap S (hz i).1, (hz i).2⟩
  rw [hset, ncard_range_of_injective mono.injective, Nat.card_eq_fintype_card, Fintype.card_fin]

end
end DFT.Lattice.KohnSham.ScalarResponse
