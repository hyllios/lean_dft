/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.BoseLattice.Vacuum

/-!
# Totality and Gram kernel of lattice coherent vectors

## Main results

* `series_unique` recovers the coefficients of a convergent coherent series.
* `packet_total` and `packet_inner` characterize the coherent family.
-/

namespace DFT.Lattice.Bridge.BoseLattice.Paired

open QM.ManyBody.BoseMode Matrix
open scoped InnerProductSpace ComplexConjugate ComplexOrder
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open Filter Topology Submodule

/-- Product coherent vector in the original site number basis. -/
def packet (w : ι → ℂ) := tensor fun i ↦ coherent (w i)

lemma packet_scale (w : ι → ℂ) (i : ι) (u : ℂ) (m : ι → ℕ) :
    packet (Function.update w i (w i * u)) m = packet w m * u ^ m i := by
  change (∏ j, coherent _ (m j)) = (∏ j, coherent (w j) (m j)) * _
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun j ↦ coherent (w j) (m j)) (Finset.mem_univ i)]
  have he : (∏ j ∈ Finset.univ.erase i, coherent (Function.update w i (w i * u) j) (m j)) =
      ∏ j ∈ Finset.univ.erase i, coherent (w j) (m j) :=
    Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [he, Function.update_self, coherent_apply, coherent_apply, mul_pow]
  ring

omit [DecidableEq ι] in
private lemma restrict {a : (ι → ℕ) → ℂ}
    (h : ∀ w, HasSum (fun m ↦ a m * packet w m) 0) (i : ι) (n : ℕ) (w : ι → ℂ) :
    HasSum (fun m ↦ (if m i = n then a m else 0) * packet w m) 0 := by
  classical
  let g (m : ι → ℕ) := m i
  let f (m : ι → ℕ) := a m * packet w m
  let b (k : ℕ) := ∑' m : g ⁻¹' {k}, f m
  have hh (u : ℂ) : HasSum (fun k ↦ b k * u ^ k) 0 := by
    refine ((h (Function.update w i (w i * u))).tsum_fiberwise g).congr_fun fun k ↦ ?_
    unfold b
    rw [← tsum_mul_right]
    refine tsum_congr fun m ↦ ?_
    have he : m.val i = k := m.property
    rw [packet_scale, he, ← mul_assoc]
  have he : b n = 0 := congrFun
    (coefficients (f := fun _ ↦ 0) (b := fun _ ↦ 0) hh (by intro u; simp)) n
  unfold b at he
  rw [tsum_subtype] at he
  have hs : Summable ((g ⁻¹' {n}).indicator f) := (h w).summable.indicator _
  refine (hs.hasSum_iff.mpr he).congr_fun fun m ↦ ?_
  simp [Set.indicator, f, g, ite_mul]

omit [DecidableEq ι] in
lemma series_unique {a : (ι → ℕ) → ℂ} (h : ∀ w, HasSum (fun m ↦ a m * packet w m) 0)
    (r : ι → ℕ) : a r = 0 := by
  classical
  have hu (s : Finset ι) (w : ι → ℂ) :
      HasSum (fun m ↦ (if ∀ i ∈ s, m i = r i then a m else 0) * packet w m) 0 := by
    induction s using Finset.induction_on generalizing w with
    | empty => simpa using h w
    | @insert i s _ ih =>
      simpa only [Finset.forall_mem_insert, ite_and] using restrict ih i (r i) w
  have hh := hu Finset.univ 1
  simp only [Finset.mem_univ, forall_const, ← funext_iff, ite_mul, zero_mul] at hh
  have he := hh.unique (hasSum_single r (by intro m hm; simp [hm]))
  rw [ite_eq_left rfl] at he
  have hn : packet (1 : ι → ℂ) r ≠ 0 := by
    change (∏ i, coherent 1 (r i)) ≠ 0
    simp [Finset.prod_ne_zero_iff, rootFact_ne]
  exact (mul_eq_zero.mp he.symm).resolve_right hn

omit [DecidableEq ι] in
lemma series (x : Space ι) (w : ι → ℂ) :
    HasSum (fun m ↦ conj (x m) * packet w m) ⟪x, packet w⟫_ℂ := by
  refine (lp.hasSum_inner (𝕜 := ℂ) x (packet w)).congr_fun fun m ↦ ?_
  rw [RCLike.inner_apply, mul_comm]

omit [DecidableEq ι] in
lemma packet_total : (span ℂ (Set.range (packet (ι := ι)))).topologicalClosure = ⊤ := by
  apply topologicalClosure_eq_top_iff.mpr
  apply eq_bot_iff.mpr
  intro v hv
  have hh (w : ι → ℂ) := series v w
  have he (w : ι → ℂ) : ⟪v, packet w⟫_ℂ = 0 :=
    (mem_orthogonal' _ _).mp hv _ (subset_span (Set.mem_range_self w))
  simp_rw [he] at hh
  change v = 0
  apply lp.ext
  funext m
  simpa using series_unique hh m

omit [DecidableEq ι] in
lemma tensor_inner (u v : ι → Ladder) :
    ⟪tensor u, tensor v⟫_ℂ = ∏ i, ⟪u i, v i⟫_ℂ := by
  classical
  let box (N : ℕ) := Fintype.piFinset fun _ : ι ↦ Finset.range N
  have ht : Tendsto box atTop atTop := by
    refine tendsto_atTop.mpr fun s ↦ (eventually_all_finset s).mpr fun m _ ↦ ?_
    simp only [box, Fintype.mem_piFinset, Finset.mem_range, eventually_all]
    exact fun i ↦ eventually_gt_atTop (m i)
  have hs : Tendsto (fun s : Finset (ι → ℕ) ↦ ∑ m ∈ s, ⟪tensor u m, tensor v m⟫_ℂ)
      atTop (𝓝 ⟪tensor u, tensor v⟫_ℂ) := lp.hasSum_inner _ _
  apply tendsto_nhds_unique (hs.comp ht)
  have hh := tendsto_finsetProd Finset.univ fun i _ ↦
    (lp.hasSum_inner (𝕜 := ℂ) (u i) (v i)).tendsto_sum_nat
  simpa only [Function.comp_def, box, Finset.prod_univ_sum, tensor, RCLike.inner_apply,
    map_prod, Finset.prod_mul_distrib] using hh

omit [DecidableEq ι] in
lemma packet_inner (z w : ι → ℂ) :
    ⟪packet z, packet w⟫_ℂ = Complex.exp (star z ⬝ᵥ w) := by
  simp [packet, tensor_inner, inner_coherent, dotProduct, Complex.exp_sum]

lemma packet_inc (w : ι → ℂ) (i : ι) (m : ι → ℕ) :
    (Real.sqrt (m i + 1 : ℝ) : ℂ) * packet w (inc i m) = packet w m * w i := by
  let u (j : ι) := coherent (w j)
  have he := insert_factor u i (u i) m
  rw [Function.update_eq_self] at he
  change _ * tensor u (inc i m) = tensor u m * w i
  rw [factor, he]
  have hr : rootFact (m i + 1) = (Real.sqrt (m i + 1 : ℝ) : ℂ) * rootFact (m i) := by
    simp [rootFact, Nat.factorial_succ, Real.sqrt_mul (by positivity : 0 ≤ (m i : ℝ) + 1)]
  simp only [u, coherent_apply, hr, pow_succ]
  have hp := Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos_of_pos (by positivity : 0 < (m i : ℝ) + 1)).ne'
  field_simp

/-- Single creation action, stated without a domain assumption on other modes. -/
def Raised (i : ι) (x z : Space ι) :=
  (∀ m, z (inc i m) = (Real.sqrt (m i + 1 : ℝ) : ℂ) * x m) ∧
  ∀ m, m i = 0 → z m = 0

private def entry (i : ι) (x : Space ι) (m : ι → ℕ) :=
  (Real.sqrt (m i : ℝ) : ℂ) * x (m - Pi.single i 1)

omit [Fintype ι] in
private lemma entry_inc (i : ι) (x : Space ι) (m : ι → ℕ) :
    entry i x (inc i m) = (Real.sqrt (m i + 1 : ℝ) : ℂ) * x m := by
  have he : inc i m - Pi.single i 1 = m := by funext j; simp [inc]
  simp [entry, he]

private lemma entry_series (i : ι) (x : Space ι) (w : ι → ℂ) :
    HasSum (fun m ↦ conj (entry i x m) * packet w m) (⟪x, packet w⟫_ℂ * w i) := by
  have hi : Function.Injective (inc i) := fun _ _ he ↦ add_right_cancel he
  apply (hi.hasSum_iff fun m hm ↦ ?_).mp
  · refine ((series x w).mul_right (w i)).congr_fun fun m ↦ ?_
    simp only [Function.comp_apply, entry_inc, map_mul, Complex.conj_ofReal]
    rw [mul_assoc (conj (x m)), ← packet_inc]
    ring
  · have he : m i = 0 := by_contra fun hn ↦ hm (predecessor i m hn)
    simp [entry, he]

theorem raised_iff (i : ι) (x z : Space ι) :
    Raised i x z ↔ ∀ w, ⟪z, packet w⟫_ℂ = ⟪x, packet w⟫_ℂ * w i := by
  constructor
  · intro h w
    refine (series z w).unique ((entry_series i x w).congr_fun fun m ↦ ?_)
    by_cases hm : m i = 0
    · simp [entry, hm, h.2 m hm]
    obtain ⟨n, rfl⟩ := predecessor i m hm
    rw [h.1, entry_inc]
  · intro h
    have hh (w : ι → ℂ) := (series z w).sub (entry_series i x w)
    simp only [h, sub_self, ← sub_mul] at hh
    have he (m : ι → ℕ) : z m = entry i x m :=
      (starRingEnd ℂ).injective (sub_eq_zero.mp (series_unique hh m))
    exact ⟨fun m ↦ (he _).trans (entry_inc i x m), fun m hm ↦ by simp [he, entry, hm]⟩

end
end DFT.Lattice.Bridge.BoseLattice.Paired
