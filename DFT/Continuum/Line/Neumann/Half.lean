/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import DFT.Continuum.Line.Neumann.Chain

/-!
# Fermionic Neumann states restricted to the chamber

The restriction lemmas of `Line/HalfSpace` and `Line/YoungChamber` with Neumann walls. The proofs
are unchanged: the cutoffs near the planes multiply Neumann test functions into Neumann test
functions, and the cosine truncations of a fermionic state vanish on the planes `xᵢ = xⱼ`.

* **`isWDN_half_of_bound`**, `IsWDN.congr_right`, **`isWDN_pairs_of_bound`**;
* `truncC_plane`, **`isWDN_RY`**: `1_R Ψ` has Neumann weak derivatives `1_R ∂ₖΨ`;
* `IsWDN.comp_pm`: weak derivatives after relabelling the particles.
-/

namespace DFT.Continuum.Line

open MeasureTheory Set SturmLiouville Real Filter Topology Sine

variable {n : ℕ}

theorem isWDN_half_of_bound {F G : Cfg n → ℝ} {k : Fin (n + 1)} (hF : MemLp F 2 (μN n))
    (hG : IsWDN k F G) {i j : Fin (n + 1)} (hij : i ≠ j) {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ᵐ x ∂μN n, |F x| ≤ L * |x j - x i|) :
    IsWDN k ((Hij i j).indicator F) ((Hij i j).indicator G) := by
  rw [Hij_eq_HalfL]
  refine isWDN_iff_isWDT.2 (isWDT_halfL hF (isWDN_iff_isWDT.1 hG) _ 0 (slab_of_bound (L := L) _ 0 ?_))
  filter_upwards [hL] with x hx
  rwa [sub_dotProduct, single_dotProduct, single_dotProduct, one_mul, one_mul, sub_zero,
    abs_sub_comm]

lemma IsWDN.congr_right {k : Fin (n + 1)} {F G G' : Cfg n → ℝ} (h : IsWDN k F G)
    (hG : G =ᵐ[μN n] G') : IsWDN k F G' :=
  (isWDN_iff_isWDT.1 h).congr_right hG

/-- **Restriction to a pair-inequality set**, for functions vanishing linearly on each plane. -/
theorem isWDN_pairs_of_bound {F G : Cfg n → ℝ} {k : Fin (n + 1)} (hF : MemLp F 2 (μN n))
    (hG : IsWDN k F G) (s : Finset (Fin (n + 1) × Fin (n + 1))) (hs : ∀ p ∈ s, p.1 ≠ p.2)
    (hL : ∀ p ∈ s, ∃ L, 0 ≤ L ∧ ∀ᵐ x ∂μN n, |F x| ≤ L * |x p.2 - x p.1|) :
    IsWDN k ((PairS s).indicator F) ((PairS s).indicator G) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have e : PairS (n := n) ∅ = univ := by ext x; simp [PairS]
    rw [e, indicator_univ, indicator_univ]; exact hG
  | insert p s hp ih =>
    have ih' := ih (fun q hq => hs q (Finset.mem_insert_of_mem hq))
      (fun q hq => hL q (Finset.mem_insert_of_mem hq))
    have hset : Hij p.1 p.2 ∩ PairS s = PairS (n := n) (insert p s) := by
      ext x; simp [PairS, Hij]
    have e : ∀ f : Cfg n → ℝ, (PairS (insert p s)).indicator f =
        (Hij p.1 p.2).indicator ((PairS s).indicator f) := fun f => by
      rw [indicator_indicator, hset]
    rw [e, e]
    obtain ⟨L, hL0, hLb⟩ := hL p (Finset.mem_insert_self p s)
    refine isWDN_half_of_bound (hF.indicator (measurableSet_PairS s).nullMeasurableSet) ih'
      (hs p (Finset.mem_insert_self p s)) hL0 ?_
    filter_upwards [hLb] with x hx
    by_cases h : x ∈ PairS s
    · rw [indicator_of_mem h]; exact hx
    · rw [indicator_of_notMem h, abs_zero]; positivity

/-! ### The chamber -/

/-- The cosine truncations of a fermionic state vanish on the planes `xᵢ = xⱼ`. -/
lemma truncC_plane {Ψ : Cfg n → ℝ} (hΨ : Ψ ∈ DomN .fer n) (M : ℕ) {i j : Fin (n + 1)}
    (hij : i ≠ j) {x : Cfg n} (hx : x i = x j) : truncC M Ψ x = 0 := by
  have hpm : pm (Equiv.swap i j) x = x := by
    funext l
    simp only [pm_apply]
    by_cases hli : l = i
    · subst hli; simp [hx]
    · by_cases hlj : l = j
      · subst hlj; simp [hx]
      · rw [Equiv.swap_apply_of_ne_of_ne hli hlj]
  have h := (truncC_mem hΨ M).2 (Equiv.swap i j) x
  rw [hpm, ch_fer, sgn, Equiv.Perm.sign_swap hij] at h
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul] at h
  linarith

/-- **Fermionic Neumann states restricted to the chamber.** -/
theorem isWDN_RY {Ψ : Cfg n → ℝ} (hΨ : Ψ ∈ DomN .fer n) (k : Fin (n + 1)) :
    IsWDN k ((RY (n + 1) n).indicator Ψ) ((RY (n + 1) n).indicator (dWN k Ψ)) := by
  set C := PairS (n := n) (pY (n + 1) n)
  have hCm : MeasurableSet C := measurableSet_PairS _
  suffices H : IsWDN k (C.indicator Ψ) (C.indicator (dWN k Ψ)) from
    (H.congr_ae (indicator_RY_ae Ψ)).congr_right (indicator_RY_ae _)
  refine ⟨(memLp_dWN (h1NW_of_mem hΨ) k).indicator hCm.nullMeasurableSet, fun φ hφ => ?_⟩
  have hdφ := continuous_dk_of_C1 hφ.1 k
  have hM : ∀ M, ∫ x, C.indicator (truncC M Ψ) x * dk k φ x ∂μN n =
      -∫ x, C.indicator (dk k (truncC M Ψ)) x * φ x ∂μN n := fun M => by
    have hP1 : ContDiff ℝ 1 (truncC M Ψ) := (contDiff_truncC M Ψ).of_le (by norm_num)
    refine (isWDN_pairs_of_bound (memLp_cont (continuous_truncC M Ψ))
      (isWDN_of_C1 hP1 k) (pY (n + 1) n) (fun p hp => ?_) (fun p hp => ?_)).2 φ hφ
    · exact (Finset.mem_filter.1 hp).2.1.ne
    · have hp' := (Finset.mem_filter.1 hp).2
      exact abs_le_of_plane' hP1 hp'.1.ne fun x hx => truncC_plane hΨ M hp'.1.ne hx
  have hg1 : MemLp (C.indicator (dk k φ)) 2 (μN n) :=
    (memLp_cont hdφ).indicator hCm.nullMeasurableSet
  have hg2 : MemLp (C.indicator φ) 2 (μN n) :=
    (memLp_cont hφ.1.continuous).indicator hCm.nullMeasurableSet
  have e1 : ∀ f : Cfg n → ℝ, ∫ x, C.indicator f x * dk k φ x ∂μN n =
      ∫ x, f x * C.indicator (dk k φ) x ∂μN n := fun f =>
    integral_congr_ae (ae_of_all _ fun x => by by_cases hx : x ∈ C <;> simp [hx])
  have e2 : ∀ f : Cfg n → ℝ, ∫ x, C.indicator f x * φ x ∂μN n =
      ∫ x, C.indicator φ x * f x ∂μN n := fun f =>
    integral_congr_ae (ae_of_all _ fun x => by by_cases hx : x ∈ C <;> simp [hx, mul_comm])
  have L1 := tendsto_integral_mul_of_L2 (fun M => memLp_cont (continuous_truncC M Ψ)) hΨ.1 hg1
    (tendsto_truncC hΨ.1)
  have L2 := tendsto_truncC_dk hΨ k hg2
  simp only [← e1] at L1
  simp only [← e2] at L2
  have heq : (fun M => ∫ x, C.indicator (truncC M Ψ) x * dk k φ x ∂μN n) =
      fun M => -∫ x, C.indicator (dk k (truncC M Ψ)) x * φ x ∂μN n := funext hM
  rw [heq] at L1
  exact tendsto_nhds_unique L1 L2.neg

/-- **Weak derivatives after relabelling the particles.** -/
lemma IsWDN.comp_pm {k : Fin (n + 1)} {f G : Cfg n → ℝ} (σ : Equiv.Perm (Fin (n + 1)))
    (h : IsWDN (σ⁻¹ k) f G) : IsWDN k (fun x => f (pm σ x)) (fun x => G (pm σ x)) :=
  (isWDN_iff_isWDT.1 h).comp_pm σ

end DFT.Continuum.Line
