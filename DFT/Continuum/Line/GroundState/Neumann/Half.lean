/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import DFT.Continuum.Line.GroundState.Neumann.Chain

/-!
# Fermionic Neumann states restricted to the chamber

The restriction lemmas of `Line/GroundState/UCP/HalfSpace` and `Line/GroundState/HK/Dirichlet/YoungChamber` with Neumann walls. The proofs
are unchanged: the cutoffs near the planes multiply Neumann test functions into Neumann test
functions, and the cosine truncations of a fermionic state vanish on the planes `xᵢ = xⱼ`.

* **`isWDN_half_of_bound`**, `IsWDN.congr_right`, **`isWDN_pairs_of_bound`**;
* `truncC_plane`, **`isWDN_RY`**: `1_R Ψ` has Neumann weak derivatives `1_R ∂ₖΨ`;
* `IsWDN.comp_pm`: weak derivatives after relabelling the particles.
-/

open DFT.Continuum.General

open QM.Finite QM.Spin

namespace DFT.Continuum.Line.GroundState

open MeasureTheory Set SturmLiouville Real Filter Topology Sine

variable {n : ℕ}

theorem isWDN_half_of_bound {F G : Cfg n → ℝ} {k : Fin (n + 1)} (hF : MemLp F 2 (μN n))
    (hG : IsWDN k F G) {i j : Fin (n + 1)} (hij : i ≠ j) {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ᵐ x ∂μN n, |F x| ≤ L * |x j - x i|) :
    IsWDN k ((Hij i j).indicator F) ((Hij i j).indicator G) := by
  rw [Hij_eq_HalfL]
  refine isWDN_iff_isWDT.2
    (isWDT_halfL hF (isWDN_iff_isWDT.1 hG) _ 0 (slab_of_bound (L := L) _ 0 ?_))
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
    IsWDN k ((PairS s).indicator F) ((PairS s).indicator G) :=
  isWDN_iff_isWDT.2 (isWDT_pairs_of_bound hF (isWDN_iff_isWDT.1 hG) s hs hL)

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
    IsWDN k ((RY (n + 1) n).indicator Ψ) ((RY (n + 1) n).indicator (dWN k Ψ)) :=
  isWDN_iff_isWDT.2 <| (wApprox_truncC hΨ k).isWDT_RY hΨ.1 (memLp_dWN (h1NW_of_mem hΨ) k)
    (fun M => isWDN_iff_isWDT.1 (isWDN_of_C1 ((contDiff_truncC M Ψ).of_le (by norm_num)) k))
    fun M p hp _ hx => truncC_plane hΨ M (Finset.mem_filter.1 hp).2.1.ne hx

/-- **Weak derivatives after relabelling the particles.** -/
lemma IsWDN.comp_pm {k : Fin (n + 1)} {f G : Cfg n → ℝ} (σ : Equiv.Perm (Fin (n + 1)))
    (h : IsWDN (σ⁻¹ k) f G) : IsWDN k (fun x => f (pm σ x)) (fun x => G (pm σ x)) :=
  (isWDN_iff_isWDT.1 h).comp_pm σ

end DFT.Continuum.Line.GroundState
