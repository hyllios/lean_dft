/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.LinearAlgebra.Dimension.Finrank
import QM.ManyBody.Lattice.LiebReflection

/-!
# Lieb's theorem for the attractive Hubbard model

This module proves Lieb's theorem 1(b) (E. H. Lieb, PRL 62, 1201 (1989)) for the attractive
Hubbard model on any finite connected graph `G`, with real symmetric hopping `t` nonzero on every
edge of `G` and site-dependent attractive interaction `U_x < 0` at every site.

From the matrix-space reflection positivity and Perron–Frobenius theorems of
`QM.ManyBody.Lattice.LiebReflection`, we establish:
1. In the balanced sector `upDnSector M n n` (`n ≤ M`), the ground space is one-dimensional and
   spanned by a state `Ψ` whose coefficient matrix `coeffMat n Ψ` is positive definite
   (**L1**, **L2**).
2. The unique `(n, n)` ground state overlaps the doubly-occupied singlet basis state `|α↑ ∪ α↓⟩`
   (since `(coeffMat n Ψ) α α > 0`), forcing `S² Ψ = 0` and hence `S⁺ Ψ = S⁻ Ψ = 0`.
3. By the spin-ladder norm identity `‖S⁻ φ‖² - ‖S⁺ φ‖² = (N↑ - N↓) ‖φ‖²`, every unbalanced sector
   `(a, b)` with `a + b = 2n` and `a ≠ n` has strictly higher ground energy than `(n, n)`.
   Consequently the ground state in the full `2n`-electron sector `numSector (M + M) (2 * n)` is
   unique and has total spin `S = 0` (**L3**).
4. Explicit sanity instances for the attractive 2-site dimer and 3-site path follow directly from
   the general theorem (**L4**).

## Main results

* `QM.ManyBody.hubbard_attractive_posDef` (**L1**): unique `(n, n)` ground state with positive
  definite `coeffMat n Ψ`.
* `QM.ManyBody.hubbard_attractive_unique_upDnSector` (**L2**): `finrank = 1` in `upDnSector M n n`.
* `QM.ManyBody.hubbard_attractive_unique` (**L3**): Lieb's theorem 1(b) — unique ground state with
  `S² = 0` in `numSector (M + M) (2 * n)`.
* `QM.ManyBody.hubbardDimer_attractive`, `QM.ManyBody.hubbardPath3_attractive` (**L4**): proved
  instances on `pathGraph 2` and `pathGraph 3`.
-/

namespace QM.ManyBody

open Matrix Finset
open scoped ComplexOrder

variable {M : ℕ}

/-! ### L1 and L2: Positivity and uniqueness in `upDnSector M n n` -/

/-- **L1 (Positivity and uniqueness in `upDnSector M n n`)**: for real symmetric `t` nonzero on
every edge of a connected graph `G`, `U_x < 0` on every site, and `n ≤ M`, the `(n, n)` ground
space is spanned by a state `Ψ` with `(coeffMat n Ψ).PosDef`. -/
theorem hubbard_attractive_posDef {t : Matrix (Fin M) (Fin M) ℝ} (ht : t.IsSymm)
    {G : SimpleGraph (Fin M)} (hG : G.Connected) (hGt : ∀ x y, G.Adj x y → t x y ≠ 0)
    {U : Fin M → ℝ} (hU : ∀ x, U x < 0) {n : ℕ} (hn : n ≤ M) :
    ∃ (E : ℝ) (Ψ : Fock (M + M)), IsGroundEnergyOn (hubbardHam t U) (upDnSector M n n) E ∧
      eigenspaceOn (hubbardHam t U) (upDnSector M n n) E = Submodule.span ℂ {Ψ} ∧
      (coeffMat n Ψ).PosDef := by
  have hH := hubbardHam_isHermitian ht U
  have hu := hubbardHam_commute_numUp t U
  have hd := hubbardHam_commute_numDn t U
  obtain ⟨E, hGE, hvarF⟩ := sectorSubmatrix_ground hH hu hd hn hn
  have hboundM : ∀ W : Matrix (Conf M n) (Conf M n) ℂ,
      E * (Wᴴ * W).trace.re ≤ (Wᴴ * liebOp t U n W).trace.re := by
    intro W
    have hmem := fromCoeffMat_mem n W
    have h := hGE.1 (fromCoeffMat n W) hmem
    rw [norm_sq_eq_trace_coeffMat hmem, inner_eq_trace_coeffMat hmem, coeffMat_hubbardHam ht,
      coeffMat_fromCoeffMat] at h
    exact h
  have hvarM : ∀ W : Matrix (Conf M n) (Conf M n) ℂ,
      (Wᴴ * liebOp t U n W).trace.re = E * (Wᴴ * W).trace.re →
      liebOp t U n W = (E : ℂ) • W := by
    intro W hW
    have hmem := fromCoeffMat_mem n W
    have hFeq : (inner ℂ (fromCoeffMat n W) (toFockCLM (hubbardHam t U) (fromCoeffMat n W))).re =
        E * ‖fromCoeffMat n W‖ ^ 2 := by
      rw [norm_sq_eq_trace_coeffMat hmem, inner_eq_trace_coeffMat hmem, coeffMat_hubbardHam ht,
        coeffMat_fromCoeffMat]
      exact hW
    have hEig := hvarF (fromCoeffMat n W) hmem hFeq
    have hC := congrArg (coeffMat n) hEig
    rw [coeffMat_hubbardHam ht, coeffMat_smul, coeffMat_fromCoeffMat] at hC
    exact hC
  have hexM : ∃ W : Matrix (Conf M n) (Conf M n) ℂ, W ≠ 0 ∧ liebOp t U n W = (E : ℂ) • W := by
    obtain ⟨Ψ, hΨmem, hΨ0, hΨE⟩ := hGE.2
    refine ⟨coeffMat n Ψ, ?_, ?_⟩
    · intro h0
      apply hΨ0
      rw [← fromCoeffMat_coeffMat hΨmem, h0]
      apply PiLp.ext; intro w; simp [fromCoeffMat]
    · rw [← coeffMat_hubbardHam ht, hΨE, coeffMat_smul]
  obtain ⟨W₀, hW₀PD, hW₀E, hW₀uniq⟩ :=
    liebOp_exists_posDef_unique ht hG hGt hU hn hboundM hvarM hexM
  set Ψ₀ := fromCoeffMat n W₀
  have hΨ₀mem : Ψ₀ ∈ upDnSector M n n := fromCoeffMat_mem n W₀
  have hΨ₀eig : toFockCLM (hubbardHam t U) Ψ₀ = (E : ℂ) • Ψ₀ := by
    have hmemH : toFockCLM (hubbardHam t U) Ψ₀ ∈ upDnSector M n n :=
      mem_upDnSector_of_commute hu hd hΨ₀mem
    rw [← fromCoeffMat_coeffMat hmemH, coeffMat_hubbardHam ht, coeffMat_fromCoeffMat, hW₀E,
      fromCoeffMat_smul]
  refine ⟨E, Ψ₀, hGE, ?_, ?_⟩
  · apply le_antisymm
    · intro Ψ hΨ
      rw [eigenspaceOn, Submodule.mem_inf, Module.End.mem_eigenspace_iff] at hΨ
      have hΨE : toFockCLM (hubbardHam t U) Ψ = (E : ℂ) • Ψ := hΨ.2
      have hW : liebOp t U n (coeffMat n Ψ) = (E : ℂ) • coeffMat n Ψ := by
        rw [← coeffMat_hubbardHam ht, hΨE, coeffMat_smul]
      obtain ⟨c, hc⟩ := hW₀uniq (coeffMat n Ψ) hW
      rw [Submodule.mem_span_singleton]
      refine ⟨c, ?_⟩
      rw [← fromCoeffMat_coeffMat hΨ.1, hc, fromCoeffMat_smul]
    · rw [Submodule.span_singleton_le_iff_mem, eigenspaceOn, Submodule.mem_inf,
        Module.End.mem_eigenspace_iff]
      exact ⟨hΨ₀mem, hΨ₀eig⟩
  · rw [coeffMat_fromCoeffMat]
    exact hW₀PD

/-- **L2 (Uniqueness in `upDnSector M n n`)**: the `(n, n)` ground eigenspace has dimension `1`. -/
theorem hubbard_attractive_unique_upDnSector {t : Matrix (Fin M) (Fin M) ℝ} (ht : t.IsSymm)
    {G : SimpleGraph (Fin M)} (hG : G.Connected) (hGt : ∀ x y, G.Adj x y → t x y ≠ 0)
    {U : Fin M → ℝ} (hU : ∀ x, U x < 0) {n : ℕ} (hn : n ≤ M) :
    ∃ E : ℝ, IsGroundEnergyOn (hubbardHam t U) (upDnSector M n n) E ∧
      Module.finrank ℂ (eigenspaceOn (hubbardHam t U) (upDnSector M n n) E) = 1 := by
  obtain ⟨E, Ψ, hGE, hspan, hPD⟩ := hubbard_attractive_posDef ht hG hGt hU hn
  have hΨ0 : Ψ ≠ 0 := by
    obtain ⟨s, _, hs⟩ := Finset.exists_subset_card_eq (s := (univ : Finset (Fin M)))
      (by simpa using hn)
    have hpos : 0 < (coeffMat n Ψ ⟨s, hs⟩ ⟨s, hs⟩).re :=
      (Complex.pos_iff.mp (hPD.diag_pos (i := ⟨s, hs⟩))).1
    intro h0
    rw [h0] at hpos
    simp [coeffMat] at hpos
  refine ⟨E, hGE, ?_⟩
  rw [hspan, finrank_span_singleton hΨ0]

/-! ### Spin ladder helpers and sector decomposition -/

lemma inner_self_re_eq_norm_sq (v : Fock (M + M)) :
    (inner ℂ v v).re = ‖v‖ ^ 2 := by
  rw [inner_self_eq_norm_sq_to_K]
  norm_cast

lemma inner_toFockCLM_conjTranspose (A : FockOp (M + M)) (Φ Ψ : Fock (M + M)) :
    inner ℂ Φ (toFockCLM A Ψ) = inner ℂ (toFockCLM Aᴴ Φ) Ψ := by
  have h : toFockCLM Aᴴ = ContinuousLinearMap.adjoint (toFockCLM A) := by
    rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star]
    rfl
  rw [h, ContinuousLinearMap.adjoint_inner_left]

lemma inner_spinPlus_right (Φ Ψ : Fock (M + M)) :
    inner ℂ Φ (toFockCLM spinPlus Ψ) = inner ℂ (toFockCLM spinMinus Φ) Ψ := by
  rw [inner_toFockCLM_conjTranspose, ← spinMinus_eq_conjTranspose]

lemma inner_spinMinus_right (Φ Ψ : Fock (M + M)) :
    inner ℂ Φ (toFockCLM spinMinus Ψ) = inner ℂ (toFockCLM spinPlus Φ) Ψ := by
  rw [spinMinus_eq_conjTranspose, inner_toFockCLM_conjTranspose, conjTranspose_conjTranspose]

lemma inner_spinPlus_spinMinus_self (Φ : Fock (M + M)) :
    inner ℂ Φ (toFockCLM (spinPlus * spinMinus) Φ) =
      ((‖toFockCLM spinMinus Φ‖ ^ 2 : ℝ) : ℂ) := by
  rw [map_mul, _root_.mul_apply_eq_comp, inner_spinPlus_right, inner_self_eq_norm_sq_to_K]
  norm_cast

lemma inner_spinMinus_spinPlus_self (Φ : Fock (M + M)) :
    inner ℂ Φ (toFockCLM (spinMinus * spinPlus) Φ) =
      ((‖toFockCLM spinPlus Φ‖ ^ 2 : ℝ) : ℂ) := by
  rw [map_mul, _root_.mul_apply_eq_comp, inner_spinMinus_right, inner_self_eq_norm_sq_to_K]
  norm_cast

lemma spinPlus_mem_upDnSector {a b : ℕ} {Φ : Fock (M + M)}
    (hΦ : Φ ∈ upDnSector M a (b + 1)) :
    toFockCLM spinPlus Φ ∈ upDnSector M (a + 1) b := by
  rw [upDnSector, Submodule.mem_inf, Module.End.mem_eigenspace_iff,
    Module.End.mem_eigenspace_iff] at hΦ ⊢
  constructor
  · have h := congrArg (fun X => toFockCLM X Φ) (numUp_mul_spinPlus (M := M))
    simp only [map_mul, map_add, map_one, _root_.mul_apply_eq_comp,
      _root_.add_apply, _root_.one_apply_eq_self] at h
    have hΦu : toFockCLM numUp Φ = (a : ℂ) • Φ := hΦ.1
    change toFockCLM numUp (toFockCLM spinPlus Φ) = ((a + 1 : ℕ) : ℂ) • toFockCLM spinPlus Φ
    rw [h, hΦu, map_smul, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
  · have h := congrArg (fun X => toFockCLM X Φ) (numDn_mul_spinPlus_add (M := M))
    simp only [map_add, map_mul, _root_.add_apply,
      _root_.mul_apply_eq_comp] at h
    have hΦd : toFockCLM numDn Φ = ((b + 1 : ℕ) : ℂ) • Φ := hΦ.2
    change toFockCLM numDn (toFockCLM spinPlus Φ) = (b : ℂ) • toFockCLM spinPlus Φ
    rw [hΦd, map_smul, Nat.cast_add, Nat.cast_one, add_smul, one_smul] at h
    exact add_right_cancel h

lemma spinMinus_mem_upDnSector {a b : ℕ} {Φ : Fock (M + M)}
    (hΦ : Φ ∈ upDnSector M (a + 1) b) :
    toFockCLM spinMinus Φ ∈ upDnSector M a (b + 1) := by
  rw [upDnSector, Submodule.mem_inf, Module.End.mem_eigenspace_iff,
    Module.End.mem_eigenspace_iff] at hΦ ⊢
  constructor
  · have h := congrArg (fun X => toFockCLM X Φ) (numUp_mul_spinMinus_add (M := M))
    simp only [map_add, map_mul, _root_.add_apply,
      _root_.mul_apply_eq_comp] at h
    have hΦu : toFockCLM numUp Φ = ((a + 1 : ℕ) : ℂ) • Φ := hΦ.1
    change toFockCLM numUp (toFockCLM spinMinus Φ) = (a : ℂ) • toFockCLM spinMinus Φ
    rw [hΦu, map_smul, Nat.cast_add, Nat.cast_one, add_smul, one_smul] at h
    exact add_right_cancel h
  · have h := congrArg (fun X => toFockCLM X Φ) (numDn_mul_spinMinus (M := M))
    simp only [map_mul, map_add, map_one, _root_.mul_apply_eq_comp,
      _root_.add_apply, _root_.one_apply_eq_self] at h
    have hΦd : toFockCLM numDn Φ = (b : ℂ) • Φ := hΦ.2
    change toFockCLM numDn (toFockCLM spinMinus Φ) = ((b + 1 : ℕ) : ℂ) • toFockCLM spinMinus Φ
    rw [h, hΦd, map_smul, Nat.cast_add, Nat.cast_one, add_smul, one_smul]

/-- **Spin ladder norm identity**: for `Φ ∈ upDnSector M a b`,
`‖S⁻ Φ‖² - ‖S⁺ Φ‖² = (a - b) ‖Φ‖²`. -/
lemma spin_ladder_norm_sq {a b : ℕ} {Φ : Fock (M + M)} (hΦ : Φ ∈ upDnSector M a b) :
    ‖toFockCLM spinMinus Φ‖ ^ 2 - ‖toFockCLM spinPlus Φ‖ ^ 2 =
      ((a : ℝ) - (b : ℝ)) * ‖Φ‖ ^ 2 := by
  rw [upDnSector, Submodule.mem_inf, Module.End.mem_eigenspace_iff,
    Module.End.mem_eigenspace_iff] at hΦ
  have hΦu : toFockCLM numUp Φ = (a : ℂ) • Φ := hΦ.1
  have hΦd : toFockCLM numDn Φ = (b : ℂ) • Φ := hΦ.2
  have hcomm := congrArg (fun X => (inner ℂ Φ (toFockCLM X Φ)).re)
    (spinPlus_mul_spinMinus_sub (M := M))
  have hlhs : (inner ℂ Φ (toFockCLM (spinPlus * spinMinus - spinMinus * spinPlus) Φ)).re =
      ‖toFockCLM spinMinus Φ‖ ^ 2 - ‖toFockCLM spinPlus Φ‖ ^ 2 := by
    rw [map_sub, _root_.sub_apply, inner_sub_right, inner_spinPlus_spinMinus_self,
      inner_spinMinus_spinPlus_self, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re]
  have hrhs : (inner ℂ Φ (toFockCLM ((2 : ℂ) • (spinZ : FockOp (M + M))) Φ)).re =
      ((a : ℝ) - (b : ℝ)) * ‖Φ‖ ^ 2 := by
    have h2z : (2 : ℂ) • (spinZ : FockOp (M + M)) = numUp - numDn := by
      rw [spinZ, smul_smul, show (2 : ℂ) * 2⁻¹ = 1 by norm_num, one_smul]
    rw [h2z, map_sub, _root_.sub_apply, inner_sub_right, hΦu, hΦd, inner_smul_right,
      inner_smul_right, Complex.sub_re]
    have hre1 : ((a : ℂ) * inner ℂ Φ Φ).re = (a : ℝ) * ‖Φ‖ ^ 2 := by
      rw [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero,
        inner_self_re_eq_norm_sq]
    have hre2 : ((b : ℂ) * inner ℂ Φ Φ).re = (b : ℝ) * ‖Φ‖ ^ 2 := by
      rw [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero,
        inner_self_re_eq_norm_sq]
    rw [hre1, hre2]; ring
  rw [hlhs, hrhs] at hcomm
  exact hcomm

/-- Every doubly-occupied configuration `|u↑ ∪ u↓⟩` is a spin singlet (`S² = 0`). -/
private lemma spinSq_pair_single (u : Finset (Fin M)) :
    toFockCLM spinSq (WithLp.toLp 2 (Pi.single (spinConf u u) (1 : ℂ))) = 0 := by
  set Φ : Fock (M + M) := WithLp.toLp 2 (Pi.single (spinConf u u) (1 : ℂ))
  have hZ : toFockCLM spinZ Φ = 0 := by
    apply PiLp.ext; intro w
    change (((2⁻¹ : ℂ) • (numUp - numDn)) *ᵥ Pi.single (spinConf u u) 1) w = 0
    rw [Matrix.smul_mulVec, Matrix.sub_mulVec, Pi.smul_apply, Pi.sub_apply, numUp_mulVec,
      numDn_mulVec]
    by_cases hw : w = spinConf u u
    · subst hw; simp
    · simp [Pi.single_eq_of_ne hw]
  have hP : toFockCLM spinPlus Φ = 0 := by
    apply PiLp.ext; intro w
    change (spinPlus *ᵥ Pi.single (spinConf u u) 1) w = 0
    rw [spinPlus, Matrix.sum_mulVec, Finset.sum_apply]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [← Matrix.mulVec_mulVec, ann_mulVec_single]
    by_cases hx : x ∈ u
    · have hdn : dnM x ∈ spinConf u u := (dnM_mem_spinConf x u u).mpr hx
      rw [ite_eq_left hdn, Matrix.mulVec_smul, cre_mulVec_single, spinConf_erase_dnM]
      have hup : upM x ∈ spinConf u (u.erase x) := (upM_mem_spinConf x u (u.erase x)).mpr hx
      simp [hup]
    · have hdn : dnM x ∉ spinConf u u := fun h => hx ((dnM_mem_spinConf x u u).mp h)
      simp [hdn]
  rw [spinSq_eq]
  simp only [map_add, map_mul, _root_.add_apply, _root_.mul_apply_eq_comp,
    hP, hZ, map_zero, add_zero]

/-- Projection of a spin Fock state onto the configurations with exactly `a` up electrons. -/
def projUp (a : ℕ) (Φ : Fock (M + M)) : Fock (M + M) :=
  WithLp.toLp 2 fun w => if (upPart w).card = a then Φ w else 0

lemma projUp_mem_upDnSector {N a : ℕ} {Φ : Fock (M + M)}
    (hΦ : Φ ∈ numSector (M + M) N) :
    projUp a Φ ∈ upDnSector M a (N - a) := by
  rw [mem_upDnSector_iff]
  intro w hw
  simp only [projUp, WithLp.ofLp_toLp] at hw
  split_ifs at hw with ha
  · have hcard : w.card = N := mem_numSector_iff.mp hΦ w hw
    have hsplit : w.card = (upPart w).card + (dnPart w).card := by
      conv_lhs => rw [← spinConf_parts w]
      exact card_spinConf (upPart w) (dnPart w)
    exact ⟨ha, by omega⟩
  · exact absurd rfl hw

lemma fock_sum_apply {ι : Type*} (s : Finset ι) (f : ι → Fock (M + M))
    (w : Finset (Fin (M + M))) :
    (∑ i ∈ s, f i) w = ∑ i ∈ s, f i w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, ih]

lemma sum_projUp {N : ℕ} {Φ : Fock (M + M)} (hΦ : Φ ∈ numSector (M + M) N) :
    ∑ a ∈ Finset.range (N + 1), projUp a Φ = Φ := by
  apply PiLp.ext; intro w
  rw [fock_sum_apply]
  by_cases hw : Φ w = 0
  · rw [hw]
    refine Finset.sum_eq_zero fun a _ => ?_
    simp [projUp, hw]
  · have hcard : w.card = N := mem_numSector_iff.mp hΦ w hw
    have hsplit : w.card = (upPart w).card + (dnPart w).card := by
      conv_lhs => rw [← spinConf_parts w]
      exact card_spinConf (upPart w) (dnPart w)
    have hmem : (upPart w).card ∈ Finset.range (N + 1) := by
      rw [Finset.mem_range]; omega
    rw [Finset.sum_eq_single (upPart w).card]
    · simp [projUp]
    · intro a _ ha; simp [projUp, Ne.symm ha]
    · intro hnot; exact absurd hmem hnot

lemma inner_upDnSector_eq_zero_of_ne {a₁ b₁ a₂ b₂ : ℕ} (hne : a₁ ≠ a₂)
    {Φ₁ Φ₂ : Fock (M + M)} (h₁ : Φ₁ ∈ upDnSector M a₁ b₁) (h₂ : Φ₂ ∈ upDnSector M a₂ b₂) :
    inner ℂ Φ₁ Φ₂ = 0 := by
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun w _ => ?_
  by_cases h1 : Φ₁ w = 0
  · simp [h1]
  · by_cases h2 : Φ₂ w = 0
    · simp [h2]
    · exfalso
      have c1 := (mem_upDnSector_iff.mp h₁ w h1).1
      have c2 := (mem_upDnSector_iff.mp h₂ w h2).1
      exact hne (c1.symm.trans c2)

lemma upDnSector_eq_bot_of_gt {a b : ℕ} (h : M < a ∨ M < b)
    {Φ : Fock (M + M)} (hΦ : Φ ∈ upDnSector M a b) : Φ = 0 := by
  apply PiLp.ext; intro w
  by_contra hw
  obtain ⟨ha, hb⟩ := mem_upDnSector_iff.mp hΦ w hw
  have huM : (upPart w).card ≤ M := by simpa [Fintype.card_fin] using Finset.card_le_univ (upPart w)
  have hdM : (dnPart w).card ≤ M := by simpa [Fintype.card_fin] using Finset.card_le_univ (dnPart w)
  omega

/-- Strict energy gap above `E` for eigenvectors obtained by moving spin up from a sector
`(n₁, n₂)` with `n₂ ≤ n₁` whose unique ground state `Ψ₀` satisfies `S⁺ Ψ₀ = 0`. -/
lemma eigen_gt_of_up_gt {H : FockOp (M + M)}
    (hcm : Commute H spinMinus) {n₁ n₂ : ℕ} (h12 : n₂ ≤ n₁) {E : ℝ} {Ψ₀ : Fock (M + M)}
    (hGE : IsGroundEnergyOn H (upDnSector M n₁ n₂) E)
    (hspan : eigenspaceOn H (upDnSector M n₁ n₂) E = Submodule.span ℂ {Ψ₀})
    (hSp0 : toFockCLM spinPlus Ψ₀ = 0) :
    ∀ (m : ℕ), 1 ≤ m → ∀ {a b : ℕ}, a = n₁ + m → a + b = n₁ + n₂ →
      ∀ {φ : Fock (M + M)}, φ ∈ upDnSector M a b → φ ≠ 0 →
      ∀ {E' : ℝ}, toFockCLM H φ = (E' : ℂ) • φ → E < E' := by
  intro m
  induction m with
  | zero => intro h; omega
  | succ k ih =>
    intro _ a b ha hab φ hφ hφ0 E' hφE
    have hnorm : 0 < ‖toFockCLM spinMinus φ‖ ^ 2 := by
      have hl := spin_ladder_norm_sq hφ
      have hab_gt : (b : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : b < a)
      have hpos : 0 < ‖φ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hφ0)
      nlinarith [sq_nonneg ‖toFockCLM spinPlus φ‖]
    have hφ'0 : toFockCLM spinMinus φ ≠ 0 := by
      intro h0; rw [h0] at hnorm; simp at hnorm
    have ha_pos : a = (a - 1) + 1 := by omega
    have hφ'sec : toFockCLM spinMinus φ ∈ upDnSector M (a - 1) (b + 1) := by
      rw [ha_pos] at hφ
      exact spinMinus_mem_upDnSector hφ
    have hφ'E : toFockCLM H (toFockCLM spinMinus φ) = (E' : ℂ) • toFockCLM spinMinus φ := by
      have hc := congrArg (fun X => toFockCLM X φ) hcm.eq
      simp only [map_mul, _root_.mul_apply_eq_comp] at hc
      rw [hc, hφE, map_smul]
    cases k with
    | zero =>
      have ha1 : a - 1 = n₁ := by omega
      have hb1 : b + 1 = n₂ := by omega
      rw [ha1, hb1] at hφ'sec
      have hle : E ≤ E' := by
        have hbnd := hGE.1 _ hφ'sec
        rw [hφ'E, inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, inner_self_re_eq_norm_sq] at hbnd
        exact le_of_mul_le_mul_right hbnd hnorm
      refine lt_of_le_of_ne hle ?_
      rintro rfl
      have hmem : toFockCLM spinMinus φ ∈ eigenspaceOn H (upDnSector M n₁ n₂) E := by
        rw [eigenspaceOn, Submodule.mem_inf, Module.End.mem_eigenspace_iff]
        exact ⟨hφ'sec, hφ'E⟩
      rw [hspan, Submodule.mem_span_singleton] at hmem
      obtain ⟨c, hc⟩ := hmem
      have hzero : (inner ℂ (toFockCLM spinMinus φ) (toFockCLM spinMinus φ)).re = 0 := by
        rw [inner_spinMinus_right, ← hc, map_smul, hSp0, smul_zero, inner_zero_left,
          Complex.zero_re]
      rw [inner_self_re_eq_norm_sq] at hzero
      linarith
    | succ k' =>
      exact ih (by omega) (a := a - 1) (b := b + 1) (by omega) (by omega) hφ'sec hφ'0 hφ'E

/-- Strict energy gap above `E` for eigenvectors obtained by moving spin down from a sector
`(n₁, n₂)` with `n₁ ≤ n₂` whose unique ground state `Ψ₀` satisfies `S⁻ Ψ₀ = 0`. -/
lemma eigen_gt_of_dn_gt {H : FockOp (M + M)}
    (hcp : Commute H spinPlus) {n₁ n₂ : ℕ} (h12 : n₁ ≤ n₂) {E : ℝ} {Ψ₀ : Fock (M + M)}
    (hGE : IsGroundEnergyOn H (upDnSector M n₁ n₂) E)
    (hspan : eigenspaceOn H (upDnSector M n₁ n₂) E = Submodule.span ℂ {Ψ₀})
    (hSm0 : toFockCLM spinMinus Ψ₀ = 0) :
    ∀ (m : ℕ), 1 ≤ m → ∀ {a b : ℕ}, b = n₂ + m → a + b = n₁ + n₂ →
      ∀ {φ : Fock (M + M)}, φ ∈ upDnSector M a b → φ ≠ 0 →
      ∀ {E' : ℝ}, toFockCLM H φ = (E' : ℂ) • φ → E < E' := by
  intro m
  induction m with
  | zero => intro h; omega
  | succ k ih =>
    intro _ a b hb hab φ hφ hφ0 E' hφE
    have hnorm : 0 < ‖toFockCLM spinPlus φ‖ ^ 2 := by
      have hl := spin_ladder_norm_sq hφ
      have hab_gt : (a : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : a < b)
      have hpos : 0 < ‖φ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hφ0)
      nlinarith [sq_nonneg ‖toFockCLM spinMinus φ‖]
    have hφ'0 : toFockCLM spinPlus φ ≠ 0 := by
      intro h0; rw [h0] at hnorm; simp at hnorm
    have hb_pos : b = (b - 1) + 1 := by omega
    have hφ'sec : toFockCLM spinPlus φ ∈ upDnSector M (a + 1) (b - 1) := by
      rw [hb_pos] at hφ
      exact spinPlus_mem_upDnSector hφ
    have hφ'E : toFockCLM H (toFockCLM spinPlus φ) = (E' : ℂ) • toFockCLM spinPlus φ := by
      have hc := congrArg (fun X => toFockCLM X φ) hcp.eq
      simp only [map_mul, _root_.mul_apply_eq_comp] at hc
      rw [hc, hφE, map_smul]
    cases k with
    | zero =>
      have ha1 : a + 1 = n₁ := by omega
      have hb1 : b - 1 = n₂ := by omega
      rw [ha1, hb1] at hφ'sec
      have hle : E ≤ E' := by
        have hbnd := hGE.1 _ hφ'sec
        rw [hφ'E, inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, inner_self_re_eq_norm_sq] at hbnd
        exact le_of_mul_le_mul_right hbnd hnorm
      refine lt_of_le_of_ne hle ?_
      rintro rfl
      have hmem : toFockCLM spinPlus φ ∈ eigenspaceOn H (upDnSector M n₁ n₂) E := by
        rw [eigenspaceOn, Submodule.mem_inf, Module.End.mem_eigenspace_iff]
        exact ⟨hφ'sec, hφ'E⟩
      rw [hspan, Submodule.mem_span_singleton] at hmem
      obtain ⟨c, hc⟩ := hmem
      have hzero : (inner ℂ (toFockCLM spinPlus φ) (toFockCLM spinPlus φ)).re = 0 := by
        rw [inner_spinPlus_right, ← hc, map_smul, hSm0, smul_zero, inner_zero_left,
          Complex.zero_re]
      rw [inner_self_re_eq_norm_sq] at hzero
      linarith
    | succ k' =>
      exact ih (by omega) (a := a + 1) (b := b - 1) (by omega) (by omega) hφ'sec hφ'0 hφ'E

/-- For the unique `(n, n)` ground state `Ψ₀` with `(coeffMat n Ψ₀).PosDef`, `S² Ψ₀ = 0`,
`S⁺ Ψ₀ = 0`, and `S⁻ Ψ₀ = 0`. -/
private lemma spinSq_and_ladders_zero {H : FockOp (M + M)} (hcs : Commute H spinSq)
    {n : ℕ} (hn : n ≤ M) {E : ℝ} {Ψ₀ : Fock (M + M)}
    (hspan : eigenspaceOn H (upDnSector M n n) E = Submodule.span ℂ {Ψ₀})
    (hPD : (coeffMat n Ψ₀).PosDef) :
    Ψ₀ ≠ 0 ∧ toFockCLM spinSq Ψ₀ = 0 ∧ toFockCLM spinPlus Ψ₀ = 0 ∧
      toFockCLM spinMinus Ψ₀ = 0 := by
  have hΨ₀mem_eig : Ψ₀ ∈ eigenspaceOn H (upDnSector M n n) E := by
    rw [hspan]; exact Submodule.mem_span_singleton_self Ψ₀
  have hΨ₀sec : Ψ₀ ∈ upDnSector M n n := hΨ₀mem_eig.1
  have hΨ₀eig : toFockCLM H Ψ₀ = (E : ℂ) • Ψ₀ := Module.End.mem_eigenspace_iff.mp hΨ₀mem_eig.2
  obtain ⟨s₀, _, hs₀⟩ := Finset.exists_subset_card_eq (s := (univ : Finset (Fin M)))
    (by simpa using hn)
  have hdiag_ne : coeffMat n Ψ₀ ⟨s₀, hs₀⟩ ⟨s₀, hs₀⟩ ≠ 0 := by
    have hpos : 0 < (coeffMat n Ψ₀ ⟨s₀, hs₀⟩ ⟨s₀, hs₀⟩).re :=
      (Complex.pos_iff.mp (hPD.diag_pos (i := ⟨s₀, hs₀⟩))).1
    intro h0; rw [h0] at hpos; simp at hpos
  have hΨ₀ne : Ψ₀ ≠ 0 := fun h0 => hdiag_ne (by rw [h0]; rfl)
  have hSpinSq0 : toFockCLM spinSq Ψ₀ = 0 := by
    have hmem : toFockCLM spinSq Ψ₀ ∈ eigenspaceOn H (upDnSector M n n) E := by
      rw [eigenspaceOn, Submodule.mem_inf, Module.End.mem_eigenspace_iff]
      refine ⟨mem_upDnSector_of_commute (commute_numUp_spinSq (M := M)).symm
          (commute_numDn_spinSq (M := M)).symm hΨ₀sec, ?_⟩
      have hc := congrArg (fun X => toFockCLM X Ψ₀) hcs.eq
      simp only [map_mul, _root_.mul_apply_eq_comp] at hc
      change toFockCLM H (toFockCLM spinSq Ψ₀) = (E : ℂ) • toFockCLM spinSq Ψ₀
      rw [hc, hΨ₀eig, map_smul]
    rw [hspan, Submodule.mem_span_singleton] at hmem
    obtain ⟨c, hc⟩ := hmem
    set Φ₀ : Fock (M + M) := WithLp.toLp 2 (Pi.single (spinConf s₀ s₀) (1 : ℂ))
    have h0 : inner ℂ Φ₀ (toFockCLM spinSq Ψ₀) = 0 := by
      rw [inner_toFockCLM_conjTranspose, spinSq_isHermitian.eq, spinSq_pair_single,
        inner_zero_left]
    have h1 : inner ℂ Φ₀ (toFockCLM spinSq Ψ₀) = c * coeffMat n Ψ₀ ⟨s₀, hs₀⟩ ⟨s₀, hs₀⟩ := by
      rw [← hc, inner_smul_right, PiLp.inner_apply]
      congr 1
      rw [Finset.sum_eq_single (spinConf s₀ s₀)]
      · simp [Φ₀, coeffMat]
      · intro w _ hw; simp [Φ₀, Pi.single_eq_of_ne hw]
      · simp
    rw [h1] at h0
    have hc0 : c = 0 := (mul_eq_zero.mp h0).resolve_right hdiag_ne
    rw [← hc, hc0, zero_smul]
  have hSpinZ0 : toFockCLM spinZ Ψ₀ = 0 := by
    rw [upDnSector, Submodule.mem_inf, Module.End.mem_eigenspace_iff,
      Module.End.mem_eigenspace_iff] at hΨ₀sec
    have hΨu : toFockCLM numUp Ψ₀ = (n : ℂ) • Ψ₀ := hΨ₀sec.1
    have hΨd : toFockCLM numDn Ψ₀ = (n : ℂ) • Ψ₀ := hΨ₀sec.2
    rw [spinZ, map_smul, map_sub, _root_.smul_apply, _root_.sub_apply]
    change (2⁻¹ : ℂ) • (toFockCLM numUp Ψ₀ - toFockCLM numDn Ψ₀) = 0
    rw [hΨu, hΨd, sub_self, smul_zero]
  have hLadder0 : toFockCLM spinPlus Ψ₀ = 0 ∧ toFockCLM spinMinus Ψ₀ = 0 := by
    have hZ2 : toFockCLM (spinZ * spinZ) Ψ₀ = 0 := by
      rw [map_mul, _root_.mul_apply_eq_comp, hSpinZ0, map_zero]
    have h0 := congrArg (fun v => (inner ℂ Ψ₀ v).re) hSpinSq0
    rw [spinSq, map_add, map_smul, map_add, _root_.add_apply, _root_.smul_apply, _root_.add_apply,
      hZ2, add_zero, inner_smul_right, inner_add_right, inner_spinPlus_spinMinus_self,
      inner_spinMinus_spinPlus_self, inner_zero_right, Complex.zero_re] at h0
    have hre : (2⁻¹ : ℝ) * (‖toFockCLM spinMinus Ψ₀‖ ^ 2 + ‖toFockCLM spinPlus Ψ₀‖ ^ 2) = 0 := by
      have hcast : ((2⁻¹ : ℂ) * (((‖toFockCLM spinMinus Ψ₀‖ ^ 2 : ℝ) : ℂ) +
          ((‖toFockCLM spinPlus Ψ₀‖ ^ 2 : ℝ) : ℂ))).re =
          (2⁻¹ : ℝ) * (‖toFockCLM spinMinus Ψ₀‖ ^ 2 + ‖toFockCLM spinPlus Ψ₀‖ ^ 2) := by
        rw [← Complex.ofReal_add, show (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) by norm_num,
          ← Complex.ofReal_mul, Complex.ofReal_re]
      rwa [hcast] at h0
    have hp : ‖toFockCLM spinPlus Ψ₀‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg ‖toFockCLM spinMinus Ψ₀‖]
    have hm : ‖toFockCLM spinMinus Ψ₀‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg ‖toFockCLM spinPlus Ψ₀‖]
    exact ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp hp), norm_eq_zero.mp (sq_eq_zero_iff.mp hm)⟩
  exact ⟨hΨ₀ne, hSpinSq0, hLadder0.1, hLadder0.2⟩

/-! ### L3: Lieb's theorem 1(b) on `numSector (M + M) (2 * n)` -/

/-- **L3 (Lieb's theorem 1(b))**: for real symmetric `t` nonzero on every edge of a connected graph
`G`, `U_x < 0` on every site, and `n ≤ M`, the ground state of `hubbardHam t U` in the
`2n`-electron sector is unique and has total spin `S = 0`. -/
theorem hubbard_attractive_unique {t : Matrix (Fin M) (Fin M) ℝ} (ht : t.IsSymm)
    {G : SimpleGraph (Fin M)} (hG : G.Connected) (hGt : ∀ x y, G.Adj x y → t x y ≠ 0)
    {U : Fin M → ℝ} (hU : ∀ x, U x < 0) {n : ℕ} (hn : n ≤ M) :
    ∃ E : ℝ, IsGroundEnergyOn (hubbardHam t U) (numSector (M + M) (2 * n)) E ∧
      Module.finrank ℂ (eigenspaceOn (hubbardHam t U) (numSector (M + M) (2 * n)) E) = 1 ∧
      ∀ Ψ ∈ eigenspaceOn (hubbardHam t U) (numSector (M + M) (2 * n)) E,
        toFockCLM spinSq Ψ = 0 := by
  set H := hubbardHam t U
  have hH : H.IsHermitian := hubbardHam_isHermitian ht U
  have hcu : Commute H numUp := hubbardHam_commute_numUp t U
  have hcd : Commute H numDn := hubbardHam_commute_numDn t U
  have hcp : Commute H spinPlus := hubbardHam_commute_spinPlus t U
  have hcm : Commute H spinMinus := hubbardHam_commute_spinMinus t U
  have hcs : Commute H spinSq := hubbardHam_commute_spinSq t U
  obtain ⟨E, Ψ₀, hGE, hspan, hPD⟩ := hubbard_attractive_posDef ht hG hGt hU hn
  have hΨ₀mem_eig : Ψ₀ ∈ eigenspaceOn H (upDnSector M n n) E := by
    rw [hspan]; exact Submodule.mem_span_singleton_self Ψ₀
  have hΨ₀sec : Ψ₀ ∈ upDnSector M n n := hΨ₀mem_eig.1
  have hΨ₀eig : toFockCLM H Ψ₀ = (E : ℂ) • Ψ₀ := Module.End.mem_eigenspace_iff.mp hΨ₀mem_eig.2
  obtain ⟨hΨ₀ne, hSpinSq0, hSp0, hSm0⟩ := spinSq_and_ladders_zero hcs hn hspan hPD
  have hgt_up := eigen_gt_of_up_gt hcm le_rfl hGE hspan hSp0
  have hgt_dn := eigen_gt_of_dn_gt hcp le_rfl hGE hspan hSm0
  -- Combine sector bounds for every `a ∈ Finset.range (2 * n + 1)`
  have hsec_all : ∀ a ∈ Finset.range (2 * n + 1),
      (∀ Φ ∈ upDnSector M a (2 * n - a), E * ‖Φ‖ ^ 2 ≤ (inner ℂ Φ (toFockCLM H Φ)).re) ∧
      (a ≠ n → ∀ Φ ∈ upDnSector M a (2 * n - a), toFockCLM H Φ = (E : ℂ) • Φ → Φ = 0) := by
    intro a ha
    have ha_le : a ≤ 2 * n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    by_cases han : a = n
    · subst han
      have h2n : 2 * a - a = a := by omega
      rw [h2n]
      exact ⟨hGE.1, fun hne => absurd rfl hne⟩
    · have hgt : ∀ {φ : Fock (M + M)}, φ ∈ upDnSector M a (2 * n - a) → φ ≠ 0 →
          ∀ {E' : ℝ}, toFockCLM H φ = (E' : ℂ) • φ → E < E' := by
        intro φ hφ hφ0 E' hφE
        rcases lt_or_gt_of_ne han with hlt | hgt'
        · exact hgt_dn (2 * n - a - n) (by omega) (by omega) (by omega) hφ hφ0 hφE
        · exact hgt_up (a - n) (by omega) (by omega) (by omega) hφ hφ0 hφE
      constructor
      · intro Φ hΦ
        by_cases hM : a ≤ M ∧ 2 * n - a ≤ M
        · obtain ⟨E_ab, hGE_ab, _⟩ := sectorSubmatrix_ground hH hcu hcd hM.1 hM.2
          obtain ⟨φ, hφsec, hφ0, hφE⟩ := hGE_ab.2
          have hlt := hgt hφsec hφ0 hφE
          have hbnd := hGE_ab.1 Φ hΦ
          nlinarith [sq_nonneg ‖Φ‖]
        · have h0 : Φ = 0 := upDnSector_eq_bot_of_gt (by omega) hΦ
          simp [h0]
      · intro _ Φ hΦ hΦE
        by_contra hΦ0
        exact (lt_irrefl E) (hgt hΦ hΦ0 hΦE)
  -- Lift to the full `2n`-particle sector
  have hΨ₀num : Ψ₀ ∈ numSector (M + M) (2 * n) := by
    rw [mem_numSector_iff]
    intro w hw
    obtain ⟨hu, hd⟩ := mem_upDnSector_iff.mp hΨ₀sec w hw
    rw [← spinConf_parts w, card_spinConf, hu, hd, two_mul]
  have hground : IsGroundEnergyOn H (numSector (M + M) (2 * n)) E := by
    refine ⟨fun Φ hΦ => ?_, ⟨Ψ₀, hΨ₀num, hΨ₀ne, hΨ₀eig⟩⟩
    have hsum : ∑ a ∈ Finset.range (2 * n + 1), projUp a Φ = Φ := sum_projUp hΦ
    have hnorm : ‖Φ‖ ^ 2 = ∑ a ∈ Finset.range (2 * n + 1), ‖projUp a Φ‖ ^ 2 := by
      have hinner : inner ℂ Φ Φ =
          ∑ a ∈ Finset.range (2 * n + 1), inner ℂ (projUp a Φ) (projUp a Φ) := by
        conv_lhs => rw [← hsum]
        rw [sum_inner]
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [inner_sum, Finset.sum_eq_single a]
        · intro b _ hba
          exact inner_upDnSector_eq_zero_of_ne (Ne.symm hba)
            (projUp_mem_upDnSector hΦ) (projUp_mem_upDnSector hΦ)
        · intro hnot; exact absurd ha hnot
      have hre := congrArg Complex.re hinner
      rw [inner_self_re_eq_norm_sq, Complex.re_sum] at hre
      rw [hre]
      exact Finset.sum_congr rfl fun a _ => inner_self_re_eq_norm_sq _
    have henergy : (inner ℂ Φ (toFockCLM H Φ)).re =
        ∑ a ∈ Finset.range (2 * n + 1),
          (inner ℂ (projUp a Φ) (toFockCLM H (projUp a Φ))).re := by
      have hinner : inner ℂ Φ (toFockCLM H Φ) =
          ∑ a ∈ Finset.range (2 * n + 1), inner ℂ (projUp a Φ) (toFockCLM H (projUp a Φ)) := by
        conv_lhs => rw [← hsum]
        rw [map_sum, sum_inner]
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [inner_sum, Finset.sum_eq_single a]
        · intro b _ hba
          exact inner_upDnSector_eq_zero_of_ne (Ne.symm hba)
            (projUp_mem_upDnSector hΦ)
            (mem_upDnSector_of_commute hcu hcd (projUp_mem_upDnSector hΦ))
        · intro hnot; exact absurd ha hnot
      rw [hinner, Complex.re_sum]
    rw [hnorm, henergy, Finset.mul_sum]
    exact Finset.sum_le_sum fun a ha => (hsec_all a ha).1 _ (projUp_mem_upDnSector hΦ)
  have hfull_span : eigenspaceOn H (numSector (M + M) (2 * n)) E = Submodule.span ℂ {Ψ₀} := by
    apply le_antisymm
    · intro Φ hΦ
      rw [eigenspaceOn, Submodule.mem_inf, Module.End.mem_eigenspace_iff] at hΦ
      have hΦE : toFockCLM H Φ = (E : ℂ) • Φ := hΦ.2
      have hproj_eig : ∀ a ∈ Finset.range (2 * n + 1),
          toFockCLM H (projUp a Φ) = (E : ℂ) • projUp a Φ := by
        intro a ha
        apply PiLp.ext; intro w
        have hcomp : toFockCLM H (projUp a Φ) ∈ upDnSector M a (2 * n - a) :=
          mem_upDnSector_of_commute hcu hcd (projUp_mem_upDnSector hΦ.1)
        by_cases hw : (upPart w).card = a
        · have htot := congrArg (fun v : Fock (M + M) => v w) hΦE
          have hsumH : toFockCLM H Φ =
              ∑ b ∈ Finset.range (2 * n + 1), toFockCLM H (projUp b Φ) := by
            conv_lhs => rw [← sum_projUp hΦ.1]
            exact map_sum _ _ _
          rw [hsumH, fock_sum_apply, Finset.sum_eq_single a] at htot
          · simpa [projUp, hw] using htot
          · intro b _ hba
            by_contra h0
            have hcard := (mem_upDnSector_iff.mp
              (mem_upDnSector_of_commute hcu hcd (projUp_mem_upDnSector hΦ.1)) w h0).1
            exact hba (hcard.symm.trans hw)
          · intro hnot; exact absurd ha hnot
        · have h0 : toFockCLM H (projUp a Φ) w = 0 := by
            by_contra hne
            exact hw (mem_upDnSector_iff.mp hcomp w hne).1
          rw [h0]
          simp [projUp, hw]
      have hΦ_eq : Φ = projUp n Φ := by
        conv_lhs => rw [← sum_projUp hΦ.1]
        rw [Finset.sum_eq_single n]
        · intro a ha han
          exact (hsec_all a ha).2 han _ (projUp_mem_upDnSector hΦ.1) (hproj_eig a ha)
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      have hmem_nn : Φ ∈ eigenspaceOn H (upDnSector M n n) E := by
        rw [eigenspaceOn, Submodule.mem_inf, Module.End.mem_eigenspace_iff]
        refine ⟨?_, hΦE⟩
        rw [hΦ_eq]
        have hproj : projUp n Φ ∈ upDnSector M n (2 * n - n) := projUp_mem_upDnSector hΦ.1
        rwa [show 2 * n - n = n by omega] at hproj
      rw [← hspan]
      exact hmem_nn
    · rw [Submodule.span_singleton_le_iff_mem, eigenspaceOn, Submodule.mem_inf,
        Module.End.mem_eigenspace_iff]
      exact ⟨hΨ₀num, hΨ₀eig⟩
  refine ⟨E, hground, ?_, ?_⟩
  · rw [hfull_span, finrank_span_singleton hΨ₀ne]
  · intro Ψ hΨ
    rw [hfull_span, Submodule.mem_span_singleton] at hΨ
    obtain ⟨c, rfl⟩ := hΨ
    rw [map_smul, hSpinSq0, smul_zero]

/-! ### L4: Sanity instances proved from the general theorem -/

/-- Attractive Hubbard dimer: `M = 2`, hopping `-1`, `U = -4`, `N = 2` electrons. -/
theorem hubbardDimer_attractive :
    ∃ E : ℝ, IsGroundEnergyOn (hubbardHam !![0, -1; -1, 0] fun _ => -4) (numSector (2 + 2) 2) E ∧
      Module.finrank ℂ
        (eigenspaceOn (hubbardHam !![0, -1; -1, 0] fun _ => -4) (numSector (2 + 2) 2) E) = 1 ∧
      ∀ Ψ ∈ eigenspaceOn (hubbardHam !![0, -1; -1, 0] fun _ => -4) (numSector (2 + 2) 2) E,
        toFockCLM spinSq Ψ = 0 := by
  have ht : (!![(0 : ℝ), -1; -1, 0]).IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hGt : ∀ x y : Fin 2, (SimpleGraph.pathGraph 2).Adj x y →
      (!![(0 : ℝ), -1; -1, 0]) x y ≠ 0 := by
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp [SimpleGraph.pathGraph_adj] at hxy ⊢
  exact hubbard_attractive_unique (M := 2) ht (SimpleGraph.connected_pathGraph_add_one 1) hGt
    (fun _ => by norm_num) (n := 1) (by decide)

/-- Attractive 3-site Hubbard path: `M = 3`, hopping `-1`, site-dependent `U = (-1, -2, -3)`,
`2n` electrons (`n ≤ 3`). -/
theorem hubbardPath3_attractive {n : ℕ} (hn : n ≤ 3) :
    ∃ E : ℝ, IsGroundEnergyOn (hubbardHam !![0, -1, 0; -1, 0, -1; 0, -1, 0] ![-1, -2, -3])
        (numSector (3 + 3) (2 * n)) E ∧
      Module.finrank ℂ (eigenspaceOn (hubbardHam !![0, -1, 0; -1, 0, -1; 0, -1, 0] ![-1, -2, -3])
        (numSector (3 + 3) (2 * n)) E) = 1 ∧
      ∀ Ψ ∈ eigenspaceOn (hubbardHam !![0, -1, 0; -1, 0, -1; 0, -1, 0] ![-1, -2, -3])
        (numSector (3 + 3) (2 * n)) E, toFockCLM spinSq Ψ = 0 := by
  have ht : (!![(0 : ℝ), -1, 0; -1, 0, -1; 0, -1, 0]).IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hGt : ∀ x y : Fin 3, (SimpleGraph.pathGraph 3).Adj x y →
      (!![(0 : ℝ), -1, 0; -1, 0, -1; 0, -1, 0]) x y ≠ 0 := by
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp [SimpleGraph.pathGraph_adj] at hxy ⊢
  have hU : ∀ x : Fin 3, (![(-1 : ℝ), -2, -3]) x < 0 := by
    intro x; fin_cases x <;> norm_num
  exact hubbard_attractive_unique (M := 3) ht (SimpleGraph.connected_pathGraph_add_one 2) hGt hU hn

end QM.ManyBody
