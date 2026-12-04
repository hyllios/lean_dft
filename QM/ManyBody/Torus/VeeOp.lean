/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import ForMathlib.Analysis.Fourier.TorusConvolution
import QM.ManyBody.Torus.Basic
import ForMathlib.Analysis.Fourier.TorusSobolevBounds
import ForMathlib.Analysis.Normed.WeightedL2
import ForMathlib.Analysis.SpecialFunctions.Inequalities

/-!
# The interaction as an operator: Assumption 2.1 beyond finitely supported functions

Assumption 2.1 of arXiv:2611.22942 (`VeeAssumption.form_bound`) bounds `T f = V̂_ee ⋆ f`
(multiplication by `V_ee`, in coefficients `(T f)(y) = ∑_q V̂_ee(q) f̂(y - q)`) from `H¹` to `L²`,
tested on finitely supported `f`. This file extends it, for a real even `V̂ ∈ ℓ²`
(`keConv V`):

* `vo_sym_fin`: `⟨g, T f⟩ = ⟨T g, f⟩` for finitely supported `g` and `f ∈ L²` (`T` is
  symmetric);
* `vo_dual_bound`: `∑ (1 + |y|²)⁻¹ |T f(y)|² ≤ C ‖f‖²₂` for `f ∈ L²` (`T : L² → H⁻¹`);
* `vo_form_ext`: `‖T f‖²₂ ≤ C ‖f‖²_{H¹}` for every `f ∈ H¹` (`T : H¹ → L²`);
* `vo_sym`: `⟨g, T f⟩ = ⟨T g, f⟩` for `g ∈ H¹`, `f ∈ L²`, both series absolutely convergent.

The proofs are duality arguments on finite sets of momenta, plus truncation for `vo_sym`. These
are used for the two-body operator `𝒱₀₁` in `Q_Ψ` (Lemma 3.5).

All statements here are *pending approval* (`docs/AGENTS.md` §4).
-/

open DFT DFT.Continuum DFT.Continuum.Torus DFT.Continuum.Torus.TDDFT

namespace QM.ManyBody.Torus

open Filter Set Topology Complex
open scoped ComplexConjugate

variable {D : ℕ}

/-! ## The convolution operator -/

/-- The convolution series converges absolutely for `ℓ²` sequences, and
`|(V̂ ⋆ f̂)(y)|² ≤ ‖V̂‖² ‖f̂‖²`. -/
theorem vo_summable_conv {V f : Fn D} (hV : MemL2 V) (hf : MemL2 f) (y : Mom D) :
    Summable (fun q => ‖V q * f (y - q)‖) ∧ ‖keConv V f y‖ ^ 2 ≤ normL2Sq V * normL2Sq f := by
  have hf' : Summable fun q => ‖f (y - q)‖ ^ 2 :=
    ((Equiv.subLeft y).summable_iff (f := fun q => ‖f q‖ ^ 2)).mpr hf
  have h := vo_cs (w := fun _ : Mom D => (1 : ℝ)) (fun _ => one_pos) (u := fun q => conj (V q))
    (v := fun q => f (y - q)) (by simpa [MemL2] using hV) (by simpa using hf')
  simp only [Complex.conj_conj, inv_one, one_mul, Complex.norm_conj] at h
  refine ⟨h.1, ?_⟩
  have e : ∑' q, ‖f (y - q)‖ ^ 2 = normL2Sq f := by
    rw [normL2Sq, ← (Equiv.subLeft y).tsum_eq (f := fun q => ‖f q‖ ^ 2)]
    rfl
  rw [← e]
  exact h.2

/-- `V̂ ⋆ f̂` is additive in `f̂`. -/
theorem vo_conv_sub {V f g : Fn D} (hV : MemL2 V) (hf : MemL2 f) (hg : MemL2 g) :
    keConv V (f - g) = keConv V f - keConv V g := by
  funext y
  simp only [keConv, Pi.sub_apply, mul_sub]
  exact (Summable.of_norm (vo_summable_conv hV hf y).1).tsum_sub
    (Summable.of_norm (vo_summable_conv hV hg y).1)

/-- `(V̂ ⋆ f̂)(y) = ∑_z V̂(y - z) f̂(z)`. -/
theorem vo_conv_eq (V f : Fn D) (y : Mom D) : keConv V f y = ∑' z, V (y - z) * f z := by
  rw [keConv, ← (Equiv.subLeft y).tsum_eq]
  simp only [Equiv.subLeft_apply, sub_sub_cancel]

/-- **Symmetry** of `T = V̂ ⋆ ·` against finitely supported `g`. -/
theorem vo_sym_fin {V : Fn D} (hreal : ∀ q, conj (V q) = V q) (heven : ∀ q, V (-q) = V q)
    (hV : MemL2 V) {g f : Fn D} (hg : (Function.support g).Finite) (hf : MemL2 f) :
    ∑' y, conj (g y) * keConv V f y = ∑' z, conj (keConv V g z) * f z := by
  set S := hg.toFinset
  have hS : ∀ y, y ∉ S → g y = 0 := fun y hy => by
    simpa [S, Function.mem_support] using hy
  have hsz : ∀ y, Summable fun z => conj (g y) * (V (y - z) * f z) := fun y => by
    have h := Summable.of_norm (vo_summable_conv hV hf y).1
    rw [← (Equiv.subLeft y).summable_iff] at h
    simpa [Equiv.subLeft_apply, sub_sub_cancel] using h.mul_left (conj (g y))
  rw [tsum_eq_sum (s := S) (fun y hy => by simp [hS y hy])]
  calc ∑ y ∈ S, conj (g y) * keConv V f y
      = ∑ y ∈ S, ∑' z, conj (g y) * (V (y - z) * f z) := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [vo_conv_eq, tsum_mul_left]
    _ = ∑' z, ∑ y ∈ S, conj (g y) * (V (y - z) * f z) :=
        (Summable.tsum_finsetSum fun y _ => hsz y).symm
    _ = _ := by
        refine tsum_congr fun z => ?_
        rw [vo_conv_eq, tsum_eq_sum (s := S) (fun y hy => by simp [hS y hy]), map_sum,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ => ?_
        have e : conj (V (z - y)) = V (y - z) := by
          rw [hreal, ← heven, neg_sub]
        rw [map_mul, e]
        ring

/-- The form bound of Assumption 2.1, for finitely supported functions. -/
def VoFormBound (V : Fn D) (C : ℝ) : Prop :=
  ∀ f : Fn D, (Function.support f).Finite →
    Summable (fun m => ‖keConv V f m‖ ^ 2) ∧
      ∑' m, ‖keConv V f m‖ ^ 2 ≤ C * ∑' m, (1 + kSq m) * ‖f m‖ ^ 2

/-- Assumption 2.1 gives `VoFormBound` with a nonnegative constant. -/
theorem VeeAssumption.voFormBound {V : Fn D} (h : VeeAssumption V) :
    ∃ C : ℝ, 0 ≤ C ∧ VoFormBound V C := by
  obtain ⟨C, hC⟩ := h.form_bound
  refine ⟨max C 0, le_max_right _ _, fun f hf => ⟨(hC f hf).1, (hC f hf).2.trans ?_⟩⟩
  exact mul_le_mul_of_nonneg_right (le_max_left _ _)
    (tsum_nonneg fun m => mul_nonneg (bracket_pos m).le (sq_nonneg _))

section Dual

variable {V : Fn D} (hreal : ∀ q, conj (V q) = V q) (heven : ∀ q, V (-q) = V q)
  (hV : MemL2 V) {C : ℝ} (hC0 : 0 ≤ C) (hC : VoFormBound V C)
include hreal heven hV hC0 hC

/-- **`T : L² → H⁻¹`**: `∑ (1 + |y|²)⁻¹ |T f(y)|² ≤ C ‖f‖²₂`. -/
theorem vo_dual_bound {f : Fn D} (hf : MemL2 f) :
    Summable (fun y => (1 + kSq y)⁻¹ * ‖keConv V f y‖ ^ 2) ∧
      ∑' y, (1 + kSq y)⁻¹ * ‖keConv V f y‖ ^ 2 ≤ C * normL2Sq f := by
  have hL : 0 ≤ normL2Sq f := tsum_nonneg fun _ => sq_nonneg _
  have key : ∀ F : Finset (Mom D), ∑ y ∈ F, (1 + kSq y)⁻¹ * ‖keConv V f y‖ ^ 2
      ≤ C * normL2Sq f := by
    intro F
    set S := ∑ y ∈ F, (1 + kSq y)⁻¹ * ‖keConv V f y‖ ^ 2 with hSdef
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun y _ => by
      have := bracket_pos y; positivity
    set g : Fn D := fun y => if y ∈ F then (((1 + kSq y)⁻¹ : ℝ) : ℂ) * keConv V f y else 0
      with hgdef
    have hgfin : (Function.support g).Finite :=
      F.finite_toSet.subset fun y hy => by
        by_contra h
        apply hy
        simp only [hgdef]
        simp [show y ∉ F by simpa using h]
    have hgL : MemL2 g := by
      exact summable_of_ne_finset_zero (s := F) (fun y hy => by simp [hgdef, hy])
    have hlhs : ∑' y, conj (g y) * keConv V f y = (S : ℂ) := by
      rw [tsum_eq_sum (s := F) (fun y hy => by simp [hgdef, hy]), hSdef]
      push_cast
      refine Finset.sum_congr rfl fun y hy => ?_
      simp only [hgdef, hy, ite_true, map_mul, Complex.conj_ofReal]
      rw [mul_assoc, Complex.conj_mul']
      push_cast; ring
    have hsym := vo_sym_fin hreal heven hV hgfin hf
    obtain ⟨hTg, hTgb⟩ := hC g hgfin
    have hcs := vo_cs (w := fun _ : Mom D => (1 : ℝ)) (fun _ => one_pos)
      (u := keConv V g) (v := f) (by simpa using hTg) (by simpa [MemL2] using hf)
    simp only [one_mul, inv_one] at hcs
    have hgH : ∑' m, (1 + kSq m) * ‖g m‖ ^ 2 = S := by
      rw [tsum_eq_sum (s := F) (fun y hy => by simp [hgdef, hy]), hSdef]
      refine Finset.sum_congr rfl fun y hy => ?_
      simp only [hgdef, hy, ite_true, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (bracket_pos y)), mul_pow]
      have := (bracket_pos y).ne'
      field_simp
    have h1 : S ^ 2 ≤ C * S * normL2Sq f := by
      have e : ‖(S : ℂ)‖ ^ 2 = S ^ 2 := by
        rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      rw [← e, ← hlhs, hsym]
      refine hcs.2.trans ?_
      rw [hgH] at hTgb
      exact mul_le_mul_of_nonneg_right hTgb hL
    exact vo_le_of_sq_le hS0 hC0 hL h1
  have hnn : 0 ≤ fun y => (1 + kSq y)⁻¹ * ‖keConv V f y‖ ^ 2 := fun y => by
    have := bracket_pos y; positivity
  exact ⟨summable_of_sum_le hnn key, Real.tsum_le_of_sum_le hnn key⟩

/-- **Assumption 2.1 on `H¹`**: `‖T f‖²₂ ≤ C ‖f‖²_{H¹}` for every `f ∈ H¹`. -/
theorem vo_form_ext {f : Fn D} (hf : MemHs 1 f) :
    Summable (fun y => ‖keConv V f y‖ ^ 2) ∧
      ∑' y, ‖keConv V f y‖ ^ 2 ≤ C * ∑' y, (1 + kSq y) * ‖f y‖ ^ 2 := by
  have hf1 : Summable fun y => (1 + kSq y) * ‖f y‖ ^ 2 := by simpa [MemHs] using hf
  have hH : 0 ≤ ∑' y, (1 + kSq y) * ‖f y‖ ^ 2 :=
    tsum_nonneg fun y => mul_nonneg (bracket_pos y).le (sq_nonneg _)
  have key : ∀ F : Finset (Mom D), ∑ y ∈ F, ‖keConv V f y‖ ^ 2
      ≤ C * ∑' y, (1 + kSq y) * ‖f y‖ ^ 2 := by
    intro F
    set S := ∑ y ∈ F, ‖keConv V f y‖ ^ 2 with hSdef
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun y _ => sq_nonneg _
    set g : Fn D := fun y => if y ∈ F then keConv V f y else 0 with hgdef
    have hgfin : (Function.support g).Finite :=
      F.finite_toSet.subset fun y hy => by
        by_contra h
        apply hy
        simp only [hgdef]
        simp [show y ∉ F by simpa using h]
    have hgL : MemL2 g := by
      exact summable_of_ne_finset_zero (s := F) (fun y hy => by simp [hgdef, hy])
    have hlhs : ∑' y, conj (g y) * keConv V f y = (S : ℂ) := by
      rw [tsum_eq_sum (s := F) (fun y hy => by simp [hgdef, hy]), hSdef]
      push_cast
      refine Finset.sum_congr rfl fun y hy => ?_
      simp only [hgdef, hy, ite_true]
      rw [Complex.conj_mul']
    have hsym := vo_sym_fin hreal heven hV hgfin hf.memL2
    obtain ⟨hd, hdb⟩ := vo_dual_bound hreal heven hV hC0 hC hgL
    have hcs := vo_cs (w := fun y : Mom D => (1 + kSq y)⁻¹)
      (fun y => inv_pos.mpr (bracket_pos y)) (u := keConv V g) (v := f) hd
      (by simpa only [inv_inv] using hf1)
    simp only [inv_inv] at hcs
    have hgL2 : normL2Sq g = S := by
      rw [normL2Sq, tsum_eq_sum (s := F) (fun y hy => by simp [hgdef, hy]), hSdef]
      refine Finset.sum_congr rfl fun y hy => ?_
      simp only [hgdef, hy, ite_true]
    have h1 : S ^ 2 ≤ C * S * ∑' y, (1 + kSq y) * ‖f y‖ ^ 2 := by
      have e : ‖(S : ℂ)‖ ^ 2 = S ^ 2 := by
        rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      rw [← e, ← hlhs, hsym]
      refine hcs.2.trans ?_
      rw [hgL2] at hdb
      exact mul_le_mul_of_nonneg_right hdb hH
    exact vo_le_of_sq_le hS0 hC0 hH h1
  have hnn : 0 ≤ fun y => ‖keConv V f y‖ ^ 2 := fun y => sq_nonneg _
  exact ⟨summable_of_sum_le hnn key, Real.tsum_le_of_sum_le hnn key⟩

/-- The pairing `∑ conj g · T f` converges absolutely for `g ∈ H¹`, `f ∈ L²`. -/
theorem vo_summable_left {g f : Fn D} (hg : MemHs 1 g) (hf : MemL2 f) :
    Summable (fun y => conj (g y) * keConv V f y) ∧
      ‖∑' y, conj (g y) * keConv V f y‖ ^ 2
        ≤ (∑' y, (1 + kSq y) * ‖g y‖ ^ 2) * (C * normL2Sq f) := by
  obtain ⟨hd, hdb⟩ := vo_dual_bound hreal heven hV hC0 hC hf
  have h := vo_cs (w := fun y : Mom D => 1 + kSq y) (fun y => bracket_pos y) (u := g)
    (v := keConv V f) (by simpa [MemHs] using hg) hd
  refine ⟨Summable.of_norm h.1, h.2.trans (mul_le_mul_of_nonneg_left hdb ?_)⟩
  exact tsum_nonneg fun y => mul_nonneg (bracket_pos y).le (sq_nonneg _)

/-- The pairing `∑ conj (T g) · f` converges absolutely for `g ∈ H¹`, `f ∈ L²`. -/
theorem vo_summable_right {g f : Fn D} (hg : MemHs 1 g) (hf : MemL2 f) :
    Summable (fun z => conj (keConv V g z) * f z) ∧
      ‖∑' z, conj (keConv V g z) * f z‖ ^ 2
        ≤ (C * ∑' y, (1 + kSq y) * ‖g y‖ ^ 2) * normL2Sq f := by
  obtain ⟨hT, hTb⟩ := vo_form_ext hreal heven hV hC0 hC hg
  have h := vo_cs (w := fun _ : Mom D => (1 : ℝ)) (fun _ => one_pos) (u := keConv V g)
    (v := f) (by simpa using hT) (by simpa [MemL2] using hf)
  simp only [one_mul, inv_one] at h
  exact ⟨Summable.of_norm h.1, h.2.trans (mul_le_mul_of_nonneg_right hTb
    (tsum_nonneg fun _ => sq_nonneg _))⟩

/-- **Symmetry** of `T = V̂ ⋆ ·`: `∑ conj g · T f = ∑ conj (T g) · f` for `g ∈ H¹`, `f ∈ L²`. -/
theorem vo_sym {g f : Fn D} (hg : MemHs 1 g) (hf : MemL2 f) :
    ∑' y, conj (g y) * keConv V f y = ∑' z, conj (keConv V g z) * f z := by
  set Lf := normL2Sq f
  have hLf : 0 ≤ Lf := tsum_nonneg fun _ => sq_nonneg _
  set gs : Finset (Mom D) → Fn D := fun s y => if y ∈ s then g y else 0 with hgs
  have hdiff : ∀ s y, (g - gs s) y = if y ∈ s then 0 else g y := fun s y => by
    by_cases h : y ∈ s <;> simp [hgs, h]
  have hle1 : ∀ (h : Fn D) (s : Finset (Mom D)) (y : Mom D),
      (1 + kSq y) * ‖(if y ∈ s then h y else 0)‖ ^ 2 ≤ (1 + kSq y) * ‖h y‖ ^ 2 := by
    intro h s y
    split_ifs
    · exact le_rfl
    · rw [norm_zero, zero_pow two_ne_zero, mul_zero]
      exact mul_nonneg (bracket_pos y).le (sq_nonneg _)
  have hg1 : Summable fun y => (1 + kSq y) * ‖g y‖ ^ 2 := by simpa [MemHs] using hg
  have hH1 : ∀ h : Fn D, MemHs 1 h ↔ Summable fun y => (1 + kSq y) * ‖h y‖ ^ 2 := by
    intro h; simp [MemHs]
  have hgsH : ∀ s, MemHs 1 (gs s) := fun s => by
    refine (hH1 _).mpr (Summable.of_nonneg_of_le (fun y => mul_nonneg (bracket_pos y).le
      (sq_nonneg _)) (fun y => ?_) hg1)
    simpa [hgs] using hle1 g s y
  have hdH : ∀ s, MemHs 1 (g - gs s) := fun s => by
    refine (hH1 _).mpr (Summable.of_nonneg_of_le (fun y => mul_nonneg (bracket_pos y).le
      (sq_nonneg _)) (fun y => ?_) hg1)
    rw [hdiff]
    split_ifs
    · rw [norm_zero, zero_pow two_ne_zero, mul_zero]
      exact mul_nonneg (bracket_pos y).le (sq_nonneg _)
    · exact le_rfl
  set F : Mom D → ℝ := fun y => (1 + kSq y) * ‖g y‖ ^ 2
  set τ : Finset (Mom D) → ℝ := fun s => ∑' y, (1 + kSq y) * ‖(g - gs s) y‖ ^ 2 with hτdef
  have hτ0 : ∀ s, 0 ≤ τ s := fun s =>
    tsum_nonneg fun y => mul_nonneg (bracket_pos y).le (sq_nonneg _)
  have hτ : Tendsto τ atTop (𝓝 0) := by
    have e : ∀ s, τ s = ∑' y, F y - ∑ y ∈ s, F y := fun s => by
      have hA : Summable fun y => (if y ∈ s then F y else 0) :=
        summable_of_ne_finset_zero (s := s) (fun y hy => by simp [hy])
      have hB : Summable fun y => (1 + kSq y) * ‖(g - gs s) y‖ ^ 2 := (hH1 _).mp (hdH s)
      have hsplit : ∀ y, F y = (if y ∈ s then F y else 0) + (1 + kSq y) * ‖(g - gs s) y‖ ^ 2 :=
        fun y => by by_cases h : y ∈ s <;> simp [hdiff, h, F]
      rw [tsum_congr hsplit, hA.tsum_add hB, tsum_eq_sum (s := s) (fun y hy => by simp [hy])]
      rw [Finset.sum_congr rfl fun y hy =>
        (by simp [hy] : (if y ∈ s then F y else 0) = F y)]
      ring
    have := (tendsto_const_nhds (x := ∑' y, F y)).sub hg1.hasSum
    simp only [sub_self] at this
    exact this.congr fun s => (e s).symm
  -- the two sides agree on truncations
  have hfin : ∀ s, ∑' y, conj (gs s y) * keConv V f y = ∑' z, conj (keConv V (gs s) z) * f z :=
    fun s => vo_sym_fin hreal heven hV ((s.finite_toSet).subset fun y hy => by
      by_contra h
      apply hy
      simp only [hgs]
      simp [show y ∉ s by simpa using h]) hf
  set L := ∑' y, conj (g y) * keConv V f y
  set R := ∑' z, conj (keConv V g z) * f z
  have hbound : ∀ s, ‖L - R‖ ≤ 2 * √(C * τ s * Lf) := by
    intro s
    have hL1 := (vo_summable_left hreal heven hV hC0 hC hg hf).1
    have hLs := (vo_summable_left hreal heven hV hC0 hC (hgsH s) hf).1
    have hR1 := (vo_summable_right hreal heven hV hC0 hC hg hf).1
    have hRs := (vo_summable_right hreal heven hV hC0 hC (hgsH s) hf).1
    have eL : L - ∑' y, conj (gs s y) * keConv V f y
        = ∑' y, conj ((g - gs s) y) * keConv V f y := by
      rw [← hL1.tsum_sub hLs]
      refine tsum_congr fun y => ?_
      simp only [Pi.sub_apply, map_sub]
      ring
    have eR : R - ∑' z, conj (keConv V (gs s) z) * f z
        = ∑' z, conj (keConv V (g - gs s) z) * f z := by
      rw [← hR1.tsum_sub hRs, vo_conv_sub hV hg.memL2 (hgsH s).memL2]
      refine tsum_congr fun z => ?_
      simp only [Pi.sub_apply, map_sub]
      ring
    have b1 : ‖L - ∑' y, conj (gs s y) * keConv V f y‖ ≤ √(C * τ s * Lf) := by
      rw [eL]
      have h := (vo_summable_left hreal heven hV hC0 hC (hdH s) hf).2
      refine (le_abs_self _).trans (Real.abs_le_sqrt (h.trans_eq ?_))
      ring
    have b2 : ‖R - ∑' z, conj (keConv V (gs s) z) * f z‖ ≤ √(C * τ s * Lf) := by
      rw [eR]
      have h := (vo_summable_right hreal heven hV hC0 hC (hdH s) hf).2
      exact (le_abs_self _).trans (Real.abs_le_sqrt h)
    have e : L - R = (L - ∑' y, conj (gs s y) * keConv V f y)
        - (R - ∑' z, conj (keConv V (gs s) z) * f z) := by
      rw [hfin s]; ring
    rw [e]
    exact (norm_sub_le _ _).trans (by linarith)
  have hlim : Tendsto (fun s => 2 * √(C * τ s * Lf)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun s => C * τ s * Lf) atTop (𝓝 0) := by
      simpa using (hτ.const_mul C).mul_const Lf
    have h2 := (Real.continuous_sqrt.tendsto 0).comp h1
    simpa using h2.const_mul 2
  have h0 : ‖L - R‖ ≤ 0 := ge_of_tendsto' hlim hbound
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)

end Dual

end QM.ManyBody.Torus
