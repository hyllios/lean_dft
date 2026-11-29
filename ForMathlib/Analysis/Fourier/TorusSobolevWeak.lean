/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import ForMathlib.Analysis.Fourier.TorusPosition
import ForMathlib.Analysis.Fourier.TorusDeriv
import Mathlib.Algebra.Order.Chebyshev

/-!
# `H^s` on the torus via weak derivatives

`TorusSobolev.lean` defines `H^s(Λ)` by Fourier weights:
`f ∈ H^s` iff `∑_k (1 + |k|^{2s}) |f̂(k)|² < ∞`. Here this is shown to be the textbook Sobolev
space: for integer `s`, `f ∈ H^s` iff every weak derivative `∂^α f` with `|α| ≤ s` exists in `L²`
(weak derivatives against smooth periodic test functions, `ForMathlib.HasWeakDerivMulti`), with
equivalent norms `c ‖f‖²_{H^s} ≤ ∑_{|α| ≤ s} ‖∂^α f‖²_{L²} ≤ C ‖f‖²_{H^s}`, the constants depending
on `D` and `s` only.

The elementary inequalities behind it, for `k ∈ ℝ^D`:
* `∏ₐ (kₐ²)^{αₐ} ≤ |k|^{2|α|} ≤ 1 + |k|^{2s}` for `|α| ≤ s`;
* `|k|^{2s} = (∑ₐ kₐ²)^s ≤ D^s ∑ₐ kₐ^{2s}` (the terms `α = s eₐ`).

## Main definitions and results

* `multiIdxLe D s`: the multi-indices `α : Fin D → ℕ` with `|α| ≤ s`.
* `memHs_iff_hasWeakDerivMulti`: `f ∈ H^s ↔ ∀ |α| ≤ s, ∂^α f ∈ L²` (weakly).
* `normHsSq_equiv`: the norm equivalence.
-/

namespace DFT.Continuum.Torus.TDDFT

open MeasureTheory UnitAddTorus ForMathlib

variable {D : ℕ}

/-- The multi-indices `α : Fin D → ℕ` of order `|α| = ∑ₐ αₐ ≤ s`. -/
def multiIdxLe (D s : ℕ) : Finset (Fin D → ℕ) :=
  (Fintype.piFinset fun _ => Finset.range (s + 1)).filter fun α => ∑ a, α a ≤ s

/-- Membership in `multiIdxLe D s`. -/
theorem mem_multiIdxLe {s : ℕ} {α : Fin D → ℕ} : α ∈ multiIdxLe D s ↔ ∑ a, α a ≤ s := by
  simp only [multiIdxLe, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro h a
  have := Finset.single_le_sum (fun b _ => Nat.zero_le (α b)) (Finset.mem_univ a)
  omega

/-! ## The symbol of `∂^α` and the elementary inequalities -/

/-- The Fourier symbol `∏ₐ (2πi mₐ)^{αₐ}` of `∂^α`. -/
noncomputable def symbolPow (α : Fin D → ℕ) (m : Mom D) : ℂ :=
  ∏ a, (2 * Real.pi * Complex.I * (m a : ℂ)) ^ α a

/-- `|k^α|² = ∏ₐ (kₐ²)^{αₐ}` for `k = 2πm`. -/
noncomputable def kPow (α : Fin D → ℕ) (m : Mom D) : ℝ :=
  ∏ a, ((2 * Real.pi) ^ 2 * ((m a : ℤ) : ℝ) ^ 2) ^ α a

theorem norm_sq_symbolPow (α : Fin D → ℕ) (m : Mom D) : ‖symbolPow α m‖ ^ 2 = kPow α m := by
  rw [symbolPow, kPow, norm_prod, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [norm_pow, ← pow_mul, mul_comm (α a) 2, pow_mul]
  congr 1
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Complex.norm_intCast, Real.norm_eq_abs, Complex.norm_ofNat, mul_pow, mul_pow, mul_pow,
    sq_abs, sq_abs]

theorem kPow_nonneg (α : Fin D → ℕ) (m : Mom D) : 0 ≤ kPow α m :=
  Finset.prod_nonneg fun _ _ => by positivity

theorem kSq_eq_sum (m : Mom D) : kSq m = ∑ a, (2 * Real.pi) ^ 2 * ((m a : ℤ) : ℝ) ^ 2 := by
  rw [kSq, Finset.mul_sum]

/-- `∏ₐ (kₐ²)^{αₐ} ≤ 1 + |k|^{2s}` for `|α| ≤ s`. -/
theorem kPow_le {s : ℕ} {α : Fin D → ℕ} (hα : ∑ a, α a ≤ s) (m : Mom D) :
    kPow α m ≤ 1 + kSq m ^ s := by
  have hK := kSq_nonneg m
  have h1 : kPow α m ≤ kSq m ^ (∑ a, α a) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun a _ => ?_
    refine pow_le_pow_left₀ (by positivity) ?_ _
    rw [kSq_eq_sum]
    exact Finset.single_le_sum (f := fun b => (2 * Real.pi) ^ 2 * ((m b : ℤ) : ℝ) ^ 2)
      (fun b _ => by positivity) (Finset.mem_univ a)
  refine h1.trans ?_
  rcases le_or_gt (kSq m) 1 with h | h
  · have := pow_le_one₀ hK h (n := ∑ a, α a)
    have := pow_nonneg hK s
    linarith
  · have := pow_le_pow_right₀ h.le hα
    linarith

/-- The weight `∑_{|α| ≤ s} ∏ₐ (kₐ²)^{αₐ}`. -/
noncomputable def weightLe (D s : ℕ) (m : Mom D) : ℝ := ∑ α ∈ multiIdxLe D s, kPow α m

theorem kPow_zero (m : Mom D) : kPow 0 m = 1 := by simp [kPow]

theorem one_le_weightLe (s : ℕ) (m : Mom D) : 1 ≤ weightLe D s m := by
  rw [← kPow_zero m]
  exact Finset.single_le_sum (fun α _ => kPow_nonneg α m) (mem_multiIdxLe.mpr (by simp))

theorem weightLe_le (s : ℕ) (m : Mom D) :
    weightLe D s m ≤ (multiIdxLe D s).card * (1 + kSq m ^ s) := by
  rw [← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun α hα => kPow_le (mem_multiIdxLe.mp hα) m

theorem kPow_single (a : Fin D) (s : ℕ) (m : Mom D) :
    kPow (Pi.single a s) m = ((2 * Real.pi) ^ 2 * ((m a : ℤ) : ℝ) ^ 2) ^ s := by
  rw [kPow, Finset.prod_eq_single a]
  · simp
  · intro b _ hb; simp [hb]
  · simp

/-- `|k|^{2s} ≤ D^s ∑ₐ kₐ^{2s}` for `s ≥ 1`. -/
theorem kSq_pow_le {s : ℕ} (hs : 0 < s) (m : Mom D) :
    kSq m ^ s ≤ (D : ℝ) ^ s * ∑ a, kPow (Pi.single a s) m := by
  simp only [kPow_single]
  rw [kSq_eq_sum]
  set x : Fin D → ℝ := fun a => (2 * Real.pi) ^ 2 * ((m a : ℤ) : ℝ) ^ 2 with hx
  have hx0 : ∀ a ∈ Finset.univ, 0 ≤ x a := fun a _ => by positivity
  rcases s with _ | t
  · omega
  rcases Nat.eq_zero_or_pos D with hD | hD
  · subst hD; simp
  have hc := pow_sum_div_card_le_sum_pow hx0 t
  simp only [Finset.card_univ, Fintype.card_fin] at hc
  have hDt : (0 : ℝ) < (D : ℝ) ^ t := by positivity
  rw [div_le_iff₀ hDt] at hc
  have hS : 0 ≤ ∑ a, x a ^ (t + 1) := Finset.sum_nonneg fun a _ => by positivity
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have : (D : ℝ) ^ t ≤ (D : ℝ) ^ (t + 1) := pow_le_pow_right₀ hD1 (Nat.le_succ t)
  calc (∑ a, x a) ^ (t + 1) ≤ (∑ a, x a ^ (t + 1)) * (D : ℝ) ^ t := hc
    _ ≤ (D : ℝ) ^ (t + 1) * ∑ a, x a ^ (t + 1) := by nlinarith

/-- `1 + |k|^{2s} ≤ (2 + D^s) ∑_{|α| ≤ s} ∏ₐ (kₐ²)^{αₐ}`. -/
theorem le_weightLe (s : ℕ) (m : Mom D) :
    1 + kSq m ^ s ≤ (2 + (D : ℝ) ^ s) * weightLe D s m := by
  have hW := one_le_weightLe s m
  have hDs : (0 : ℝ) ≤ (D : ℝ) ^ s := by positivity
  rcases Nat.eq_zero_or_pos s with hs | hs
  · subst hs; simp only [pow_zero]; nlinarith
  -- the terms `α = 0` and `α = s eₐ` of the weight
  have hinj : Function.Injective fun a : Fin D => (Pi.single a s : Fin D → ℕ) := by
    intro a b hab
    by_contra hne
    have := congrFun hab a
    simp [hne] at this
    omega
  have h0 : (0 : Fin D → ℕ) ∉ Finset.univ.image fun a : Fin D => (Pi.single a s : Fin D → ℕ) := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro a ha
    have := congrFun ha a
    simp at this
    omega
  have hsub : insert 0 (Finset.univ.image fun a : Fin D => (Pi.single a s : Fin D → ℕ)) ⊆
      multiIdxLe D s := by
    intro α hα
    rw [mem_multiIdxLe]
    rcases Finset.mem_insert.mp hα with rfl | hα
    · simp
    · obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hα
      simp
  have hle : 1 + ∑ a, kPow (Pi.single a s) m ≤ weightLe D s m := by
    have := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun α _ _ => kPow_nonneg α m)
    rwa [Finset.sum_insert h0, Finset.sum_image fun a _ b _ h => hinj h, kPow_zero] at this
  have hk := kSq_pow_le hs m
  nlinarith

/-! ## Weak derivatives of coefficient sequences -/

/-- `‖g‖²_{L²} = ∑ₙ |ĝ(n)|²` (Parseval). -/
theorem norm_sq_eq_tsum (g : TorusL2 (Fin D)) : ‖g‖ ^ 2 = ∑' m, ‖mFourierCoeff g m‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (torusBasis.repr g)
  rw [LinearIsometryEquiv.norm_map] at h
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, torusBasis_repr] at h
  exact h

/-- Weak derivatives of `fnToL2 f`, in coefficients. -/
theorem mFourierCoeff_of_hasWeakDerivMulti {f : Fn D} (hf : MemL2 f) {α : Fin D → ℕ}
    {g : TorusL2 (Fin D)} (hg : HasWeakDerivMulti α (fnToL2 f hf) g) (m : Mom D) :
    mFourierCoeff g m = symbolPow α m * f m := by
  rw [(hasWeakDerivMulti_iff α _ g).mp hg m, mFourierCoeff_fnToL2, symbolPow]

/-- Given weak derivatives `g α = ∂^α f` for all `|α| ≤ s`: `∑_{|α| ≤ s} ‖g α‖²` is the weighted
coefficient sum, which converges. -/
theorem sum_norm_sq_eq_tsum {s : ℕ} {f : Fn D} (hf : MemL2 f) (g : (Fin D → ℕ) → TorusL2 (Fin D))
    (hg : ∀ α ∈ multiIdxLe D s, HasWeakDerivMulti α (fnToL2 f hf) (g α)) :
    Summable (fun m => weightLe D s m * ‖f m‖ ^ 2) ∧
      ∑ α ∈ multiIdxLe D s, ‖g α‖ ^ 2 = ∑' m, weightLe D s m * ‖f m‖ ^ 2 := by
  have hterm : ∀ α ∈ multiIdxLe D s, ∀ m, ‖mFourierCoeff (g α) m‖ ^ 2 = kPow α m * ‖f m‖ ^ 2 :=
    fun α hα m => by
      rw [mFourierCoeff_of_hasWeakDerivMulti hf (hg α hα), norm_mul, mul_pow, norm_sq_symbolPow]
  have hsum : ∀ α ∈ multiIdxLe D s, Summable fun m => kPow α m * ‖f m‖ ^ 2 := fun α hα => by
    have := summable_sq_mFourierCoeff (g α)
    simp only [hterm α hα] at this
    exact this
  have hW : (fun m => weightLe D s m * ‖f m‖ ^ 2) =
      fun m => ∑ α ∈ multiIdxLe D s, kPow α m * ‖f m‖ ^ 2 := by
    funext m; rw [weightLe, Finset.sum_mul]
  refine ⟨hW ▸ summable_sum hsum, ?_⟩
  rw [hW, Summable.tsum_finsetSum hsum]
  refine Finset.sum_congr rfl fun α hα => ?_
  rw [norm_sq_eq_tsum]
  exact tsum_congr (hterm α hα)

/-- `H^s` membership from the weighted bound. -/
theorem memHs_of_summable_weightLe {s : ℕ} {f : Fn D}
    (h : Summable fun m => weightLe D s m * ‖f m‖ ^ 2) : MemHs s f := by
  refine Summable.of_nonneg_of_le (fun m => ?_) (fun m => ?_) (h.mul_left (2 + (D : ℝ) ^ s))
  · have := kSq_nonneg m
    positivity
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_weightLe s m) (by positivity)

/-- **`H^s` is the Sobolev space of weak derivatives**: for `f ∈ L²`, `f ∈ H^s` iff for every
multi-index `α` with `|α| ≤ s` the weak derivative `∂^α f` exists in `L²`. -/
theorem memHs_iff_hasWeakDerivMulti (s : ℕ) (f : Fn D) (hf : MemL2 f) :
    MemHs s f ↔ ∀ α : Fin D → ℕ, ∑ a, α a ≤ s →
      ∃ g : TorusL2 (Fin D), HasWeakDerivMulti α (fnToL2 f hf) g := by
  constructor
  · intro hs α hα
    have hc : Summable fun m => ‖symbolPow α m * f m‖ ^ 2 := by
      refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_) hs
      rw [norm_mul, mul_pow, norm_sq_symbolPow]
      exact mul_le_mul_of_nonneg_right (kPow_le hα m) (by positivity)
    refine ⟨ofCoeff _ hc, (hasWeakDerivMulti_iff α _ _).mpr fun m => ?_⟩
    rw [mFourierCoeff_ofCoeff, mFourierCoeff_fnToL2, symbolPow]
  · intro h
    classical
    let g : (Fin D → ℕ) → TorusL2 (Fin D) := fun α =>
      if hα : ∑ a, α a ≤ s then (h α hα).choose else 0
    have hg : ∀ α ∈ multiIdxLe D s, HasWeakDerivMulti α (fnToL2 f hf) (g α) := by
      intro α hα
      have hα' := mem_multiIdxLe.mp hα
      simp only [g, hα', dite_true]
      exact (h α hα').choose_spec
    exact memHs_of_summable_weightLe (sum_norm_sq_eq_tsum hf g hg).1

/-- **Norm equivalence**: `c ‖f‖²_{H^s} ≤ ∑_{|α| ≤ s} ‖∂^α f‖²_{L²} ≤ C ‖f‖²_{H^s}`, with
constants depending only on `D` and `s`, for any family `g α` of weak derivatives `∂^α f`. -/
theorem normHsSq_equiv (D s : ℕ) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (f : Fn D) (hf : MemL2 f) (g : (Fin D → ℕ) → TorusL2 (Fin D)),
      (∀ α ∈ multiIdxLe D s, HasWeakDerivMulti α (fnToL2 f hf) (g α)) →
        c * normHsSq s f ≤ ∑ α ∈ multiIdxLe D s, ‖g α‖ ^ 2 ∧
          ∑ α ∈ multiIdxLe D s, ‖g α‖ ^ 2 ≤ C * normHsSq s f := by
  have hpos : (0 : ℝ) < 2 + (D : ℝ) ^ s := by positivity
  have hcard : (0 : ℝ) < (multiIdxLe D s).card := by
    exact_mod_cast Finset.card_pos.mpr ⟨0, mem_multiIdxLe.mpr (by simp)⟩
  refine ⟨(2 + (D : ℝ) ^ s)⁻¹, (multiIdxLe D s).card, inv_pos.mpr hpos, hcard, ?_⟩
  intro f hf g hg
  obtain ⟨hW, heq⟩ := sum_norm_sq_eq_tsum hf g hg
  have hs : MemHs s f := memHs_of_summable_weightLe hW
  rw [heq, normHsSq, ← tsum_mul_left, ← tsum_mul_left]
  constructor
  · refine (hs.mul_left _).tsum_le_tsum (fun m => ?_) hW
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [inv_mul_le_iff₀ hpos]
    exact le_weightLe s m
  · refine hW.tsum_le_tsum (fun m => ?_) (hs.mul_left _)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (weightLe_le s m) (by positivity)

end DFT.Continuum.Torus.TDDFT
