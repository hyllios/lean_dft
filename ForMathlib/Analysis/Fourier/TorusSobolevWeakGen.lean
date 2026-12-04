/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import ForMathlib.Analysis.Fourier.TorusSobolevWeak

/-!
# `H^s = W^{s,2}` on the torus `(ℝ/ℤ)^d` for an arbitrary finite index type `d`

`TorusSobolevWeak.lean` proves, on `Λ = (ℝ/ℤ)^D` indexed by `Fin D`, that the Fourier-weighted
space `H^s` (`∑ (1 + |k|^{2s}) |f̂(k)|² < ∞`, paper Notation 2.2) is the space of `L²` functions
whose weak derivatives `∂^α f`, `|α| ≤ s`, lie in `L²`, with equivalent norms. Here the same
statements are made for the torus indexed by any finite type `d`; the case
`d = Fin N × Fin D` is the configuration space `Λ^N` of `N` particles
(`QM/ManyBody/Torus/Position/Sobolev.lean`).

All statements here are *pending approval* (`docs/AGENTS.md` §4).

## Main definitions and results

* `torusKSq n = (2π)² ∑ᵢ nᵢ²`, i.e. `|k|²` for `k = 2πn`.
* `multiIdxLeOn d s`: the multi-indices `α : d → ℕ` with `|α| ≤ s`.
* `MemWs s f`: `f ∈ W^{s,2}`, all weak derivatives of order `≤ s` in `L²`.
* `summable_sobolev_iff_hasWeakDerivMulti`: `f ∈ H^s ↔ ∀ |α| ≤ s, ∂^α f ∈ L²` (weakly).
* `sobolev_norm_equiv`: `c ‖f‖²_{H^s} ≤ ∑_{|α| ≤ s} ‖∂^α f‖² ≤ C ‖f‖²_{H^s}`.
-/

namespace ForMathlib

open MeasureTheory UnitAddTorus

variable {d : Type*} [Fintype d]

/-- `|k|² = (2π)² ∑ᵢ nᵢ²` for the momentum `k = 2πn`, `n : d → ℤ`. -/
noncomputable def torusKSq (n : d → ℤ) : ℝ := (2 * Real.pi) ^ 2 * ∑ i, ((n i : ℤ) : ℝ) ^ 2

/-- The multi-indices `α : d → ℕ` of order `|α| = ∑ᵢ αᵢ ≤ s`. -/
def multiIdxLeOn (d : Type*) [Fintype d] [DecidableEq d] (s : ℕ) : Finset (d → ℕ) :=
  (Fintype.piFinset fun _ => Finset.range (s + 1)).filter fun α => ∑ i, α i ≤ s

/-- Membership in `multiIdxLeOn d s`. -/
theorem mem_multiIdxLeOn [DecidableEq d] {s : ℕ} {α : d → ℕ} :
    α ∈ multiIdxLeOn d s ↔ ∑ i, α i ≤ s := by
  simp only [multiIdxLeOn, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro h a
  have := Finset.single_le_sum (fun b _ => Nat.zero_le (α b)) (Finset.mem_univ a)
  omega

/-- `|k|² ≥ 0`. -/
theorem torusKSq_nonneg (n : d → ℤ) : 0 ≤ torusKSq n := by
  unfold torusKSq
  positivity

/-- The Fourier symbol `∏ₐ (2πi mₐ)^{αₐ}` of `∂^α`. -/
noncomputable def symbolPowOn (α : d → ℕ) (m : d → ℤ) : ℂ :=
  ∏ a, (2 * Real.pi * Complex.I * (m a : ℂ)) ^ α a

/-- `|k^α|² = ∏ₐ (kₐ²)^{αₐ}` for `k = 2πm`. -/
noncomputable def kPowOn (α : d → ℕ) (m : d → ℤ) : ℝ :=
  ∏ a, ((2 * Real.pi) ^ 2 * ((m a : ℤ) : ℝ) ^ 2) ^ α a

theorem norm_sq_symbolPowOn (α : d → ℕ) (m : d → ℤ) : ‖symbolPowOn α m‖ ^ 2 = kPowOn α m := by
  rw [symbolPowOn, kPowOn, norm_prod, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [norm_pow, ← pow_mul, mul_comm (α a) 2, pow_mul]
  congr 1
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Complex.norm_intCast, Real.norm_eq_abs, Complex.norm_ofNat, mul_pow, mul_pow, mul_pow,
    sq_abs, sq_abs]

theorem kPowOn_nonneg (α : d → ℕ) (m : d → ℤ) : 0 ≤ kPowOn α m :=
  Finset.prod_nonneg fun _ _ => by positivity

theorem torusKSq_eq_sum (m : d → ℤ) :
    torusKSq m = ∑ a, (2 * Real.pi) ^ 2 * ((m a : ℤ) : ℝ) ^ 2 := by
  rw [torusKSq, Finset.mul_sum]

/-- `∏ₐ (kₐ²)^{αₐ} ≤ 1 + |k|^{2s}` for `|α| ≤ s`. -/
theorem kPowOn_le {s : ℕ} {α : d → ℕ} (hα : ∑ a, α a ≤ s) (m : d → ℤ) :
    kPowOn α m ≤ 1 + torusKSq m ^ s := by
  have hK := torusKSq_nonneg m
  have h1 : kPowOn α m ≤ torusKSq m ^ (∑ a, α a) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun a _ => ?_
    refine pow_le_pow_left₀ (by positivity) ?_ _
    rw [torusKSq_eq_sum]
    exact Finset.single_le_sum (f := fun b => (2 * Real.pi) ^ 2 * ((m b : ℤ) : ℝ) ^ 2)
      (fun b _ => by positivity) (Finset.mem_univ a)
  refine h1.trans ?_
  rcases le_or_gt (torusKSq m) 1 with h | h
  · have := pow_le_one₀ hK h (n := ∑ a, α a)
    have := pow_nonneg hK s
    linarith
  · have := pow_le_pow_right₀ h.le hα
    linarith

/-- The weight `∑_{|α| ≤ s} ∏ₐ (kₐ²)^{αₐ}`. -/
noncomputable def weightLeOn [DecidableEq d] (s : ℕ) (m : d → ℤ) : ℝ :=
  ∑ α ∈ multiIdxLeOn d s, kPowOn α m

theorem kPowOn_zero (m : d → ℤ) : kPowOn 0 m = 1 := by simp [kPowOn]

theorem one_le_weightLeOn [DecidableEq d] (s : ℕ) (m : d → ℤ) : 1 ≤ weightLeOn s m := by
  rw [← kPowOn_zero m]
  exact Finset.single_le_sum (fun α _ => kPowOn_nonneg α m) (mem_multiIdxLeOn.mpr (by simp))

theorem weightLeOn_le [DecidableEq d] (s : ℕ) (m : d → ℤ) :
    weightLeOn s m ≤ (multiIdxLeOn d s).card * (1 + torusKSq m ^ s) := by
  rw [← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun α hα => kPowOn_le (mem_multiIdxLeOn.mp hα) m

theorem kPowOn_single [DecidableEq d] (a : d) (s : ℕ) (m : d → ℤ) :
    kPowOn (Pi.single a s) m = ((2 * Real.pi) ^ 2 * ((m a : ℤ) : ℝ) ^ 2) ^ s := by
  rw [kPowOn, Finset.prod_eq_single a]
  · simp
  · intro b _ hb; simp [hb]
  · simp

/-- `|k|^{2s} ≤ D^s ∑ₐ kₐ^{2s}` for `s ≥ 1`. -/
theorem torusKSq_pow_le [DecidableEq d] {s : ℕ} (hs : 0 < s) (m : d → ℤ) :
    torusKSq m ^ s ≤ (Fintype.card d : ℝ) ^ s * ∑ a, kPowOn (Pi.single a s) m := by
  simp only [kPowOn_single]
  rw [torusKSq_eq_sum]
  set x : d → ℝ := fun a => (2 * Real.pi) ^ 2 * ((m a : ℤ) : ℝ) ^ 2 with hx
  have hx0 : ∀ a ∈ Finset.univ, 0 ≤ x a := fun a _ => by positivity
  rcases s with _ | t
  · omega
  rcases Nat.eq_zero_or_pos (Fintype.card d) with hD | hD
  · have : IsEmpty d := Fintype.card_eq_zero_iff.mp hD
    simp
  have hc := pow_sum_div_card_le_sum_pow hx0 t
  simp only [Finset.card_univ] at hc
  have hDt : (0 : ℝ) < (Fintype.card d : ℝ) ^ t := by positivity
  rw [div_le_iff₀ hDt] at hc
  have hS : 0 ≤ ∑ a, x a ^ (t + 1) := Finset.sum_nonneg fun a _ => by positivity
  have hD1 : (1 : ℝ) ≤ Fintype.card d := by exact_mod_cast hD
  have : (Fintype.card d : ℝ) ^ t ≤ (Fintype.card d : ℝ) ^ (t + 1) :=
    pow_le_pow_right₀ hD1 (Nat.le_succ t)
  calc (∑ a, x a) ^ (t + 1) ≤ (∑ a, x a ^ (t + 1)) * (Fintype.card d : ℝ) ^ t := hc
    _ ≤ (Fintype.card d : ℝ) ^ (t + 1) * ∑ a, x a ^ (t + 1) := by nlinarith

/-- `1 + |k|^{2s} ≤ (2 + D^s) ∑_{|α| ≤ s} ∏ₐ (kₐ²)^{αₐ}`. -/
theorem le_weightLeOn [DecidableEq d] (s : ℕ) (m : d → ℤ) :
    1 + torusKSq m ^ s ≤ (2 + (Fintype.card d : ℝ) ^ s) * weightLeOn s m := by
  have hW := one_le_weightLeOn s m
  have hDs : (0 : ℝ) ≤ (Fintype.card d : ℝ) ^ s := by positivity
  rcases Nat.eq_zero_or_pos s with hs | hs
  · subst hs; simp only [pow_zero]; nlinarith
  -- the terms `α = 0` and `α = s eₐ` of the weight
  have hinj : Function.Injective fun a : d => (Pi.single a s : d → ℕ) := by
    intro a b hab
    by_contra hne
    have := congrFun hab a
    simp [hne] at this
    omega
  have h0 : (0 : d → ℕ) ∉ Finset.univ.image fun a : d => (Pi.single a s : d → ℕ) := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro a ha
    have := congrFun ha a
    simp at this
    omega
  have hsub : insert 0 (Finset.univ.image fun a : d => (Pi.single a s : d → ℕ)) ⊆
      multiIdxLeOn d s := by
    intro α hα
    rw [mem_multiIdxLeOn]
    rcases Finset.mem_insert.mp hα with rfl | hα
    · simp
    · obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hα
      simp
  have hle : 1 + ∑ a, kPowOn (Pi.single a s) m ≤ weightLeOn s m := by
    have := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun α _ _ => kPowOn_nonneg α m)
    rwa [Finset.sum_insert h0, Finset.sum_image fun a _ b _ h => hinj h, kPowOn_zero] at this
  have hk := torusKSq_pow_le hs m
  nlinarith

/-- `‖g‖²_{L²} = ∑ₙ |ĝ(n)|²` (Parseval). -/
theorem norm_sq_eq_tsum_mFourierCoeff (g : TorusL2 d) :
    ‖g‖ ^ 2 = ∑' m, ‖mFourierCoeff g m‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (torusBasis.repr g)
  rw [LinearIsometryEquiv.norm_map] at h
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, torusBasis_repr] at h
  exact h

/-- `f ∈ W^{s,2}((ℝ/ℤ)^d)`: every weak derivative `∂^α f` with `|α| ≤ s` exists in `L²`. -/
def MemWs [DecidableEq d] (s : ℕ) (f : TorusL2 d) : Prop :=
  ∀ α : d → ℕ, ∑ i, α i ≤ s → ∃ g : TorusL2 d, HasWeakDerivMulti α f g

/-- Given weak derivatives `g α = ∂^α f` for all `|α| ≤ s`: `∑_{|α| ≤ s} ‖g α‖²` is the weighted
coefficient sum, which converges. -/
theorem sum_norm_sq_eq_tsum_weightLeOn [DecidableEq d] {s : ℕ} (f : TorusL2 d)
    (g : (d → ℕ) → TorusL2 d) (hg : ∀ α ∈ multiIdxLeOn d s, HasWeakDerivMulti α f (g α)) :
    Summable (fun n => weightLeOn s n * ‖mFourierCoeff f n‖ ^ 2) ∧
      ∑ α ∈ multiIdxLeOn d s, ‖g α‖ ^ 2 = ∑' n, weightLeOn s n * ‖mFourierCoeff f n‖ ^ 2 := by
  have hterm : ∀ α ∈ multiIdxLeOn d s, ∀ n,
      ‖mFourierCoeff (g α) n‖ ^ 2 = kPowOn α n * ‖mFourierCoeff f n‖ ^ 2 := fun α hα n => by
    rw [(hasWeakDerivMulti_iff α f (g α)).mp (hg α hα) n, norm_mul, mul_pow]
    congr 1
    exact norm_sq_symbolPowOn α n
  have hsum : ∀ α ∈ multiIdxLeOn d s, Summable fun n => kPowOn α n * ‖mFourierCoeff f n‖ ^ 2 :=
    fun α hα => by
      have := summable_sq_mFourierCoeff (g α)
      simp only [hterm α hα] at this
      exact this
  have hW : (fun n => weightLeOn s n * ‖mFourierCoeff f n‖ ^ 2) =
      fun n => ∑ α ∈ multiIdxLeOn d s, kPowOn α n * ‖mFourierCoeff f n‖ ^ 2 := by
    funext n; rw [weightLeOn, Finset.sum_mul]
  refine ⟨hW ▸ summable_sum hsum, ?_⟩
  rw [hW, Summable.tsum_finsetSum hsum]
  refine Finset.sum_congr rfl fun α hα => ?_
  rw [norm_sq_eq_tsum_mFourierCoeff]
  exact tsum_congr (hterm α hα)

/-- The `H^s` weight sum from the weighted bound. -/
theorem summable_sobolev_of_weightLeOn [DecidableEq d] {s : ℕ} {f : TorusL2 d}
    (h : Summable fun n => weightLeOn s n * ‖mFourierCoeff f n‖ ^ 2) :
    Summable (fun n : d → ℤ => (1 + torusKSq n ^ s) * ‖mFourierCoeff f n‖ ^ 2) := by
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_)
    (h.mul_left (2 + (Fintype.card d : ℝ) ^ s))
  · have := torusKSq_nonneg n
    positivity
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_weightLeOn s n) (by positivity)

/-- **`H^s` is the Sobolev space of weak derivatives** on `(ℝ/ℤ)^d`: for `f ∈ L²`,
`∑ₙ (1 + |k|^{2s}) |f̂(n)|² < ∞` iff for every multi-index `α` with `|α| ≤ s` the weak
derivative `∂^α f` (against smooth periodic test functions, `HasWeakDerivMulti`) exists in
`L²` (`MemWs s f`). -/
theorem summable_sobolev_iff_hasWeakDerivMulti [DecidableEq d] (s : ℕ) (f : TorusL2 d) :
    Summable (fun n : d → ℤ => (1 + torusKSq n ^ s) * ‖mFourierCoeff f n‖ ^ 2) ↔
      MemWs s f := by
  constructor
  · intro hs α hα
    have hc : Summable fun n => ‖symbolPowOn α n * mFourierCoeff f n‖ ^ 2 := by
      refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hs
      rw [norm_mul, mul_pow, norm_sq_symbolPowOn]
      exact mul_le_mul_of_nonneg_right (kPowOn_le hα n) (by positivity)
    refine ⟨ofCoeff _ hc, (hasWeakDerivMulti_iff α _ _).mpr fun n => ?_⟩
    rw [mFourierCoeff_ofCoeff, symbolPowOn]
  · intro h
    classical
    let g : (d → ℕ) → TorusL2 d := fun α => if hα : ∑ a, α a ≤ s then (h α hα).choose else 0
    have hg : ∀ α ∈ multiIdxLeOn d s, HasWeakDerivMulti α f (g α) := by
      intro α hα
      have hα' := mem_multiIdxLeOn.mp hα
      simp only [g, hα', dite_true]
      exact (h α hα').choose_spec
    exact summable_sobolev_of_weightLeOn (sum_norm_sq_eq_tsum_weightLeOn f g hg).1

/-- **Norm equivalence** on `(ℝ/ℤ)^d`: for any family `g α` of weak derivatives `∂^α f`,
`|α| ≤ s`, the `H^s` weight sum converges and
`c ∑ₙ (1 + |k|^{2s}) |f̂(n)|² ≤ ∑_{|α| ≤ s} ‖∂^α f‖²_{L²} ≤ C ∑ₙ (1 + |k|^{2s}) |f̂(n)|²`,
with constants depending only on `d` and `s`. -/
theorem sobolev_norm_equiv (d : Type*) [Fintype d] [DecidableEq d] (s : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (f : TorusL2 d) (g : (d → ℕ) → TorusL2 d),
      (∀ α ∈ multiIdxLeOn d s, HasWeakDerivMulti α f (g α)) →
        Summable (fun n : d → ℤ => (1 + torusKSq n ^ s) * ‖mFourierCoeff f n‖ ^ 2) ∧
        c * ∑' n, (1 + torusKSq n ^ s) * ‖mFourierCoeff f n‖ ^ 2 ≤
          ∑ α ∈ multiIdxLeOn d s, ‖g α‖ ^ 2 ∧
        ∑ α ∈ multiIdxLeOn d s, ‖g α‖ ^ 2 ≤
          C * ∑' n, (1 + torusKSq n ^ s) * ‖mFourierCoeff f n‖ ^ 2 := by
  have hpos : (0 : ℝ) < 2 + (Fintype.card d : ℝ) ^ s := by positivity
  have hcard : (0 : ℝ) < (multiIdxLeOn d s).card := by
    exact_mod_cast Finset.card_pos.mpr ⟨0, mem_multiIdxLeOn.mpr (by simp)⟩
  refine ⟨(2 + (Fintype.card d : ℝ) ^ s)⁻¹, (multiIdxLeOn d s).card, inv_pos.mpr hpos, hcard, ?_⟩
  intro f g hg
  obtain ⟨hW, heq⟩ := sum_norm_sq_eq_tsum_weightLeOn f g hg
  have hs := summable_sobolev_of_weightLeOn hW
  refine ⟨hs, ?_, ?_⟩
  · rw [heq, ← tsum_mul_left]
    refine (hs.mul_left _).tsum_le_tsum (fun n => ?_) hW
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [inv_mul_le_iff₀ hpos]
    exact le_weightLeOn s n
  · rw [heq, ← tsum_mul_left]
    refine hW.tsum_le_tsum (fun n => ?_) (hs.mul_left _)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (weightLeOn_le s n) (by positivity)

end ForMathlib
