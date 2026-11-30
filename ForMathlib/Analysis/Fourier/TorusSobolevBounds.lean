/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import ForMathlib.Analysis.Fourier.TorusMomenta
import ForMathlib.Analysis.Fourier.TorusPosition
import ForMathlib.Analysis.Normed.WeightedCompact

/-!
# Bounds in the torus Sobolev spaces

Inequalities between the norms of `TorusSobolev.lean` (`‖f‖²_{H^s}`, `‖f‖²_{L²}`), `H² ⊂ ℓ¹` for
`D ≤ 3`, closure properties and convolution sums on `ℤ^D`, used in the
momentum-space proof of Theorem 2.6 of arXiv:2611.22942 (`DFT/Continuum/Torus/TDDFT`), from where
they were moved; the names keep the namespace `DFT.Continuum.Torus.TDDFT` until upstreamed.

## Main results

* `finite_kSq_le`: finitely many momenta with `|k|² ≤ C`.
* `du_l1_le_H2`: `(∑ |f̂|)² ≤ C ‖f‖²_{H²}` for `D ≤ 3`; `du_summable_inv_H2`,
  `du_summable_bracket_inv_sq`: `∑ (1 + |k|⁴)⁻¹ < ∞` for `D ≤ 3`.
* `du_normHsSq_le_of_le`, `du_normHsSq_sub_le`, `nx_normL2Sq_le_H2`, ...: comparison of norms.
* `du_conv_sum`, `ne_summable_conv_prod`: convolution sums of summable sequences.
-/

namespace DFT.Continuum.Torus.TDDFT

variable {D N : ℕ}

section

open Filter Set Topology

/-- Finitely many momenta have `|k|² ≤ C`. -/
theorem finite_kSq_le (C : ℝ) : {m : Mom D | kSq m ≤ C}.Finite := by
  refine (Set.Finite.pi (t := fun _ : Fin D => Icc (-⌈C⌉) ⌈C⌉)
    fun _ => finite_Icc _ _).subset ?_
  intro m hm a _
  have h1 : ((m a ^ 2 : ℤ) : ℝ) ≤ ((⌈C⌉ : ℤ) : ℝ) := by
    push_cast
    exact ((sq_le_kSq m a).trans hm).trans (Int.le_ceil C)
  have h2 := Int.natAbs_le_self_sq (m a)
  rw [← Int.abs_eq_natAbs] at h2
  exact abs_le.1 (h2.trans (Int.cast_le.1 h1))

end

section

open scoped ComplexConjugate

/-- `∑ₙ ∑_q u(n - q) w(q) = (∑ u)(∑ w)` for nonnegative summable `u, w`. -/
theorem du_conv_sum {u w : Mom D → ℝ} (hu0 : ∀ x, 0 ≤ u x) (hw0 : ∀ x, 0 ≤ w x)
    (hu : Summable u) (hw : Summable w) :
    (∀ n, Summable fun q => u (n - q) * w q) ∧ Summable (fun n => ∑' q, u (n - q) * w q) ∧
      ∑' n, ∑' q, u (n - q) * w q = (∑' x, u x) * ∑' q, w q := by
  have hun : Summable fun x => ‖u x‖ := hu.congr fun x => (Real.norm_of_nonneg (hu0 x)).symm
  have hwn : Summable fun x => ‖w x‖ := hw.congr fun x => (Real.norm_of_nonneg (hw0 x)).symm
  have hP := summable_mul_of_summable_norm hun hwn
  let e : Mom D × Mom D ≃ Mom D × Mom D :=
    { toFun := fun p => (p.1 - p.2, p.2), invFun := fun p => (p.1 + p.2, p.2),
      left_inv := fun p => by simp, right_inv := fun p => by simp }
  have hQ : Summable fun p : Mom D × Mom D => u (p.1 - p.2) * w p.2 :=
    e.summable_iff.mpr hP
  refine ⟨fun n => hQ.prod_factor n, hQ.prod, ?_⟩
  calc ∑' n, ∑' q, u (n - q) * w q = ∑' p : Mom D × Mom D, u (p.1 - p.2) * w p.2 :=
        hQ.tsum_prod.symm
    _ = ∑' p : Mom D × Mom D, u p.1 * w p.2 := e.tsum_eq (fun p => u p.1 * w p.2)
    _ = _ := (tsum_mul_tsum_of_summable_norm hun hwn).symm

/-- `∑_q f(n - q) = ∑_q f(q)`. -/
theorem du_summable_sub {f : Mom D → ℝ} (hf : Summable f) (n : Mom D) :
    Summable fun q => f (n - q) :=
  (Equiv.subLeft n).summable_iff.mpr hf

/-- `∑_q f(n - q) = ∑_q f(q)`. -/
theorem du_tsum_sub (f : Mom D → ℝ) (n : Mom D) : ∑' q, f (n - q) = ∑' q, f q :=
  (Equiv.subLeft n).tsum_eq f

/-- `∑_k ⟨k⟩⁻⁴ < ∞` for `D ≤ 3`. -/
theorem du_summable_bracket_inv_sq (hD : D ≤ 3) :
    Summable fun x : Mom D => ((1 + kSq x) ^ 2)⁻¹ := by
  have hDr : (D : ℝ) < 2 * 2 := by
    have : (D : ℝ) ≤ 3 := by exact_mod_cast hD
    linarith
  exact (summable_bracket_rpow_neg hDr).congr fun x => by
    rw [Real.rpow_neg (bracket_pos x).le, Real.rpow_two]

/-- `∑_k (1 + |k|⁴)⁻¹ < ∞` for `D ≤ 3`. -/
theorem du_summable_inv_H2 (hD : D ≤ 3) : Summable fun m : Mom D => (1 + kSq m ^ 2)⁻¹ := by
  refine Summable.of_nonneg_of_le (fun m => by have := kSq_nonneg m; positivity) (fun m => ?_)
    ((du_summable_bracket_inv_sq hD).mul_left 2)
  have hk := kSq_nonneg m
  calc (1 + kSq m ^ 2)⁻¹ ≤ ((1 + kSq m) ^ 2 / 2)⁻¹ :=
        inv_anti₀ (by positivity) (by nlinarith [du_one_add_sq_le (kSq m)])
    _ = 2 * ((1 + kSq m) ^ 2)⁻¹ := by rw [inv_div, div_eq_mul_inv]

/-- For `D ≤ 3`: `(∑_k |ρ̂(k)|)² ≤ C ‖ρ‖²_{H²}`. -/
theorem du_l1_le_H2 (hD : D ≤ 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Fn D, MemHs 2 f →
      Summable (fun m => ‖f m‖) ∧ (∑' m, ‖f m‖) ^ 2 ≤ C * normHsSq 2 f := by
  have hpos : ∀ m : Mom D, 0 < 1 + kSq m ^ 2 := fun m => by have := kSq_nonneg m; positivity
  refine ⟨∑' m : Mom D, (1 + kSq m ^ 2)⁻¹, tsum_nonneg fun m => (inv_pos.mpr (hpos m)).le,
    fun f hf => ?_⟩
  have ea : ∀ m, (1 + kSq m ^ 2)⁻¹ = (1 / √(1 + kSq m ^ 2)) ^ 2 := fun m => by
    rw [div_pow, Real.sq_sqrt (hpos m).le, one_pow, one_div]
  have eb : ∀ m, (1 + kSq m ^ 2) * ‖f m‖ ^ 2 = (√(1 + kSq m ^ 2) * ‖f m‖) ^ 2 := fun m => by
    rw [mul_pow, Real.sq_sqrt (hpos m).le]
  have hcs := ForMathlib.summable_mul_and_tsum_mul_sq_le (f := fun m => 1 / √(1 + kSq m ^ 2))
    (g := fun m => √(1 + kSq m ^ 2) * ‖f m‖) (fun m => by positivity) (fun m => by positivity)
    ((du_summable_inv_H2 hD).congr ea) (hf.congr eb)
  have e : ∀ m, 1 / √(1 + kSq m ^ 2) * (√(1 + kSq m ^ 2) * ‖f m‖) = ‖f m‖ := fun m => by
    have : 0 < √(1 + kSq m ^ 2) := Real.sqrt_pos.mpr (hpos m)
    field_simp
  simp only [e] at hcs
  refine ⟨hcs.1, hcs.2.trans_eq ?_⟩
  rw [normHsSq, ← tsum_congr ea, ← tsum_congr eb]

/-- `∑_q (1 + |q|²)² |f̂(q)|² ≤ 2 ‖f‖²_{H²}`. -/
theorem du_summable_sq_weight {f : Fn D} (hf : MemHs 2 f) :
    Summable (fun x => (1 + kSq x) ^ 2 * ‖f x‖ ^ 2) ∧
      ∑' x, (1 + kSq x) ^ 2 * ‖f x‖ ^ 2 ≤ 2 * normHsSq 2 f := by
  have hle : ∀ x, (1 + kSq x) ^ 2 * ‖f x‖ ^ 2 ≤ 2 * ((1 + kSq x ^ 2) * ‖f x‖ ^ 2) := fun x => by
    have := du_one_add_sq_le (kSq x)
    have := sq_nonneg ‖f x‖
    nlinarith
  have hs : Summable fun x => (1 + kSq x) ^ 2 * ‖f x‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun x => by positivity) hle (hf.mul_left 2)
  refine ⟨hs, (Summable.tsum_le_tsum hle hs (hf.mul_left 2)).trans_eq ?_⟩
  rw [tsum_mul_left, normHsSq]

end

section

open Set
open scoped ComplexConjugate

/-- `‖f‖²_{H^s} ≤ 2 ‖f‖²_{H^{s'}}` for `s ≤ s'`. -/
theorem du_normHsSq_le_of_le {s s' : ℕ} (hss : s ≤ s') {f : Fn D} (hf : MemHs s' f) :
    normHsSq s f ≤ 2 * normHsSq s' f := by
  have hle : ∀ m, (1 + kSq m ^ s) * ‖f m‖ ^ 2 ≤ 2 * ((1 + kSq m ^ s') * ‖f m‖ ^ 2) := by
    intro m
    have hk := kSq_nonneg m
    have hp : kSq m ^ s ≤ 1 + kSq m ^ s' := by
      rcases le_total (kSq m) 1 with h1 | h1
      · have := pow_le_one₀ hk h1 (n := s)
        have := pow_nonneg hk s'
        linarith
      · have := pow_le_pow_right₀ h1 hss
        linarith
    have := pow_nonneg hk s'
    have := sq_nonneg ‖f m‖
    nlinarith
  refine (Summable.tsum_le_tsum hle (memHs_mono hss hf) (hf.mul_left 2)).trans_eq ?_
  rw [tsum_mul_left]
  rfl

/-- `‖f - g‖²_{H^s} ≤ 2 ‖f‖²_{H^s} + 2 ‖g‖²_{H^s}`. -/
theorem du_normHsSq_sub_le {s : ℕ} {f g : Fn D} (hf : MemHs s f) (hg : MemHs s g) :
    normHsSq s (f - g) ≤ 2 * normHsSq s f + 2 * normHsSq s g :=
  (ForMathlib.summable_and_tsum_sub_le (fun m => by have := kSq_nonneg m; positivity) hf hg).2

/-- `‖-f‖²_{H^s} = ‖f‖²_{H^s}`. -/
theorem du_normHsSq_neg {s : ℕ} (f : Fn D) : normHsSq s (-f) = normHsSq s f := by
  simp only [normHsSq, Pi.neg_apply, norm_neg]

/-- `∑ |f̂|² ≤ ‖f‖²_{H^s}`. -/
theorem du_tsum_sq_le_normHsSq {s : ℕ} {f : Fn D} (hf : MemHs s f) :
    ∑' m, ‖f m‖ ^ 2 ≤ normHsSq s f :=
  Summable.tsum_le_tsum (fun m => le_mul_of_one_le_left (sq_nonneg _)
    (by have := pow_nonneg (kSq_nonneg m) s; linarith)) hf.summable_sq hf

/-- `∑ |k|² |f̂|² ≤ ‖f‖²_{H¹}`. -/
theorem du_tsum_kSq_le {f : Fn D} (hf : MemHs 1 f) :
    ∑' m, kSq m * ‖f m‖ ^ 2 ≤ normHsSq 1 f := by
  have hle : ∀ m, kSq m * ‖f m‖ ^ 2 ≤ (1 + kSq m ^ 1) * ‖f m‖ ^ 2 := fun m => by
    rw [pow_one]; nlinarith [sq_nonneg ‖f m‖]
  exact Summable.tsum_le_tsum hle (Summable.of_nonneg_of_le
    (fun m => mul_nonneg (kSq_nonneg m) (sq_nonneg _)) hle hf) hf

end

section

open Complex Filter Set Topology
open scoped ComplexConjugate

/-- A product family `‖ρ̂(m - q)‖ c(m)` is summable on `ℤ^D × ℤ^D` for `ρ̂ ∈ ℓ¹`, `c ∈ ℓ¹`. -/
theorem ne_summable_conv_prod {ρ : Fn D} (hρ : Summable fun m => ‖ρ m‖) {c : Mom D → ℝ}
    (hc0 : ∀ m, 0 ≤ c m) (hc : Summable c) :
    Summable (fun x : Mom D × Mom D => ‖ρ (x.1 - x.2)‖ * c x.1) := by
  have hrow : ∀ m, Summable fun q => ‖ρ (m - q)‖ := fun m =>
    (Equiv.subLeft m).summable_iff.mpr hρ
  have hrowsum : ∀ m, ∑' q, ‖ρ (m - q)‖ = ∑' q, ‖ρ q‖ := fun m =>
    (Equiv.subLeft m).tsum_eq (fun q => ‖ρ q‖)
  have h0 : 0 ≤ fun x : Mom D × Mom D => ‖ρ (x.1 - x.2)‖ * c x.1 :=
    fun x => mul_nonneg (norm_nonneg _) (hc0 _)
  refine (summable_prod_of_nonneg h0).mpr ⟨fun m => ?_, ?_⟩
  · exact (hrow m).mul_right (c m)
  · have e : ∀ m, ∑' q, ‖ρ (m - q)‖ * c m = (∑' q, ‖ρ q‖) * c m := fun m => by
      rw [tsum_mul_right, hrowsum]
    exact (hc.mul_left (∑' q, ‖ρ q‖)).congr fun m => (e m).symm

/-- `(1 + |k|²)⁻² ‖X(k)‖² ≤ S(k)²` from `‖X(k)‖ ≤ (1 + |k|²) S(k)`. -/
theorem ne_dual_le_sq {X : Fn D} {S : Mom D → ℝ} (m : Mom D)
    (hpt : ‖X m‖ ≤ (1 + kSq m) * S m) : ((1 + kSq m) ^ 2)⁻¹ * ‖X m‖ ^ 2 ≤ S m ^ 2 := by
  have hb := bracket_pos m
  have h1 : ‖X m‖ ^ 2 ≤ ((1 + kSq m) * S m) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hpt 2
  rw [mul_pow] at h1
  calc ((1 + kSq m) ^ 2)⁻¹ * ‖X m‖ ^ 2
      ≤ ((1 + kSq m) ^ 2)⁻¹ * ((1 + kSq m) ^ 2 * S m ^ 2) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = S m ^ 2 := by field_simp

end

section

open Complex Filter Set Topology Metric
open scoped ComplexConjugate

theorem nx_normL2Sq_comm (a b : Fn D) : normL2Sq (a - b) = normL2Sq (b - a) := by
  simp only [normL2Sq, Pi.sub_apply]; congr 1; funext m; rw [norm_sub_rev]

end

section

open Complex Filter Set Topology Metric
open scoped ComplexConjugate

theorem nx_normL2Sq_sub_le2 {X Y : Fn D} (hX : MemL2 X) (hY : MemL2 Y) :
    normL2Sq (X - Y) ≤ 2 * normL2Sq X + 2 * normL2Sq Y := by
  have hle : ∀ m, ‖(X - Y) m‖ ^ 2 ≤ 2 * ‖X m‖ ^ 2 + 2 * ‖Y m‖ ^ 2 := fun m => norm_sub_sq_le _ _
  have hs := (hX.mul_left 2).add (hY.mul_left 2)
  refine (Summable.tsum_le_tsum hle (Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hle hs)
    hs).trans_eq ?_
  rw [(hX.mul_left 2).tsum_add (hY.mul_left 2), tsum_mul_left, tsum_mul_left]; rfl

end

section

open Complex Filter Set Topology Metric
open scoped ComplexConjugate

/-- Reality passes to coefficientwise limits. -/
theorem nx_isReal_of_tendsto {f : ℕ → Fn D} {g : Fn D} (hf : ∀ k, IsReal (f k))
    (h : ∀ m, Tendsto (fun k => f k m) atTop (𝓝 (g m))) : IsReal g := fun m => by
  have h1 : Tendsto (fun k => conj (f k m)) atTop (𝓝 (conj (g m))) :=
    (Complex.continuous_conj.tendsto _).comp (h m)
  have h2 : Tendsto (fun k => f k (-m)) atTop (𝓝 (conj (g m))) := by
    refine h1.congr fun k => ?_; exact (hf k m).symm
  exact tendsto_nhds_unique (h (-m)) h2

end

section

open Complex Filter Set Topology Metric
open scoped ComplexConjugate

/-- `‖a - c‖² ≤ 2 ‖a - b‖² + 2 ‖b - c‖²` in `ℓ²(ℤ^D)`. -/
theorem nx_normL2Sq_sub_le {a b c : Fn D} (hab : MemL2 (a - b)) (hbc : MemL2 (b - c)) :
    normL2Sq (a - c) ≤ 2 * normL2Sq (a - b) + 2 * normL2Sq (b - c) := by
  have hle : ∀ m, ‖(a - c) m‖ ^ 2 ≤ 2 * ‖(a - b) m‖ ^ 2 + 2 * ‖(b - c) m‖ ^ 2 := fun m => by
    have h := norm_add_sq_le ((a - b) m) ((b - c) m)
    have e : (a - b) m + (b - c) m = (a - c) m := by simp only [Pi.sub_apply]; abel
    rwa [e] at h
  have hs := (hab.mul_left 2).add (hbc.mul_left 2)
  have hac := Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hle hs
  refine (Summable.tsum_le_tsum hle hac hs).trans_eq ?_
  rw [(hab.mul_left 2).tsum_add (hbc.mul_left 2), tsum_mul_left, tsum_mul_left]
  rfl

theorem nx_normL2Sq_nonneg (f : Fn D) : 0 ≤ normL2Sq f := tsum_nonneg fun _ => sq_nonneg _

/-- `‖Ŵ‖²₂` for `W ∈ H²`. -/
theorem nx_normL2Sq_le_H2 {W : Fn D} (hW : MemHs 2 W) : normL2Sq W ≤ normHsSq 2 W :=
  Summable.tsum_le_tsum (fun m => le_mul_of_one_le_left (sq_nonneg _)
    (by have := pow_nonneg (kSq_nonneg m) 2; linarith)) hW.memL2 hW

end

section

open Complex Filter Set Topology
open scoped ComplexConjugate

/-- `bilap` preserves reality. -/
theorem nx_isReal_bilap {f : Fn D} (hf : IsReal f) : IsReal (bilap f) := by
  intro m
  simp only [bilap, hf m, kSq_neg, map_mul, Complex.conj_ofReal]

end

section

open Complex Filter Set Topology
open scoped ComplexConjugate

/-- `‖a - b - c‖²₂ ≤ 3 (‖a‖²₂ + ‖b‖²₂ + ‖c‖²₂)` on `L²(Λ)`. -/
theorem nx_normL2Sq_three {a b c : Fn D} (ha : MemL2 a) (hb : MemL2 b) (hc : MemL2 c) :
    MemL2 (a - b - c) ∧ normL2Sq (a - b - c) ≤ 3 * (normL2Sq a + normL2Sq b + normL2Sq c) := by
  have h := nx_weighted_three (w := fun _ => (1 : ℝ)) (fun _ => zero_le_one)
    (ha.congr fun _ => (one_mul _).symm) (hb.congr fun _ => (one_mul _).symm)
    (hc.congr fun _ => (one_mul _).symm)
  simp only [one_mul] at h
  exact h

/-- `‖a - b - c‖²_{H^s} ≤ 3 (‖a‖²_{H^s} + ‖b‖²_{H^s} + ‖c‖²_{H^s})`. -/
theorem nx_normHsSq_three {s : ℕ} {a b c : Fn D} (ha : MemHs s a) (hb : MemHs s b)
    (hc : MemHs s c) :
    MemHs s (a - b - c) ∧
      normHsSq s (a - b - c) ≤ 3 * (normHsSq s a + normHsSq s b + normHsSq s c) :=
  nx_weighted_three (fun m => by have := pow_nonneg (kSq_nonneg m) s; linarith) ha hb hc

/-- `‖f‖²₂ ≤ ‖f‖²_{H¹}`. -/
theorem nx_normL2Sq_le_H1 {f : Fn D} (hf : MemHs 1 f) : normL2Sq f ≤ normHsSq 1 f :=
  Summable.tsum_le_tsum (fun m => le_mul_of_one_le_left (sq_nonneg _)
    (by have := kSq_nonneg m; simp only [pow_one]; linarith)) hf.memL2 hf

/-- `0 ≤ ‖f‖²_{H^s}`. -/
theorem nx_normHsSq_nonneg (s : ℕ) (f : Fn D) : 0 ≤ normHsSq s f :=
  tsum_nonneg fun m => mul_nonneg (by have := pow_nonneg (kSq_nonneg m) s; linarith)
    (sq_nonneg _)

end

section

open Filter Set Topology Complex
open scoped ComplexConjugate

theorem qb_memL2_add {f g : Fn D} (hf : MemL2 f) (hg : MemL2 g) : MemL2 (f + g) :=
  Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun m => norm_add_sq_le (f m) (g m))
    ((hf.mul_left 2).add (hg.mul_left 2))

theorem qb_memL2_sub {f g : Fn D} (hf : MemL2 f) (hg : MemL2 g) : MemL2 (f - g) :=
  Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun m => norm_sub_sq_le (f m) (g m))
    ((hf.mul_left 2).add (hg.mul_left 2))

theorem qb_memHs_zero {f : Fn D} (hf : MemL2 f) : MemHs 0 f ∧ normHsSq 0 f = 2 * normL2Sq f := by
  refine ⟨(hf.mul_left 2).congr fun m => by norm_num, ?_⟩
  rw [normHsSq, normL2Sq, ← tsum_mul_left]
  exact tsum_congr fun m => by norm_num

end

section

open Filter Set Topology

/-- `‖Δ²f‖²₂ ≤ ‖f‖²_{H⁴}`, with summability. -/
theorem vc_bilap_bound {f : Fn D} (hf : MemHs 4 f) :
    MemL2 (bilap f) ∧ normL2Sq (bilap f) ≤ normHsSq 4 f := by
  have hle : ∀ m, ‖bilap f m‖ ^ 2 ≤ (1 + kSq m ^ 4) * ‖f m‖ ^ 2 := fun m => by
    rw [bilap, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg (kSq_nonneg m) 2), mul_pow, ← pow_mul]
    norm_num
    nlinarith [sq_nonneg ‖f m‖]
  have hs := Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hle hf
  exact ⟨hs, Summable.tsum_le_tsum hle hs hf⟩

/-- `‖f‖²_{H⁰} = 2 ‖f‖²₂`. -/
theorem vc_normHsSq_zero (f : Fn D) : normHsSq 0 f = 2 * normL2Sq f := by
  rw [normHsSq, normL2Sq, ← tsum_mul_left]
  refine tsum_congr fun m => ?_
  norm_num

end

/-! ## The weighted `ℓ¹` norm is controlled by `H⁴` for `D ≤ 3` -/

/-- `∑_k (1 + |k|²)² / (1 + |k|⁸) < ∞` for `D ≤ 3`. -/
theorem ke_summable_weight (hD : D ≤ 3) :
    Summable fun m : Mom D => ((1 + kSq m) / √(1 + kSq m ^ 4)) ^ 2 := by
  have hDr : (D : ℝ) < 2 * 2 := by have : (D : ℝ) ≤ 3 := by exact_mod_cast hD
                                   linarith
  have hs := (summable_bracket_rpow_neg (D := D) hDr).mul_left 16
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun m => ?_) hs
  have hk := kSq_nonneg m
  have h1 : 0 < 1 + kSq m := bracket_pos m
  have h4 : 0 < 1 + kSq m ^ 4 := by positivity
  rw [div_pow, Real.sq_sqrt h4.le, Real.rpow_neg h1.le, Real.rpow_two, div_le_iff₀ h4]
  have hk2 : (1 + kSq m) ^ 2 * (1 + kSq m) ^ 2 ≤ 16 * (1 + kSq m ^ 4) := by
    nlinarith [sq_nonneg (kSq m - 1), sq_nonneg (kSq m ^ 2 - 1), sq_nonneg (kSq m),
      mul_nonneg hk (sq_nonneg (kSq m - 1)), pow_nonneg hk 3]
  have hinv : 16 * ((1 + kSq m) ^ 2)⁻¹ * (1 + kSq m ^ 4) * (1 + kSq m) ^ 2
      = 16 * (1 + kSq m ^ 4) := by field_simp
  have hpos : 0 < (1 + kSq m) ^ 2 := by positivity
  nlinarith

/-- For `D ≤ 3`: `(∑_k (1 + |k|²) |ρ̂(k)|)² ≤ C ‖ρ‖²_{H⁴}`. -/
theorem ke_l1_le_H4 (hD : D ≤ 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ : Fn D, MemHs 4 ρ →
      Summable (fun m => (1 + kSq m) * ‖ρ m‖) ∧
        (∑' m, (1 + kSq m) * ‖ρ m‖) ^ 2 ≤ C * normHsSq 4 ρ := by
  refine ⟨∑' m : Mom D, ((1 + kSq m) / √(1 + kSq m ^ 4)) ^ 2,
    tsum_nonneg fun _ => sq_nonneg _, fun ρ hρ => ?_⟩
  have hb : Summable fun m => (√(1 + kSq m ^ 4) * ‖ρ m‖) ^ 2 := by
    refine hρ.congr fun m => ?_
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hcs := ForMathlib.summable_mul_and_tsum_mul_sq_le
    (f := fun m => (1 + kSq m) / √(1 + kSq m ^ 4))
    (g := fun m => √(1 + kSq m ^ 4) * ‖ρ m‖) (fun m => by have := kSq_nonneg m; positivity)
    (fun m => by positivity) (ke_summable_weight hD) hb
  have e : ∀ m, (1 + kSq m) / √(1 + kSq m ^ 4) * (√(1 + kSq m ^ 4) * ‖ρ m‖)
      = (1 + kSq m) * ‖ρ m‖ := fun m => by
    have : 0 < √(1 + kSq m ^ 4) := Real.sqrt_pos.mpr (by positivity)
    field_simp
  simp only [e] at hcs
  refine ⟨hcs.1, hcs.2.trans_eq ?_⟩
  congr 1
  refine tsum_congr fun m => ?_
  rw [mul_pow, Real.sq_sqrt (by positivity)]

end DFT.Continuum.Torus.TDDFT
