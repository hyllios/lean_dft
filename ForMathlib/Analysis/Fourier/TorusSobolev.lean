/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import ForMathlib.Analysis.Normed.NonnegSeries
import ForMathlib.Analysis.SpecialFunctions.Inequalities
import ForMathlib.Analysis.Normed.WeightedL2

/-!
# Sobolev spaces on the torus in Fourier coefficients

Functions on the periodic box `Λ = [0,1]^D` given by their Fourier coefficients `f̂(k)` on
`k = 2πm`, `m ∈ ℤ^D`, with `f(x) = ∑_k f̂(k) e^{ikx}`, and the Sobolev classes
`‖f‖²_{H^s} = ∑_k (1 + |k|^{2s}) |f̂(k)|²` (integer `s`). This is the one-body setting of the
momentum-space proof of Theorem 2.6 of arXiv:2611.22942 (`DFT/Continuum/Torus/TimeDependent/Density`).
The declarations retain the namespace `DFT.Continuum.Torus.TDDFT` until upstreamed.

All definitions and statements here are *pending approval* (repository rule `docs/AGENTS.md` §4).

## Main definitions

* `Mom`, `Fn`: momentum labels and coefficient functions; `kSq`, `kDot`: `|k|²`, `k · k'`.
* `MemHs`, `normHsSq`, `MemL2`, `normL2Sq`: Sobolev classes and norms.
* `ContHs`, `HasDerivHs`, `BddHs`: continuity, derivatives and boundedness of curves in `H^s`.
* `IsReal`, `pointValue`: real-valued functions, point values; `bilap`: `Δ²`.
* `reflEquiv`, `shearEquiv`, `diagEquiv`: the changes of summation variables of the continuity
  equation.

## Main results

* `peetre_split`: Peetre's inequality with the splitting (3.1) of arXiv:2611.22942;
  `summable_bracket_rpow_neg`: `∑_{m ∈ ℤ^D} ⟨m⟩^{-2σ} < ∞` for `2σ > D`.
* `summable_weighted_sub`, `summable_weighted_add`, `memHs_mono`, `MemHs.sub`, `MemHs.add`:
  weighted `ℓ²` and Sobolev classes.
* `hasDerivWithinAt_coeff`: an `H^s` derivative gives coefficientwise derivatives.
* `ContHs.bdd`: continuous curves on `[0,T]` are bounded.
-/

namespace DFT.Continuum.Torus.TDDFT

variable {D N : ℕ}

section Defs

open Complex Filter Set Topology
open scoped ComplexConjugate

/-! ## Momenta and coefficient functions -/

/-- Momentum labels `m ∈ ℤ^D`; the physical momentum is `k = 2πm`. -/
abbrev Mom (D : ℕ) := Fin D → ℤ

/-- One-body functions on the torus, as Fourier coefficients. -/
abbrev Fn (D : ℕ) := Mom D → ℂ

/-- `|k|²` for `k = 2πm`. -/
noncomputable def kSq (m : Mom D) : ℝ := (2 * Real.pi) ^ 2 * ∑ a, ((m a : ℤ) : ℝ) ^ 2

/-- `k · k'` for `k = 2πm`, `k' = 2πm'`. -/
noncomputable def kDot (m m' : Mom D) : ℝ := (2 * Real.pi) ^ 2 * ∑ a, ((m a : ℤ) : ℝ) * (m' a : ℝ)

/-! ## Sobolev classes -/

/-- `f ∈ H^s(Λ)`. -/
def MemHs (s : ℕ) (f : Fn D) : Prop := Summable fun m => (1 + kSq m ^ s) * ‖f m‖ ^ 2

/-- `‖f‖²_{H^s} = ∑_k (1 + |k|^{2s}) |f̂(k)|²`. -/
noncomputable def normHsSq (s : ℕ) (f : Fn D) : ℝ := ∑' m, (1 + kSq m ^ s) * ‖f m‖ ^ 2

/-- `f ∈ L²(Λ)`. -/
def MemL2 (f : Fn D) : Prop := Summable fun m => ‖f m‖ ^ 2

/-- `‖f‖²_{L²}`. -/
noncomputable def normL2Sq (f : Fn D) : ℝ := ∑' m, ‖f m‖ ^ 2

/-! ## Curves in Sobolev spaces -/

/-- `f ∈ C⁰([0,T]; H^s)`. -/
def ContHs (s : ℕ) (f : ℝ → Fn D) (T : ℝ) : Prop :=
  (∀ t ∈ Icc 0 T, MemHs s (f t)) ∧
    ∀ t ∈ Icc 0 T, Tendsto (fun t' => normHsSq s (f t' - f t)) (𝓝[Icc 0 T] t) (𝓝 0)

/-- `f' = ∂ₜf` on `[0,T]` in the `H^s` norm (one-sided at the endpoints), with `f'(t) ∈ H^s`.

Warning: this is meaningful only together with `f(t) ∈ H^s` (e.g. `ContHs s f T` or stronger).
`normHsSq` of a non-`H^s` difference is the junk value `0` (a divergent `tsum`), so for a curve
leaving `H^s` the limit can hold with a wrong `f'`. Every use in Theorem 2.6 (`InD`) has such a
companion hypothesis. -/
def HasDerivHs (s : ℕ) (f f' : ℝ → Fn D) (T : ℝ) : Prop :=
  (∀ t ∈ Icc 0 T, MemHs s (f' t)) ∧ ∀ t ∈ Icc 0 T,
    Tendsto (fun t' => normHsSq s ((t' - t)⁻¹ • (f t' - f t) - f' t)) (𝓝[Icc 0 T \ {t}] t) (𝓝 0)

/-! ## Real functions and point values -/

/-- `f` is real-valued: `conj f̂(k) = f̂(-k)`. -/
def IsReal (f : Fn D) : Prop := ∀ m, f (-m) = conj (f m)

/-- The point value `f(x) = ∑_k f̂(k) e^{ikx}`, `x ∈ ℝ^D`. -/
noncomputable def pointValue (f : Fn D) (x : Fin D → ℝ) : ℂ :=
  ∑' m, f m * exp (2 * Real.pi * I * ∑ a, ((m a : ℤ) : ℂ) * (x a : ℂ))

end Defs

/-! ## Momenta and Japanese brackets (Peetre, `∑ ⟨m⟩^{-2σ}`) -/

section Brackets

open scoped ComplexConjugate

theorem kSq_nonneg (x : Mom D) : 0 ≤ kSq x :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem bracket_pos (x : Mom D) : 0 < 1 + kSq x := by
  linarith [kSq_nonneg x]

theorem one_le_bracket (x : Mom D) : 1 ≤ 1 + kSq x := by
  linarith [kSq_nonneg x]

theorem kSq_neg (x : Mom D) : kSq (-x) = kSq x := by
  simp [kSq]

/-- `|k - k'|² ≤ 2|k|² + 2|k'|²`. -/
theorem kSq_sub_le (x y : Mom D) : kSq (x - y) ≤ 2 * kSq x + 2 * kSq y := by
  unfold kSq
  have h : ∑ a, (((x - y) a : ℤ) : ℝ) ^ 2
      ≤ 2 * ∑ a, ((x a : ℤ) : ℝ) ^ 2 + 2 * ∑ a, ((y a : ℤ) : ℝ) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    simp only [Pi.sub_apply, Int.cast_sub]
    nlinarith [sq_nonneg ((x a : ℝ) + y a)]
  have hπ : 0 ≤ (2 * Real.pi) ^ 2 := by positivity
  calc (2 * Real.pi) ^ 2 * ∑ a, (((x - y) a : ℤ) : ℝ) ^ 2
      ≤ (2 * Real.pi) ^ 2 * (2 * ∑ a, ((x a : ℤ) : ℝ) ^ 2 + 2 * ∑ a, ((y a : ℤ) : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left h hπ
    _ = _ := by ring

/-- One coordinate is controlled by the full `|k|²`. -/
theorem sq_le_kSq (x : Mom D) (a : Fin D) : ((x a : ℤ) : ℝ) ^ 2 ≤ kSq x := by
  have h1 : ((x a : ℤ) : ℝ) ^ 2 ≤ ∑ b, ((x b : ℤ) : ℝ) ^ 2 :=
    Finset.single_le_sum (f := fun b => ((x b : ℤ) : ℝ) ^ 2) (fun b _ => sq_nonneg _)
      (Finset.mem_univ a)
  have h2 : (1 : ℝ) ≤ (2 * Real.pi) ^ 2 := by nlinarith [Real.two_le_pi]
  have h3 : 0 ≤ ∑ b, ((x b : ℤ) : ℝ) ^ 2 := Finset.sum_nonneg fun b _ => sq_nonneg _
  unfold kSq
  nlinarith

/-- `|k + k'|² = |k|² + 2 k·k' + |k'|²`. -/
theorem kSq_add (x y : Mom D) : kSq (x + y) = kSq x + 2 * kDot x y + kSq y := by
  simp only [kSq, kDot, Finset.mul_sum, ← Finset.sum_add_distrib, Pi.add_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  push_cast; ring

/-- `|p + k|² - |p|² = k·p + k·(p + k)`. -/
theorem kSq_add_sub (p m : Mom D) : kSq (p + m) - kSq p = kDot m p + kDot m (p + m) := by
  simp only [kSq, kDot, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
    Pi.add_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  push_cast; ring

/-- Cauchy–Schwarz for `k·k'`. -/
theorem abs_kDot_le (x y : Mom D) : |kDot x y| ≤ √(kSq x) * √(kSq y) := by
  rw [← Real.sqrt_mul (kSq_nonneg x)]
  refine Real.abs_le_sqrt ?_
  unfold kDot kSq
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun a => ((x a : ℤ) : ℝ))
    (fun a => ((y a : ℤ) : ℝ))
  have hπ : 0 ≤ ((2 * Real.pi) ^ 2) ^ 2 := by positivity
  calc ((2 * Real.pi) ^ 2 * ∑ a, ((x a : ℤ) : ℝ) * (y a : ℝ)) ^ 2
      = ((2 * Real.pi) ^ 2) ^ 2 * (∑ a, ((x a : ℤ) : ℝ) * (y a : ℝ)) ^ 2 := by ring
    _ ≤ ((2 * Real.pi) ^ 2) ^ 2 * ((∑ a, ((x a : ℤ) : ℝ) ^ 2) * ∑ a, ((y a : ℤ) : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left h hπ
    _ = _ := by ring

/-- The triangle inequality for `|k| = √(kSq ·)`. -/
theorem sqrt_kSq_add_le (x y : Mom D) : √(kSq (x + y)) ≤ √(kSq x) + √(kSq y) := by
  have h1 := abs_kDot_le x y
  have hx := Real.sq_sqrt (kSq_nonneg x)
  have hy := Real.sq_sqrt (kSq_nonneg y)
  have hle : kSq (x + y) ≤ (√(kSq x) + √(kSq y)) ^ 2 := by
    rw [kSq_add]; nlinarith [le_abs_self (kDot x y)]
  calc √(kSq (x + y)) ≤ √((√(kSq x) + √(kSq y)) ^ 2) := Real.sqrt_le_sqrt hle
    _ = _ := Real.sqrt_sq (by positivity)

/-- Shifting particle `0` by `m` is adding `Pi.single 0 m`. -/
theorem update_zero_add [NeZero N] (pv : Fin N → Mom D) (m : Mom D) :
    Function.update pv 0 (pv 0 + m) = pv + Pi.single 0 m := by
  ext j : 1
  by_cases hj : j = 0
  · subst hj; simp
  · simp [Function.update_of_ne hj, Pi.single_eq_of_ne hj]

/-- `(x^{t/2})² = x^t`. -/
theorem rpow_half_sq {x : ℝ} (hx : 0 ≤ x) (t : ℝ) : (x ^ (t / 2)) ^ 2 = x ^ t := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  congr 1
  push_cast; ring

/-- Peetre's inequality combined with the splitting (3.1) of arXiv:2611.22942: for brackets
`x = ⟨P⟩²`, `y = ⟨P + k⟩²`, `z = ⟨k⟩² ≤ 2x + 2y` and `s ≤ s₁, s₂`, `σ = s₁ + s₂ - s`,
`z^{s/2} ≤ 2^s x^{s₁/2} y^{s₂/2} (x^{-σ/2} + y^{-σ/2})`. -/
theorem peetre_split {s s₁ s₂ σ x y z : ℝ} (hs : 0 ≤ s) (h₁ : s ≤ s₁) (h₂ : s ≤ s₂)
    (hσ : σ = s₁ + s₂ - s) (hx : 1 ≤ x) (hy : 1 ≤ y) (hz0 : 0 ≤ z) (hz : z ≤ 2 * x + 2 * y) :
    z ^ (s / 2) ≤ 2 ^ s * (x ^ (s₁ / 2) * y ^ (s₂ / 2)) * (x ^ (-σ / 2) + y ^ (-σ / 2)) := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hs2 : 0 ≤ s / 2 := by linarith
  have h4 : ∀ t, 1 ≤ t → z ≤ 4 * t → z ^ (s / 2) ≤ 2 ^ s * t ^ (s / 2) := by
    intro t ht hzt
    calc z ^ (s / 2) ≤ (4 * t) ^ (s / 2) := Real.rpow_le_rpow hz0 hzt hs2
      _ = 2 ^ s * t ^ (s / 2) := by
        rw [Real.mul_rpow (by norm_num) (by linarith)]
        congr 1
        rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
        ring_nf
  have hA : 0 ≤ 2 ^ s * (x ^ (s₁ / 2) * y ^ (s₂ / 2)) := by positivity
  have hxσ : 0 ≤ x ^ (-σ / 2) := Real.rpow_nonneg hx0.le _
  have hyσ : 0 ≤ y ^ (-σ / 2) := Real.rpow_nonneg hy0.le _
  rcases le_total x y with hxy | hxy
  · have key : y ^ (s / 2) ≤ x ^ (s₁ / 2) * y ^ (s₂ / 2) * x ^ (-σ / 2) := by
      have e1 : x ^ (s₁ / 2) * y ^ (s₂ / 2) * x ^ (-σ / 2)
          = x ^ ((s - s₂) / 2) * y ^ (s₂ / 2) := by
        rw [mul_right_comm, ← Real.rpow_add hx0]; congr 2; rw [hσ]; ring
      have e2 : y ^ (s / 2) = y ^ ((s - s₂) / 2) * y ^ (s₂ / 2) := by
        rw [← Real.rpow_add hy0]; congr 1; ring
      rw [e1, e2]
      gcongr ?_ * _
      exact Real.rpow_le_rpow_of_nonpos hx0 hxy (by linarith)
    calc z ^ (s / 2) ≤ 2 ^ s * y ^ (s / 2) := h4 y hy (by linarith)
      _ ≤ 2 ^ s * (x ^ (s₁ / 2) * y ^ (s₂ / 2) * x ^ (-σ / 2)) := by gcongr
      _ = 2 ^ s * (x ^ (s₁ / 2) * y ^ (s₂ / 2)) * x ^ (-σ / 2) := by ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right hyσ
  · have key : x ^ (s / 2) ≤ x ^ (s₁ / 2) * y ^ (s₂ / 2) * y ^ (-σ / 2) := by
      have e1 : x ^ (s₁ / 2) * y ^ (s₂ / 2) * y ^ (-σ / 2)
          = x ^ (s₁ / 2) * y ^ ((s - s₁) / 2) := by
        rw [mul_assoc, ← Real.rpow_add hy0]; congr 2; rw [hσ]; ring
      have e2 : x ^ (s / 2) = x ^ (s₁ / 2) * x ^ ((s - s₁) / 2) := by
        rw [← Real.rpow_add hx0]; congr 1; ring
      rw [e1, e2]
      gcongr _ * ?_
      exact Real.rpow_le_rpow_of_nonpos hy0 hxy (by linarith)
    calc z ^ (s / 2) ≤ 2 ^ s * x ^ (s / 2) := h4 x hx (by linarith)
      _ ≤ 2 ^ s * (x ^ (s₁ / 2) * y ^ (s₂ / 2) * y ^ (-σ / 2)) := by gcongr
      _ = 2 ^ s * (x ^ (s₁ / 2) * y ^ (s₂ / 2)) * y ^ (-σ / 2) := by ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_left hxσ

/-- `∑_{m ∈ ℤ^D} ⟨k⟩^{-2σ} < ∞` for `2σ > D`. -/
theorem summable_bracket_rpow_neg {σ : ℝ} (hσ : (D : ℝ) < 2 * σ) :
    Summable fun x : Mom D => (1 + kSq x) ^ (-σ) := by
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · exact Summable.of_finite
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  set τ := σ / D with hτ
  have h2τ : 1 < 2 * τ := by
    rw [hτ, mul_div_assoc', lt_div_iff₀ hDpos]; linarith
  have hg : Summable fun n : ℤ => (1 + (n : ℝ) ^ 2) ^ (-τ) := by
    refine Summable.of_norm_bounded_eventually (Real.summable_abs_int_rpow h2τ) ?_
    filter_upwards [(Set.finite_singleton (0 : ℤ)).compl_mem_cofinite] with n hn
    have hn' : (n : ℝ) ≠ 0 := by
      exact_mod_cast (Set.mem_compl_singleton_iff.mp hn)
    rw [Real.norm_of_nonneg (by positivity)]
    calc (1 + (n : ℝ) ^ 2) ^ (-τ) ≤ ((n : ℝ) ^ 2) ^ (-τ) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
      _ = |(n : ℝ)| ^ (-(2 * τ)) := by
          rw [← sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
          congr 1; push_cast; ring
  have hprod := ForMathlib.summable_prod_fin_pi (fun n => by positivity) hg D
  refine Summable.of_nonneg_of_le (fun x => (Real.rpow_nonneg (bracket_pos x).le _))
    (fun x => ?_) hprod
  rw [Real.finsetProd_rpow _ _ (fun a _ => by positivity)]
  have hP : 0 < ∏ a, (1 + ((x a : ℤ) : ℝ) ^ 2) := Finset.prod_pos fun a _ => by positivity
  have hle : ∏ a, (1 + ((x a : ℤ) : ℝ) ^ 2) ≤ (1 + kSq x) ^ D := by
    calc ∏ a, (1 + ((x a : ℤ) : ℝ) ^ 2) ≤ ∏ _a : Fin D, (1 + kSq x) :=
          Finset.prod_le_prod₀ (fun a _ => by positivity)
            (fun a _ => by gcongr; exact sq_le_kSq x a)
      _ = (1 + kSq x) ^ D := by simp
  calc (1 + kSq x) ^ (-σ) = ((1 + kSq x) ^ D) ^ (-τ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (bracket_pos x).le]
        congr 1; rw [hτ]; field_simp
    _ ≤ _ := Real.rpow_le_rpow_of_nonpos hP hle (by linarith)

end Brackets

/-! ## Weighted `ℓ²`, Sobolev classes and curves -/

section Weighted

open Complex Filter Set Topology
open scoped ComplexConjugate

/-- `Δ²` in momentum space: `|k|⁴ f̂(k)`. -/
noncomputable def bilap (f : Fn D) : Fn D := fun m => ((kSq m ^ 2 : ℝ) : ℂ) * f m

/-- `f` is bounded in `H^s` on `[0,T]` (`f ∈ L^∞([0,T]; H^s)`, pointwise in time). -/
def BddHs (s : ℕ) (f : ℝ → Fn D) (T : ℝ) : Prop :=
  ∃ B : ℝ, ∀ t ∈ Icc 0 T, MemHs s (f t) ∧ normHsSq s (f t) ≤ B

theorem one_le_weight (s : ℕ) (m : Mom D) : 1 ≤ 1 + kSq m ^ s := by
  have := pow_nonneg (kSq_nonneg m) s; linarith

/-- The weighted `ℓ²` norm of `a` is at most `2‖b‖² + 2‖a - b‖²`. -/
theorem tsum_weighted_le {ι : Type*} {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {a b : ι → ℂ}
    (ha : Summable fun i => w i * ‖a i‖ ^ 2) (hb : Summable fun i => w i * ‖b i‖ ^ 2)
    (hab : Summable fun i => w i * ‖(a - b) i‖ ^ 2) :
    ∑' i, w i * ‖a i‖ ^ 2
      ≤ 2 * ∑' i, w i * ‖b i‖ ^ 2 + 2 * ∑' i, w i * ‖(a - b) i‖ ^ 2 := by
  calc ∑' i, w i * ‖a i‖ ^ 2
      ≤ ∑' i, (2 * (w i * ‖b i‖ ^ 2) + 2 * (w i * ‖(a - b) i‖ ^ 2)) := by
        refine Summable.tsum_le_tsum (fun i => ?_) ha ((hb.mul_left 2).add (hab.mul_left 2))
        have h := norm_add_sq_le (b i) ((a - b) i)
        have hsplit : b i + (a - b) i = a i := by simp
        rw [hsplit] at h
        have := hw i
        nlinarith
    _ = _ := by
        rw [(hb.mul_left 2).tsum_add (hab.mul_left 2), tsum_mul_left, tsum_mul_left]

/-- A curve that is continuous for a weighted `ℓ²` norm on `[0,T]` is bounded there. -/
theorem bdd_of_tendsto_weighted {ι : Type*} {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {f : ℝ → ι → ℂ}
    {T : ℝ} (hmem : ∀ t ∈ Icc 0 T, Summable fun i => w i * ‖f t i‖ ^ 2)
    (hcont : ∀ t ∈ Icc 0 T,
      Tendsto (fun t' => ∑' i, w i * ‖(f t' - f t) i‖ ^ 2) (𝓝[Icc 0 T] t) (𝓝 0)) :
    ∃ B : ℝ, ∀ t ∈ Icc 0 T, ∑' i, w i * ‖f t i‖ ^ 2 ≤ B := by
  have key := (isCompact_Icc (a := (0 : ℝ)) (b := T)).induction_on
    (p := fun S => ∃ B : ℝ, ∀ t ∈ S ∩ Icc 0 T, ∑' i, w i * ‖f t i‖ ^ 2 ≤ B)
    ⟨0, by simp⟩
    (fun S S' hSS' ⟨B, hB⟩ => ⟨B, fun t ht => hB t ⟨hSS' ht.1, ht.2⟩⟩)
    (fun S S' ⟨B, hB⟩ ⟨B', hB'⟩ => ⟨max B B', fun t ht => by
      rcases ht.1 with h | h
      · exact (hB t ⟨h, ht.2⟩).trans (le_max_left _ _)
      · exact (hB' t ⟨h, ht.2⟩).trans (le_max_right _ _)⟩)
    (fun t₀ ht₀ => ⟨{t | ∑' i, w i * ‖(f t - f t₀) i‖ ^ 2 ≤ 1},
      (hcont t₀ ht₀).eventually (eventually_le_nhds one_pos),
      ⟨2 * ∑' i, w i * ‖f t₀ i‖ ^ 2 + 2 * 1, fun t ht => by
        have h := tsum_weighted_le hw (hmem t ht.2) (hmem t₀ ht₀)
          (summable_weighted_sub hw (hmem t ht.2) (hmem t₀ ht₀))
        have h1 : ∑' i, w i * ‖(f t - f t₀) i‖ ^ 2 ≤ 1 := ht.1
        linarith⟩⟩)
  obtain ⟨B, hB⟩ := key
  exact ⟨B, fun t ht => hB t ⟨ht, ht⟩⟩

theorem memHs_mono {s s' : ℕ} (h : s ≤ s') {f : Fn D} (hf : MemHs s' f) : MemHs s f := by
  refine Summable.of_nonneg_of_le
    (fun m => mul_nonneg (by linarith [one_le_weight s m]) (sq_nonneg _)) (fun m => ?_)
    (hf.mul_left 2)
  have hx := kSq_nonneg m
  have hpow : kSq m ^ s ≤ 1 + kSq m ^ s' := by
    rcases le_total (kSq m) 1 with h1 | h1
    · have := pow_le_one₀ (n := s) hx h1
      have := pow_nonneg hx s'
      linarith
    · have := pow_le_pow_right₀ h1 h
      linarith
  have := sq_nonneg ‖f m‖
  have := pow_nonneg hx s'
  nlinarith

theorem MemHs.sub {s : ℕ} {f g : Fn D} (hf : MemHs s f) (hg : MemHs s g) : MemHs s (f - g) :=
  summable_weighted_sub (w := fun m => 1 + kSq m ^ s)
    (fun m => by linarith [one_le_weight s m]) hf hg

theorem MemHs.add {s : ℕ} {f g : Fn D} (hf : MemHs s f) (hg : MemHs s g) : MemHs s (f + g) :=
  summable_weighted_add (w := fun m => 1 + kSq m ^ s)
    (fun m => by linarith [one_le_weight s m]) hf hg

theorem MemHs.neg {s : ℕ} {f : Fn D} (hf : MemHs s f) : MemHs s (-f) := by
  simpa [MemHs] using hf

theorem MemHs.smul {s : ℕ} {f : Fn D} (c : ℝ) (hf : MemHs s f) : MemHs s (c • f) := by
  refine (hf.mul_left (c ^ 2)).congr (fun m => ?_)
  simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- `H^s` functions are square summable. -/
theorem MemHs.summable_sq {s : ℕ} {f : Fn D} (hf : MemHs s f) : Summable fun m => ‖f m‖ ^ 2 :=
  Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
    (fun m => le_mul_of_one_le_left (sq_nonneg _) (one_le_weight s m)) hf

/-- One Fourier coefficient is controlled by the `H^s` norm. -/
theorem norm_sq_le_normHsSq {s : ℕ} {f : Fn D} (hf : MemHs s f) (m : Mom D) :
    ‖f m‖ ^ 2 ≤ normHsSq s f :=
  calc ‖f m‖ ^ 2 ≤ (1 + kSq m ^ s) * ‖f m‖ ^ 2 :=
        le_mul_of_one_le_left (sq_nonneg _) (one_le_weight s m)
    _ ≤ normHsSq s f :=
        hf.le_tsum m (fun n _ => mul_nonneg (by linarith [one_le_weight s n]) (sq_nonneg _))

/-- Convergence in `H^s` gives convergence of every Fourier coefficient. -/
theorem tendsto_coeff {s : ℕ} {l : Filter ℝ} {g : ℝ → Fn D} {g₀ : Fn D}
    (hmem : ∀ᶠ t in l, MemHs s (g t - g₀))
    (h : Tendsto (fun t => normHsSq s (g t - g₀)) l (𝓝 0)) (m : Mom D) :
    Tendsto (fun t => g t m) l (𝓝 (g₀ m)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hs : Tendsto (fun t => Real.sqrt (normHsSq s (g t - g₀))) l (𝓝 0) := by
    simpa using h.sqrt
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hs
  filter_upwards [hmem] with t ht
  exact (le_abs_self _).trans (Real.abs_le_sqrt (norm_sq_le_normHsSq ht m))

/-- An `H^s` derivative gives the derivative of every Fourier coefficient. -/
theorem hasDerivWithinAt_coeff {s : ℕ} {f f' : ℝ → Fn D} {T : ℝ} (hd : HasDerivHs s f f' T)
    (hf : ∀ t ∈ Icc 0 T, MemHs s (f t)) (m : Mom D) :
    ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun u => f u m) (f' t m) (Icc 0 T) t := by
  intro t ht
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hmem : ∀ᶠ t' in 𝓝[Icc 0 T \ {t}] t, MemHs s ((t' - t)⁻¹ • (f t' - f t) - f' t) := by
    filter_upwards [self_mem_nhdsWithin] with t' ht'
    exact (((hf t' ht'.1).sub (hf t ht)).smul _).sub (hd.1 t ht)
  have := tendsto_coeff (g := fun t' => (t' - t)⁻¹ • (f t' - f t)) (g₀ := f' t) hmem (hd.2 t ht) m
  refine this.congr (fun t' => ?_)
  simp [slope_def_module]

/-- A continuous curve in `H^s` on `[0,T]` is bounded. -/
theorem ContHs.bdd {s : ℕ} {f : ℝ → Fn D} {T : ℝ} (hf : ContHs s f T) : BddHs s f T := by
  obtain ⟨B, hB⟩ := bdd_of_tendsto_weighted (w := fun m => 1 + kSq m ^ s)
    (fun m => by linarith [one_le_weight s m]) hf.1 hf.2
  exact ⟨B, fun t ht => ⟨hf.1 t ht, hB t ht⟩⟩

theorem IsReal.sub {f g : Fn D} (hf : IsReal f) (hg : IsReal g) : IsReal (f - g) := by
  intro m
  simp only [Pi.sub_apply, hf m, hg m, map_sub]

theorem IsReal.neg {f : Fn D} (hf : IsReal f) : IsReal (-f) := by
  intro m
  simp only [Pi.neg_apply, hf m, map_neg]

end Weighted

/-! ## Changes of summation variables -/

section Equivs

open Complex Filter Set Topology
open scoped ComplexConjugate

/-- Weighted AM–GM: `xz ≤ ω x² + z²/ω` for `ω > 0`, `x, z ≥ 0`. -/
theorem mul_le_weighted {ω x z : ℝ} (hω : 0 < ω) (hx : 0 ≤ x) (hz : 0 ≤ z) :
    x * z ≤ ω * x ^ 2 + z ^ 2 / ω := by
  rw [← sub_nonneg]
  have : ω * x ^ 2 + z ^ 2 / ω - x * z = ((ω * x - z) ^ 2 + ω * x * z) / ω := by
    field_simp; ring
  rw [this]
  positivity

/-- `(p⃗, q) ↦ (p⃗ - L q, -q)`: an involution of `(ℤ^D)^N × ℤ^D` for odd `L`. -/
@[simps]
def reflEquiv (L : Mom D → (Fin N → Mom D)) (hLneg : ∀ q, L (-q) = -L q) :
    ((Fin N → Mom D) × Mom D) ≃ ((Fin N → Mom D) × Mom D) where
  toFun x := (x.1 - L x.2, -x.2)
  invFun x := (x.1 - L x.2, -x.2)
  left_inv x := by simp [hLneg]
  right_inv x := by simp [hLneg]

/-- `(p⃗, q) ↦ (p⃗ - L q, q)`. -/
@[simps]
def shearEquiv (L : Mom D → (Fin N → Mom D)) :
    ((Fin N → Mom D) × Mom D) ≃ ((Fin N → Mom D) × Mom D) where
  toFun x := (x.1 - L x.2, x.2)
  invFun x := (x.1 + L x.2, x.2)
  left_inv x := by simp
  right_inv x := by simp

/-- `(p⃗, q) ↦ (p⃗, p_j - q)`: an involution. -/
@[simps]
def diagEquiv (j : Fin N) : ((Fin N → Mom D) × Mom D) ≃ ((Fin N → Mom D) × Mom D) where
  toFun x := (x.1, x.1 j - x.2)
  invFun x := (x.1, x.1 j - x.2)
  left_inv x := by simp
  right_inv x := by simp

/-- `Ψ̂(p⃗ - q e_j)`, as a translate. -/
theorem update_sub_eq (pv : Fin N → Mom D) (j : Fin N) (q : Mom D) :
    Function.update pv j (pv j - q) = pv - Pi.single j q := by
  ext i : 1
  by_cases hi : i = j
  · subst hi; simp
  · simp [Function.update_of_ne hi, Pi.single_eq_of_ne hi]

/-- `Ψ̂(p⃗ - q e_j + q e_k)`, as a translate. -/
theorem update_update_eq (pv : Fin N → Mom D) {j k : Fin N} (hjk : j ≠ k) (q : Mom D) :
    Function.update (Function.update pv j (pv j - q)) k (pv k + q)
      = pv - (Pi.single j q - Pi.single k q) := by
  ext i : 1
  by_cases hik : i = k
  · subst hik; simp [Pi.single_eq_of_ne hjk.symm]
  · by_cases hij : i = j
    · subst hij; simp [Function.update_of_ne hik, Pi.single_eq_of_ne hik]
    · simp [Function.update_of_ne hik, Function.update_of_ne hij, Pi.single_eq_of_ne hik,
        Pi.single_eq_of_ne hij]

end Equivs

end DFT.Continuum.Torus.TDDFT
