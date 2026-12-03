/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import ForMathlib.Analysis.Fourier.TorusSobolev
import ForMathlib.Analysis.SpecialFunctions.Inequalities
import ForMathlib.Analysis.Normed.WeightedL2
import Mathlib.Algebra.BigOperators.Fin

/-!
# Momentum labels on the torus: `kSq`, `kDot` and relabellings of `(ℤ^D)^N`

Algebra of the momentum functions `kSq`, `kDot` of `TorusSobolev.lean`, and combinatorics of
`N`-tuples of momenta (`Fin N → ℤ^D`): relabellings by permutations, shifts `p⃗ - q e_j` and their
injectivity, sums over slices. Used in the momentum-space proof of Theorem 2.6 of
arXiv:2611.22942 (`DFT/Continuum/Torus/TimeDependent/Density`).
The declarations retain the namespace `DFT.Continuum.Torus.TDDFT` until upstreamed.

## Main definitions and results

* `fbPermEquiv`: relabelling of `N`-tuples by a permutation; `ne_update_swap`, `ne_comp_swap_*`.
* `nx_update_injective`, `nx_update2_injective`, `nx_P_inj`, `nx_T_inj`, `nx_shift_injective`:
  shifts of one or two particles are injective.
* `ne_slice_summable`, `rg_prod_of_rows`: summability over slices and products.
* `kSq_add_le`, `ne_kSq_sub_diff_le`, `nx_abs_kSq_sub_le`, `nx_abs_w_le`: bounds on `|k|²`, `k·k'`.
-/

namespace DFT.Continuum.Torus.TDDFT

variable {D N : ℕ}

section

open scoped ComplexConjugate

/-- The Cauchy–Schwarz weight of `K_h V`:
`(k·q)² / (⟨k - q⟩⁴ ⟨q⟩⁴) ≤ 3 ⟨k - q⟩⁻⁴ + ⟨q⟩⁻⁴`. -/
theorem du_kDot_sq_div_le (n q : Mom D) :
    kDot n q ^ 2 / ((1 + kSq (n - q)) ^ 2 * (1 + kSq q) ^ 2)
      ≤ 3 * ((1 + kSq (n - q)) ^ 2)⁻¹ + ((1 + kSq q) ^ 2)⁻¹ := by
  have h1 : kDot n q ^ 2 ≤ kSq n * kSq q := by
    have := pow_le_pow_left₀ (abs_nonneg _) (abs_kDot_le n q) 2
    rwa [sq_abs, mul_pow, Real.sq_sqrt (kSq_nonneg _), Real.sq_sqrt (kSq_nonneg _)] at this
  have h2 : kSq n ≤ 2 * kSq (n - q) + 2 * kSq q := by
    have := kSq_sub_le (n - q) (-q)
    rwa [sub_neg_eq_add, sub_add_cancel, kSq_neg] at this
  have ha := kSq_nonneg (n - q)
  have hb := kSq_nonneg q
  set a := kSq (n - q)
  set b := kSq q
  have hA : 0 < (1 + a) ^ 2 := by positivity
  have hB : 0 < (1 + b) ^ 2 := by positivity
  rw [div_le_iff₀ (mul_pos hA hB)]
  have e : (3 * ((1 + a) ^ 2)⁻¹ + ((1 + b) ^ 2)⁻¹) * ((1 + a) ^ 2 * (1 + b) ^ 2)
      = 3 * (1 + b) ^ 2 + (1 + a) ^ 2 := by
    field_simp
  rw [e]
  have h3 : kSq n * b ≤ (2 * a + 2 * b) * b := mul_le_mul_of_nonneg_right h2 hb
  nlinarith [sq_nonneg (a - b), mul_nonneg ha hb]

end

section

open Complex Filter Set Topology
open scoped ComplexConjugate

/-- Relabelling the particles, `p⃗ ↦ p⃗ ∘ σ`. -/
def fbPermEquiv (σ : Equiv.Perm (Fin N)) : (Fin N → Mom D) ≃ (Fin N → Mom D) where
  toFun p := p ∘ σ
  invFun p := p ∘ σ.symm
  left_inv p := by funext i; simp
  right_inv p := by funext i; simp

/-- The constant in `g(p⃗)² ≤ C (1 + |p⃗|⁴)`. -/
noncomputable def fbConst (m : Mom D) : ℝ := 18 + 8 * kSq m ^ 2

theorem fbConst_nonneg (m : Mom D) : 0 ≤ fbConst m := by
  unfold fbConst; positivity

theorem fb_kDot_sub (a b m : Mom D) : kDot a m - kDot b m = kDot m (a - b) := by
  simp only [kDot, ← mul_sub, ← Finset.sum_sub_distrib, Pi.sub_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast; ring

theorem fb_kDot_add_self (a m : Mom D) : kDot m (a + m) = kDot m a + kSq m := by
  simp only [kDot, kSq, ← mul_add, ← Finset.sum_add_distrib, Pi.add_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast; ring

end

section

open Complex Filter Set Topology
open scoped ComplexConjugate

theorem ne_kDot_self (x : Mom D) : kDot x x = kSq x := by
  simp [kDot, kSq, sq]

end

section

open Complex Filter Set Topology
open scoped ComplexConjugate

theorem ne_kDot_comm (m q : Mom D) : kDot m q = kDot q m := by
  unfold kDot
  congr 1
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

end

section

open Complex Filter Set Topology
open scoped ComplexConjugate

/-- `|k·p + k·(p + k)| ≤ |k| (|p| + |p + k|)`. -/
theorem nx_abs_w_le (m p : Mom D) :
    |kDot m p + kDot m (p + m)| ≤ √(kSq m) * (√(kSq p) + √(kSq (p + m))) := by
  have h1 := abs_kDot_le m p
  have h2 := abs_kDot_le m (p + m)
  rw [mul_add]
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

end

section

open Complex Filter Set Topology
open scoped ComplexConjugate

theorem nx_shift_injective {j k : Fin N} (hjk : j ≠ k) (l : Fin N) (p : Fin N → Mom D) :
    Function.Injective fun x : Mom D × Mom D =>
      p - (Pi.single j x.1 - Pi.single k x.1) - Pi.single l x.2 := by
  intro x y h
  have hk := congrFun h k
  have hj := congrFun h j
  have hl := congrFun h l
  simp only [Pi.sub_apply] at hk hj hl
  by_cases hlk : l = k
  · subst hlk
    have h1 : x.1 = y.1 := by
      simpa [Pi.single_eq_of_ne hjk, Pi.single_eq_of_ne (Ne.symm hjk)] using hj
    have h2 : x.2 = y.2 := by
      simp [Pi.single_eq_of_ne (Ne.symm hjk), h1] at hl; exact hl
    exact Prod.ext h1 h2
  · have h1 : x.1 = y.1 := by
      simpa [Pi.single_eq_of_ne (Ne.symm hjk), Pi.single_eq_of_ne (Ne.symm hlk)] using hk
    have h2 : x.2 = y.2 := by
      by_cases hlj : l = j
      · subst hlj
        simp [Pi.single_eq_of_ne hjk, h1] at hl; exact hl
      · simp [Pi.single_eq_of_ne hlj, Pi.single_eq_of_ne hlk] at hl; exact hl
    exact Prod.ext h1 h2

theorem nx_T_inj (l : Fin N) (p : Fin N → Mom D) :
    Function.Injective fun r : Mom D => p - Pi.single l r := by
  intro r r' h
  have := congrFun h l
  simpa using this

theorem nx_P_inj {j k : Fin N} (hjk : j ≠ k) (p : Fin N → Mom D) :
    Function.Injective fun q : Mom D => p - (Pi.single j q - Pi.single k q) := by
  intro q q' h
  have := congrFun h j
  simpa [Pi.single_eq_of_ne hjk] using this

end

section

open Complex Filter Set Topology
open scoped ComplexConjugate

theorem nx_abs_kSq_sub_le (a q : Mom D) :
    |kSq a - kSq (a - q)| ≤ kSq q + 2 * (√(kSq q) * √(kSq (a - q))) := by
  have h := kSq_add (a - q) q
  rw [sub_add_cancel] at h
  rw [h]
  have hd := abs_kDot_le (a - q) q
  have : kSq (a - q) + 2 * kDot (a - q) q + kSq q - kSq (a - q) = 2 * kDot (a - q) q + kSq q := by
    ring
  rw [this]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_two, abs_of_nonneg (kSq_nonneg q)]
  nlinarith [Real.sqrt_nonneg (kSq q), Real.sqrt_nonneg (kSq (a - q))]

end

section

open Complex Filter Set Topology Metric
open scoped ComplexConjugate

theorem nx_update2_injective (p : Fin N → Mom D) {j k : Fin N} (hjk : j < k) :
    Function.Injective fun q : Mom D =>
      Function.update (Function.update p j (p j - q)) k (p k + q) := by
  intro q₁ q₂ h
  have := congrFun h j
  simpa [Function.update_of_ne (ne_of_lt hjk)] using this

end

section

open Complex Filter Set Topology
open scoped ComplexConjugate

theorem nx_kDot_neg_left (m x : Mom D) : kDot (-m) x = -kDot m x := by
  simp [kDot, Finset.sum_neg_distrib]

end

section

open Complex Filter Set Topology
open scoped ComplexConjugate

variable {S : Finset (Fin N → Mom D)} in
/-- Sums over `S` are sums over the subtype. -/
theorem nx_sum_subtype (f : (Fin N → Mom D) → ℂ) :
    ∑ i : S, f i.1 = ∑ p ∈ S, f p :=
  Finset.sum_coe_sort S f

theorem nx_update_injective (p : Fin N → Mom D) (j : Fin N) :
    Function.Injective fun q : Mom D => Function.update p j (p j - q) := by
  intro q₁ q₂ h
  have := congrFun h j
  simpa using this

end

section

/-- `|k + k'|² ≤ 2|k|² + 2|k'|²`. -/
theorem kSq_add_le (x y : Mom D) : kSq (x + y) ≤ 2 * kSq x + 2 * kSq y := by
  have := kSq_sub_le x (-y)
  rwa [sub_neg_eq_add, kSq_neg] at this

end

section

open Complex Filter Set Topology
open scoped ComplexConjugate

theorem ne_kDot_neg (x q : Mom D) : kDot x (-q) = -kDot x q := by
  simp [kDot, Finset.sum_neg_distrib]

end

section

open Complex Filter Set Topology
open scoped ComplexConjugate

/-- `||p - q|² - |p|²| ≤ |q|² + 2 |p| |q|`. -/
theorem ne_kSq_sub_diff_le (x q : Mom D) :
    |kSq (x - q) - kSq x| ≤ kSq q + 2 * (√(kSq x) * √(kSq q)) := by
  have h := kSq_add x (-q)
  rw [← sub_eq_add_neg, kSq_neg, ne_kDot_neg] at h
  rw [h]
  have hk := abs_kDot_le x q
  have hq := kSq_nonneg q
  rw [show kSq x + 2 * -kDot x q + kSq q - kSq x = kSq q - 2 * kDot x q by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg hq, abs_mul, abs_two]
  linarith

end

section

open Complex Filter Set Topology
open scoped ComplexConjugate

variable [NeZero N]

/-- Relabelling `0 ↔ j` moves an update of particle `0` to an update of particle `j`. -/
theorem ne_update_swap (p : Fin N → Mom D) (j : Fin N) (x : Mom D) :
    Function.update p 0 x ∘ Equiv.swap (0 : Fin N) j
      = Function.update (p ∘ Equiv.swap (0 : Fin N) j) j x := by
  rw [Function.update_comp_equiv]
  simp [Equiv.symm_swap, Equiv.swap_apply_left]

theorem ne_comp_swap_apply (p : Fin N → Mom D) (j : Fin N) :
    (p ∘ Equiv.swap (0 : Fin N) j) j = p 0 := by
  simp [Equiv.swap_apply_right]

theorem ne_comp_swap_apply_zero (p : Fin N → Mom D) (j : Fin N) :
    (p ∘ Equiv.swap (0 : Fin N) j) 0 = p j := by
  simp [Equiv.swap_apply_left]

theorem ne_comp_swap_swap (p : Fin N → Mom D) (j : Fin N) :
    (p ∘ Equiv.swap (0 : Fin N) j) ∘ Equiv.swap (0 : Fin N) j = p := by
  funext i
  simp [Equiv.swap_apply_self]

end

section

open Complex Filter Set Topology
open scoped ComplexConjugate

theorem ne_fbPermEquiv_apply (σ : Equiv.Perm (Fin N)) (p : Fin N → Mom D) :
    fbPermEquiv (D := D) σ p = p ∘ σ := rfl

/-- Slices `q ↦ f(q) b(p⃗ - q e_j)` are summable for `f, b ∈ ℓ²`. -/
theorem ne_slice_summable {f : Mom D → ℝ} {b : (Fin N → Mom D) → ℝ} (hf0 : ∀ q, 0 ≤ f q)
    (hb0 : ∀ p, 0 ≤ b p) (hf : Summable fun q => f q ^ 2) (hb : Summable fun p => b p ^ 2)
    (j : Fin N) (p : Fin N → Mom D) :
    Summable fun q => f q * b (Function.update p j (p j - q)) := by
  have hinj : Function.Injective fun q : Mom D => Function.update p j (p j - q) := by
    intro q₁ q₂ h
    have := congrFun h j
    simpa using this
  exact (ForMathlib.summable_mul_and_tsum_mul_sq_le hf0 (fun _ => hb0 _) hf
    (hb.comp_injective hinj)).1

end

section

open Filter Set Topology Complex
open scoped ComplexConjugate

/-- `k·x - k·(x - q) = k·q`. -/
theorem qb_kDot_sub (m x q : Mom D) : kDot m x - kDot m (x - q) = kDot m q := by
  unfold kDot
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Pi.sub_apply, Int.cast_sub]
  ring

end

section

open Complex Filter Set Topology
open scoped ComplexConjugate

/-- Nonnegative double sums over `(p⃗, q)` from the row sums `∑_q`. -/
theorem rg_prod_of_rows {G : (Fin N → Mom D) × Mom D → ℝ} (hG0 : ∀ x, 0 ≤ G x)
    (hrow : ∀ p, Summable fun q => G (p, q)) (hS : Summable fun p => ∑' q, G (p, q)) :
    Summable G ∧ ∑' x, G x = ∑' p, ∑' q, G (p, q) := by
  have hG : Summable G := (summable_prod_of_nonneg hG0).mpr ⟨hrow, hS⟩
  exact ⟨hG, hG.tsum_prod⟩

/-- `(1 + |q|²)² |Ŵ|² ≤ 2 (1 + |q|⁴) |Ŵ|²`. -/
theorem rg_sq_bracket_le (q : Mom D) : (1 + kSq q) ^ 2 ≤ 2 * (1 + kSq q ^ 2) := by
  nlinarith [sq_nonneg (kSq q - 1)]

end

section

open Complex Filter Set Topology
open scoped ComplexConjugate

theorem nx_one_add_sq_le (q : Mom D) : (1 + kSq q) ^ (2 : ℝ) ≤ 2 * (1 + kSq q ^ 2) := by
  rw [Real.rpow_two]; exact rg_sq_bracket_le q

end

section

open Set

/-- `√` of a sum bound: `|√|a|² - √|b|²| ≤ √|a - b|²`. -/
theorem rg_abs_sqrt_kSq_sub (a b : Mom D) : |√(kSq a) - √(kSq b)| ≤ √(kSq (a - b)) := by
  rw [abs_le]
  constructor
  · have := sqrt_kSq_add_le (b - a) a
    rw [sub_add_cancel, ← kSq_neg (b - a), neg_sub] at this
    linarith
  · have := sqrt_kSq_add_le (a - b) b
    rw [sub_add_cancel] at this
    linarith

end

section

open Filter Set Topology Complex
open scoped ComplexConjugate

/-- `∑ₓ update f i b x = ∑ₓ f x + (b - f i)`. -/
theorem von_sum_update (f : Fin N → Mom D) (i : Fin N) (b : Mom D) :
    ∑ x, Function.update f i b x = ∑ x, f x + (b - f i) := by
  rw [Finset.sum_update_of_mem (Finset.mem_univ i), ← Finset.add_sum_erase Finset.univ f
    (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase]
  abel

end

end DFT.Continuum.Torus.TDDFT
