/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.Bose.BoxCutoff

/-!
# Majorants for thermal perturbation series

## Main results

* `Major.mul` closes the comparison under products.
* `Major.remainder` gives a quadratic bound by passing finite differences
  through pointwise limits before taking the derivative.
-/

noncomputable section

namespace DFT.Continuum.Torus.Bose.Box

open ForMathlib QM.ManyBody.BoseMode Filter Topology Real

variable {D : ℕ} {β c g : ℝ}

/-- Start with monomials and their absolute coefficients. Close under addition
and pointwise limits on the real unit interval, tracking the majorant at one. -/
inductive Major : (ℂ → ℂ) → ℂ → Prop
  | mono (a : ℂ) (n : ℕ) : Major (fun z ↦ a * z ^ n) (‖a‖ : ℂ)
  | add {f g : ℂ → ℂ} {a b : ℂ} : Major f a → Major g b → Major (fun z ↦ f z + g z) (a + b)
  | lim {f : ℂ → ℂ} {a : ℂ} {F : ℕ → ℂ → ℂ} {A : ℕ → ℂ} :
      (∀ n, Major (F n) (A n)) →
      (∀ t : ℝ, 0 ≤ t → t ≤ 1 → Tendsto (fun n ↦ F n t) atTop (𝓝 (f t))) →
      Tendsto A atTop (𝓝 a) → Major f a

namespace Major

variable {f g : ℂ → ℂ} {a b : ℂ}

lemma const {c : ℝ} (hc : 0 ≤ c) : Major (fun _ ↦ (c : ℂ)) c := by
  simpa [Real.norm_eq_abs, abs_of_nonneg hc] using mono (c : ℂ) 0

lemma zero : Major (fun _ ↦ 0) 0 := by simpa using const (le_refl (0 : ℝ))

lemma sum {ι : Type*} (s : Finset ι) {F : ι → ℂ → ℂ} {A : ι → ℂ}
    (h : ∀ i, Major (F i) (A i)) : Major (fun z ↦ ∑ i ∈ s, F i z) (∑ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | @insert i s hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih

private lemma mul_mono (h : Major f a) (c : ℂ) (k : ℕ) :
    Major (fun z ↦ f z * (c * z ^ k)) (a * (‖c‖ : ℂ)) := by
  induction h with
  | mono x n =>
    simpa only [norm_mul, Complex.ofReal_mul, pow_add, mul_mul_mul_comm] using mono (x*c) (n+k)
  | add _ _ h₁ h₂ =>
    simp only [add_mul]
    exact h₁.add h₂
  | lim _ hv ha ih =>
    exact lim ih (fun t ht hu ↦ (hv t ht hu).mul_const _) (ha.mul_const _)

lemma mul (h : Major f a) (k : Major g b) : Major (fun z ↦ f z * g z) (a * b) := by
  induction k with
  | mono x n => exact mul_mono h x n
  | add _ _ h₁ h₂ =>
    simp only [mul_add]
    exact h₁.add h₂
  | lim _ hv ha ih =>
    exact lim ih (fun t ht hu ↦ (hv t ht hu).const_mul _) (ha.const_mul _)

def difference (t s : ℝ) (f : ℂ → ℂ) :=
  f t - f 0 - (t : ℂ) * ((s : ℂ)⁻¹ * (f s - f 0))

lemma difference_le (h : Major f a) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t)
    (ht : t ≤ 1) : ‖difference t s f‖ ≤ t ^ 2 * a.re := by
  have ht' := hs.trans_le hst
  induction h with
  | mono x n =>
    cases n with
    | zero =>
      simp only [difference, pow_zero, mul_one, sub_self, mul_zero, Complex.ofReal_re, norm_zero]
      positivity
    | succ n =>
      have he : difference t s (fun z ↦ x * z ^ (n + 1)) =
          x * ((t * (t ^ n - s ^ n) : ℝ) : ℂ) := by
        have hn : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
        simp only [difference, zero_pow (Nat.succ_ne_zero n), mul_zero, sub_zero, pow_succ]
        push_cast
        field_simp
      rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
        (mul_nonneg ht'.le (sub_nonneg.mpr (pow_le_pow_left₀ hs.le hst _))),
        Complex.ofReal_re, mul_comm (‖x‖)]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      cases n with
      | zero => simp only [pow_zero, sub_self, mul_zero]; positivity
      | succ k =>
        rw [sq]
        exact mul_le_mul_of_nonneg_left ((sub_le_self _ (by positivity)).trans
          (pow_le_of_le_one ht'.le ht (Nat.succ_ne_zero _))) ht'.le
  | @add u v _ _ _ _ h₁ h₂ =>
    have he : difference t s (fun z ↦ u z + v z) = difference t s u + difference t s v := by
      unfold difference
      ring
    rw [he, Complex.add_re, mul_add]
    exact (norm_add_le _ _).trans (add_le_add h₁ h₂)
  | lim _ hv ha ih =>
    refine le_of_tendsto_of_tendsto (b := atTop) ?_ ?_ (Eventually.of_forall ih)
    · exact (((hv t ht'.le ht).sub (by simpa using hv 0 le_rfl zero_le_one)).sub
        (((hv s hs.le (hst.trans ht)).sub (by simpa using hv 0 le_rfl zero_le_one)).const_mul
          (s : ℂ)⁻¹ |>.const_mul (t : ℂ))).norm
    · exact (Complex.continuous_re.continuousAt.tendsto.comp ha).const_mul _


theorem remainder (h : Major f a) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) {v : ℂ}
    (hv : HasDerivAt f v 0) : ‖f t - f 0 - (t : ℂ) * v‖ ≤ t ^ 2 * ‖a‖ := by
  rcases ht.eq_or_lt with he | ht
  · simp [← he]
  have hc : HasDerivAt f v ((0 : ℝ) : ℂ) := by simpa
  have hd : Tendsto (fun s : ℝ ↦ (s : ℂ)⁻¹ * (f s - f 0)) (𝓝[>] 0) (𝓝 v) := by
    simpa only [zero_add, Complex.ofReal_zero, Complex.real_smul, Complex.ofReal_inv] using
      hc.comp_ofReal.tendsto_slope_zero_right
  refine le_of_tendsto (((hd.const_mul (t : ℂ)).const_sub (f t - f 0)).norm) ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht)] with s hs hst
  exact (h.difference_le hs (le_of_lt hst) hu).trans
    (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (sq_nonneg _))

end Major


open Matrix
open scoped Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma major_pow {A : ℂ → Matrix ι ι ℂ} {B : Matrix ι ι ℂ}
    (h : ∀ i j, Major (fun z ↦ A z i j) (B i j)) (n : ℕ) (i j : ι) :
    Major (fun z ↦ (A z ^ n) i j) ((B ^ n) i j) := by
  induction n generalizing i j with
  | zero =>
    by_cases hij : i = j
    · simpa [hij] using Major.const (show (0 : ℝ) ≤ 1 by norm_num)
    · simpa [one_apply, hij] using Major.zero
  | succ n ih =>
    simp only [pow_succ, Matrix.mul_apply]
    exact Major.sum _ (fun k ↦ (ih i k).mul (h k j))

lemma exp_entry_limit (M : Matrix ι ι ℂ) (i j : ι) :
    Tendsto (fun n ↦ ∑ k ∈ Finset.range n,
      (((k.factorial : ℝ)⁻¹ : ℝ) : ℂ) * (M ^ k) i j) atTop (𝓝 (NormedSpace.exp M i j)) := by
  let L := (entryLinearMap ℂ ℂ i j).toContinuousLinearMap
  have hc := (NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) M).mapL L
  have hlim := hc.tendsto_sum_nat
  simp only [NormedSpace.expSeries_apply_eq, map_smul, smul_eq_mul] at hlim
  simp only [Complex.ofReal_inv, Complex.ofReal_natCast]
  exact hlim

lemma major_exp {A : ℂ → Matrix ι ι ℂ} {B : Matrix ι ι ℂ}
    (h : ∀ i j, Major (fun z ↦ A z i j) (B i j)) (i j : ι) :
    Major (fun z ↦ NormedSpace.exp (A z) i j) (NormedSpace.exp B i j) := by
  let term := fun (M : Matrix ι ι ℂ) (k : ℕ) ↦
    (((k.factorial : ℝ)⁻¹ : ℝ) : ℂ) * (M ^ k) i j
  refine Major.lim (A := fun n ↦ ∑ k ∈ Finset.range n, term B k)
    (F := fun n z ↦ ∑ k ∈ Finset.range n, term (A z) k) ?_ (fun t _ _ ↦ exp_entry_limit _ i j)
    (exp_entry_limit B i j)
  intro n
  exact Major.sum _ fun k ↦ (Major.const (show (0 : ℝ) ≤ (k.factorial : ℝ)⁻¹ by positivity)).mul
    (major_pow h k i j)

end DFT.Continuum.Torus.Bose.Box
