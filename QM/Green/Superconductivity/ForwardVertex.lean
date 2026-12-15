/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Green.Superconductivity.Migdal

/-!
# Failure of suppression at zero momentum transfer within one band

Use the same energy mesh and the external fermionic labels 0 and -1.
The difference of the two electronic frequencies is a single bosonic
frequency. The same momentum flows through both electronic lines.

## Main results

* `forward_term` reduces the product of the electronic lines to a divided difference.
* `forward_cutoffs` removes both finite cutoffs.
* `forward_limit` gives a nonvanishing relative correction for nonzero coupling.
-/

namespace QM.Green.Migdal
open QM.Finite Filter Topology
open scoped Real
noncomputable section

def parallel (N : ℕ) (a b : ℝ) :=
  (1 / (2 * N : ℂ)) * ∑ i, line a (energy N i) * line b (energy N i)

private lemma line_ne {a : ℝ} (ha : a ≠ 0) (e : ℝ) : Complex.I * (a : ℂ) - e ≠ 0 := by
  intro h
  exact ha (by simpa using congrArg Complex.im h)

private lemma divided {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (N : ℕ) :
    ((a - b : ℝ) : ℂ) * parallel N a b = ((band N a - band N b : ℝ) : ℂ) := by
  have he (e : ℝ) : (-Complex.I) * ((a - b : ℝ) : ℂ) * (line a e * line b e) =
      line a e - line b e := by
    have hu := line_ne ha e
    have hv := line_ne hb e
    rw [Complex.ofReal_sub]
    unfold line
    field_simp
    ring
  apply mul_left_cancel₀ (neg_ne_zero.mpr Complex.I_ne_zero)
  rw [← mul_assoc, parallel, mul_left_comm, Finset.mul_sum]
  simp_rw [he, Finset.sum_sub_distrib, mul_sub]
  have hl (x : ℝ) : (1 / (2 * N : ℂ)) * ∑ i, line x (energy N i) =
      -Complex.I * (band N x : ℂ) := one_line (Equiv.refl _) x
  rw [hl, hl, Complex.ofReal_sub, mul_sub]

def jump (B : ℝ → ℝ) (r ε : ℝ) (m : ℤ) := phonon r m *
  (B (ε * fermionFreq r (-m)) - B (ε * fermionFreq r (-1 - m)))

def forward (r ε lam : ℝ) (N L : ℕ) :=
  -(lam / (2 * π)) * attenuation r L * ∑' m, jump (band N) r ε m

def forwardBulk (r ε lam : ℝ) :=
  -(lam / (2 * π)) * ∑' m, jump bulk r ε m

variable {r ε : ℝ}

theorem forward_term (hr : 0 < r) (he : 0 < ε) (N : ℕ) (m : ℤ) :
    ((ε / r * phonon r m : ℝ) : ℂ) *
      parallel N (ε * fermionFreq r (-m)) (ε * fermionFreq r (-1 - m)) =
    ((jump (band N) r ε m / (2 * π) : ℝ) : ℂ) := by
  have hd := divided (mul_ne_zero he.ne' (fermionFreq_ne_zero hr.ne' (-m)))
    (mul_ne_zero he.ne' (fermionFreq_ne_zero hr.ne' (-1 - m))) N
  have hf : ε * fermionFreq r (-m) - ε * fermionFreq r (-1 - m) = 2 * π * (ε / r) := by
    unfold fermionFreq
    push_cast
    ring
  rw [hf] at hd
  rw [jump, Complex.ofReal_div, Complex.ofReal_mul (phonon r m), ← hd,
    Complex.ofReal_mul, Complex.ofReal_mul (2 * π)]
  have hp : ((2 * π : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  field_simp

private lemma jump_bound {B : ℝ → ℝ} (h : ∀ a, |B a| ≤ π / 2) (r ε : ℝ) (m : ℤ) :
    ‖jump B r ε m‖ ≤ phonon r m * π := by
  rw [jump, Real.norm_eq_abs, abs_mul, abs_of_nonneg (phonon_nonneg _ _)]
  apply mul_le_mul_of_nonneg_left _ (phonon_nonneg r m)
  refine (abs_sub _ _).trans ((add_le_add (h _) (h _)).trans_eq ?_)
  ring

theorem forward_cutoffs (hr : 0 < r) (he : 0 < ε) (lam : ℝ) :
    Tendsto (fun p : ℕ × ℕ => forward r ε lam p.1 p.2)
      (atTop ×ˢ atTop) (𝓝 (forwardBulk r ε lam)) := by
  have ht : Tendsto (fun N => ∑' m, jump (band N) r ε m) atTop
      (𝓝 (∑' m, jump bulk r ε m)) := by
    refine tendsto_tsum_of_dominated_convergence ((phonon_sum r).mul_right π)
      (fun m => ?_) (Eventually.of_forall fun N => jump_bound (uniform N) r ε)
    have hh (j : ℤ) := band_limit (mul_ne_zero he.ne' (fermionFreq_ne_zero hr.ne' j))
    exact ((hh (-m)).sub (hh (-1 - m))).const_mul _
  have hx := (((attenuation_limit hr).comp (tendsto_snd (f := atTop (α := ℕ)))).const_mul
    (-(lam / (2 * π)))).mul (ht.comp tendsto_fst)
  rw [mul_one] at hx
  exact hx

private lemma positive_frequency (hr : 0 < r) {j : ℤ} (hj : 0 ≤ j) :
    Tendsto (fun ε => bulk (ε * fermionFreq r j)) (𝓝[>] 0) (𝓝 (π / 2)) := by
  have hp : 0 < fermionFreq r j := by unfold fermionFreq; positivity
  simp only [bulk, one_div, mul_inv]
  exact (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
    (tendsto_inv_nhdsGT_zero.atTop_mul_const (inv_pos.mpr hp))

private lemma negative_frequency (hr : 0 < r) {j : ℤ} (hj : j < 0) :
    Tendsto (fun ε => bulk (ε * fermionFreq r j)) (𝓝[>] 0) (𝓝 (-(π / 2))) := by
  have hn : (j : ℝ) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
  have hp : fermionFreq r j < 0 := by
    unfold fermionFreq
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) Real.pi_pos) hr
  simp only [bulk, one_div, mul_inv]
  exact (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp
    (tendsto_inv_nhdsGT_zero.atTop_mul_const_of_neg (inv_lt_zero.mpr hp))

private lemma jump_limit (hr : 0 < r) (m : ℤ) :
    Tendsto (fun ε => jump bulk r ε m) (𝓝[>] 0) (𝓝 (if m = 0 then π else 0)) := by
  rcases lt_trichotomy m 0 with hm | rfl | hm
  · have hh := ((positive_frequency hr (j := -m) (by omega)).sub
      (positive_frequency hr (j := -1 - m) (by omega))).const_mul (phonon r m)
    rw [sub_self, mul_zero] at hh
    rw [ite_eq_right hm.ne]
    exact hh
  · have hh := ((positive_frequency hr (j := -(0 : ℤ)) (by omega)).sub
      (negative_frequency hr (j := -1 - (0 : ℤ)) (by omega))).const_mul (phonon r 0)
    have hz : phonon r 0 = 1 := by simp [phonon, hr.ne']
    rw [hz, one_mul, show π / 2 - -(π / 2) = π by ring] at hh
    unfold jump
    rw [ite_eq_left rfl, hz]
    exact hh
  have hh := ((negative_frequency hr (j := -m) (by omega)).sub
    (negative_frequency hr (j := -1 - m) (by omega))).const_mul (phonon r m)
  rw [sub_self, mul_zero] at hh
  rw [ite_eq_right hm.ne']
  exact hh

theorem forward_limit (hr : 0 < r) (lam : ℝ) :
    Tendsto (fun ε => forwardBulk r ε lam) (𝓝[>] 0) (𝓝 (-lam / 2)) := by
  have ht : Tendsto (fun ε => ∑' m, jump bulk r ε m) (𝓝[>] 0)
      (𝓝 (∑' m : ℤ, if m = 0 then π else 0)) :=
    tendsto_tsum_of_dominated_convergence ((phonon_sum r).mul_right π)
      (jump_limit hr) (Eventually.of_forall fun ε => jump_bound bulk_bound r ε)
  rw [tsum_ite_eq] at ht
  have hh := ht.const_mul (-(lam / (2 * π)))
  rw [show -(lam / (2 * π)) * π = -lam / 2 by have := Real.pi_pos; field_simp] at hh
  exact hh

end
end QM.Green.Migdal
