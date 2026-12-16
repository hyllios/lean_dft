/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.Bose.Nonlinear.Comparison

/-!
# Simultaneous comparison of two thermal series

## Main results

* `PairBound.mul` propagates a factor measuring the distance of two potentials.
* `Joint.remainder` estimates the difference of the errors after linear response.
-/

noncomputable section

namespace DFT.Continuum.Torus.Bose.Box

open ForMathlib QM.ManyBody.BoseMode Filter Topology Real

variable {D : ℕ} {β c g : ℝ}

variable {d m n : ℝ} {a b x y : ℂ}

/-- The two coefficients have size at most s. Their difference costs at most d times e.
The total allowance is s + e. -/
def PairBound (d : ℝ) (a b : ℂ) (m : ℝ) : Prop :=
  ∃ s e : ℝ, 0 ≤ s ∧ 0 ≤ e ∧ s + e ≤ m ∧ ‖a‖ ≤ s ∧ ‖b‖ ≤ s ∧ ‖a - b‖ ≤ d * e

lemma PairBound.mul (hd : 0 ≤ d) (h : PairBound d a b m) (k : PairBound d x y n) :
    PairBound d (a*x) (b*y) (m*n) := by
  obtain ⟨s,e,hs,he,hm,ha,hb,hab⟩ := h
  obtain ⟨u,v,hu,hv,hn,hx,hy,hxy⟩ := k
  refine ⟨s*u, e*u+s*v, by positivity, by positivity, ?_, ?_, ?_, ?_⟩
  · refine le_trans ?_ (mul_le_mul hm hn (by positivity) (by linarith))
    nlinarith
  · rw [norm_mul]; gcongr
  · rw [norm_mul]; gcongr
  · rw [show a*x-b*y = (a-b)*x+b*(x-y) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, mul_add d, ← mul_assoc d, mul_left_comm d s]
    gcongr

lemma PairBound.diff (hd : 0 ≤ d) (h : PairBound d a b m) : ‖a-b‖ ≤ d*m := by
  obtain ⟨s,e,hs,_,h,_,_,he⟩ := h
  exact he.trans (mul_le_mul_of_nonneg_left (by linarith) hd)

/-- Two series along the same coupling, compared to one positive series at unit coupling. -/
inductive Joint (d : ℝ) : (ℂ → ℂ) → (ℂ → ℂ) → ℂ → Prop
  | mono {a b : ℂ} {m : ℝ} (h : PairBound d a b m) (k : ℕ) :
      Joint d (fun z ↦ a * z ^ k) (fun z ↦ b * z ^ k) m
  | add {f g u v : ℂ → ℂ} {a b : ℂ} : Joint d f g a → Joint d u v b →
      Joint d (fun z ↦ f z + u z) (fun z ↦ g z + v z) (a + b)
  | lim {f g : ℂ → ℂ} {a : ℂ} {F G : ℕ → ℂ → ℂ} {A : ℕ → ℂ} :
      (∀ k, Joint d (F k) (G k) (A k)) →
      (∀ t : ℝ, 0 ≤ t → t ≤ 1 → Tendsto (fun k ↦ F k t) atTop (𝓝 (f t))) →
      (∀ t : ℝ, 0 ≤ t → t ≤ 1 → Tendsto (fun k ↦ G k t) atTop (𝓝 (g t))) →
      Tendsto A atTop (𝓝 a) → Joint d f g a

namespace Joint

variable {f g u v : ℂ → ℂ}

lemma const {r : ℝ} (hr : 0 ≤ r) : Joint d (fun _ ↦ r) (fun _ ↦ r) r := by
  have h : PairBound d r r r := by
    refine ⟨r,0,hr,le_rfl,by simp,?_,?_,by simp⟩ <;> simp [Real.norm_eq_abs, abs_of_nonneg hr]
  simpa using mono h 0

lemma sum {ι : Type*} (s : Finset ι) {F G : ι → ℂ → ℂ} {A : ι → ℂ}
    (h : ∀ i, Joint d (F i) (G i) (A i)) :
    Joint d (fun z ↦ ∑ i ∈ s, F i z) (fun z ↦ ∑ i ∈ s, G i z) (∑ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (d := d) (le_refl (0 : ℝ))
  | @insert i s hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih

private lemma mul_mono (h : Joint d f g a) (hd : 0 ≤ d) (hxy : PairBound d x y m) (k : ℕ) :
    Joint d (fun z ↦ f z * (x * z ^ k)) (fun z ↦ g z * (y * z ^ k)) (a * m) := by
  induction h with
  | mono h n =>
    simpa only [Complex.ofReal_mul, pow_add, mul_mul_mul_comm] using mono (h.mul hd hxy) (n+k)
  | add _ _ h₁ h₂ =>
    simp only [add_mul]
    exact h₁.add h₂
  | lim _ hf hg ha ih =>
    exact lim ih (fun t ht hu ↦ (hf t ht hu).mul_const _)
      (fun t ht hu ↦ (hg t ht hu).mul_const _) (ha.mul_const _)

lemma mul (h : Joint d f g a) (hd : 0 ≤ d) (k : Joint d u v b) :
    Joint d (fun z ↦ f z * u z) (fun z ↦ g z * v z) (a * b) := by
  induction k with
  | mono hxy n => exact mul_mono h hd hxy n
  | add _ _ h₁ h₂ =>
    simp only [mul_add]
    exact h₁.add h₂
  | lim _ hf hg ha ih =>
    exact lim ih (fun t ht hu ↦ (hf t ht hu).const_mul _)
      (fun t ht hu ↦ (hg t ht hu).const_mul _) (ha.const_mul _)



private lemma difference_le (h : Joint d f g a) (hd : 0 ≤ d) {s t : ℝ} (hs : 0 < s)
    (hst : s ≤ t) (ht : t ≤ 1) :
    ‖Major.difference t s (fun z ↦ f z - g z)‖ ≤ t ^ 2 * (d * a.re) := by
  induction h with
  | @mono x y m h k =>
    simp only [← sub_mul, Complex.ofReal_re]
    exact ((Major.mono (x-y) k).difference_le hs hst ht).trans
      (mul_le_mul_of_nonneg_left (h.diff hd) (sq_nonneg _))
  | @add f g u v _ _ _ _ h₁ h₂ =>
    have he : Major.difference t s (fun z ↦ f z + u z - (g z + v z)) =
        Major.difference t s (fun z ↦ f z - g z) + Major.difference t s (fun z ↦ u z - v z) := by
      unfold Major.difference
      ring
    rw [he, Complex.add_re, mul_add d, mul_add]
    exact (norm_add_le _ _).trans (add_le_add h₁ h₂)
  | lim _ hf hg ha ih =>
    have lim (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1) := (hf r hr hr').sub (hg r hr hr')
    have h0 := lim 0 le_rfl zero_le_one
    simp only [Complex.ofReal_zero] at h0
    refine le_of_tendsto_of_tendsto (b := atTop) ?_ ?_ (Eventually.of_forall ih)
    · exact (((lim t (hs.le.trans hst) ht).sub h0).sub
        (((lim s hs.le (hst.trans ht)).sub h0).const_mul (s : ℂ)⁻¹ |>.const_mul (t : ℂ))).norm
    · exact ((Complex.continuous_re.continuousAt.tendsto.comp ha).const_mul d).const_mul _

lemma remainder (h : Joint d f g a) (hd : 0 ≤ d) {t : ℝ} (ht : 0 < t) (hu : t ≤ 1)
    (hx : HasDerivAt f x 0) (hy : HasDerivAt g y 0) :
    ‖(f t - f 0 - (t : ℂ) * x) - (g t - g 0 - (t : ℂ) * y)‖ ≤ t ^ 2 * (d * ‖a‖) := by
  let F := fun z ↦ f z - g z
  have hc : HasDerivAt F (x-y) ((0 : ℝ) : ℂ) := by
    rw [Complex.ofReal_zero]
    exact hx.sub hy
  have hv : Tendsto (fun s : ℝ ↦ (s : ℂ)⁻¹ * (F s - F 0)) (𝓝[>] 0) (𝓝 (x-y)) := by
    simpa only [zero_add, Complex.ofReal_zero, Complex.real_smul, Complex.ofReal_inv] using
      hc.comp_ofReal.tendsto_slope_zero_right
  rw [show (f t - f 0 - (t : ℂ) * x) - (g t - g 0 - (t : ℂ) * y) =
      F t - F 0 - (t : ℂ) * (x-y) by unfold F; ring]
  refine le_of_tendsto (((hv.const_mul (t : ℂ)).const_sub (F t - F 0)).norm) ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht)] with s hs hst
  exact (h.difference_le hd hs (le_of_lt hst) hu).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) hd)
      (sq_nonneg _))

end Joint

end DFT.Continuum.Torus.Bose.Box
