/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Schrodinger.Basis.Variational

/-!
# Leading error of plane-wave minimization

## Main results

* `leading` identifies the asymptotic ratio of the Ritz error and the kinetic
  tail under a lower-order estimate for the shifted potential.
-/

namespace QM.Schrodinger.Basis.Ritz
open QM.Schrodinger.Kato Filter Topology
noncomputable section

def size (v : Vector) := mass v + kinetic v

/-- An estimate on the shifted potential, for instance from an operator
bound from the form domain to the mass space. -/
structure LowerOrder (Q : Vector → ℝ) (L : ℝ) : Prop where
  nonneg : 0 ≤ L
  zero : Q 0 = 0
  control : ∀ u v, Domain u → Domain v →
    |(Q u - kinetic u) - (Q v - kinetic v)| ^ 2 ≤ L * mass (u - v) * (size u + size v)

variable {v p : Vector} {K : ℕ} {Q : Vector → ℝ} {C L : ℝ}

lemma split_kinetic (hv : Domain v) (K : ℕ) :
    kinetic (cut K v) + lost K v = kinetic v := by
  rw [lost, kinetic, kinetic, kinetic, ← ((band K v).domain.2.tsum_add (hv.high K).2)]
  apply tsum_congr
  intro n
  by_cases hn : n ∈ box K <;> simp [cut, hn]

lemma lost_zero (hv : Domain v) : Tendsto (fun K => lost K v) atTop (𝓝 0) := by
  have ht : Tendsto (fun K => kinetic (cut K v)) atTop (𝓝 (kinetic v)) := by
    refine (hv.2.hasSum.comp boxes).congr fun K => ?_
    unfold kinetic
    rw [tsum_eq_sum (s := box K) (by intro n hn; simp [cut, hn])]
    apply Finset.sum_congr rfl
    intro n hn
    simp [cut, hn]
  have hs := (tendsto_const_nhds (x := kinetic v)).sub ht
  rw [sub_self] at hs
  exact hs.congr fun K => (sub_eq_of_eq_add' (split_kinetic hv K).symm)

lemma size_cut (hv : Domain v) (K : ℕ) : size (cut K v) ≤ size v := by
  apply add_le_add
  · apply (band K v).domain.1.tsum_le_tsum _ hv.1
    intro n
    by_cases hn : n ∈ box K <;> simp [cut, hn]
  exact (le_add_of_nonneg_right (kinetic_nonneg _)).trans_eq (split_kinetic hv K)

lemma lost_residual (hv : Band K v) (p : Vector) (z : ℂ) :
    lost K (v - z • p) = ‖z‖ ^ 2 * lost K p := by
  rw [lost, lost, kinetic, kinetic, ← tsum_mul_left]
  apply tsum_congr
  intro n
  by_cases hn : n ∈ box K
  · simp [cut, hn]
  simp [cut, hn, hv n hn, mul_pow, mul_left_comm]

def factor (L : ℝ) (K : ℕ) := Real.sqrt (2 * L / threshold K)

lemma factor_zero (L : ℝ) : Tendsto (factor L) atTop (𝓝 0) := by
  change Tendsto (fun K => Real.sqrt (2 * L / threshold K)) atTop (𝓝 0)
  simpa only [Real.sqrt_zero] using (threshold_top.const_div_atTop (2 * L)).sqrt

lemma estimate (h : LowerOrder Q L) (hv : Domain v) (ht : 0 < threshold K) :
    |(Q v - kinetic v) - (Q (cut K v) - kinetic (cut K v))| ≤ factor L K * size v := by
  have hs : 0 ≤ size v := add_nonneg (mass_nonneg _) (kinetic_nonneg _)
  have hc := h.control v (cut K v) hv (band K v).domain
  have he : mass (v - cut K v) = mass (cut K v - v) := by
    apply tsum_congr
    intro n
    simp only [Pi.sub_apply, norm_sub_rev (v n)]
  rw [he] at hc
  have hm : mass (cut K v - v) ≤ size v / threshold K := by
    rw [le_div_iff₀ ht, mul_comm]
    exact (high_mass hv K).trans ((lost_le hv K).trans (le_add_of_nonneg_left (mass_nonneg _)))
  have hp := h.nonneg
  have hu := mul_le_mul (mul_le_mul_of_nonneg_left hm hp)
    (add_le_add le_rfl (size_cut hv K))
    (add_nonneg hs (add_nonneg (mass_nonneg _) (kinetic_nonneg _))) (by positivity)
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) hs)
  rw [mul_pow, factor, Real.sq_sqrt (by positivity)]
  exact hc.trans (hu.trans_eq (by ring))

private lemma upper (g : Ground Q p C) (h : LowerOrder Q L)
    (ht : 1 ≤ threshold K) (hm : 0 < mass (cut K p)) :
    error Q K ≤ (1 + 2 * factor L K) * lost K p / mass (cut K p) := by
  have he := estimate h (g.domain.high K) (zero_lt_one.trans_le ht)
  have hz : cut K (cut K p - p) = 0 := by
    ext n
    by_cases hn : n ∈ box K <;> simp [cut, hn]
  rw [hz, h.zero, show kinetic 0 = 0 by simp [kinetic], sub_zero, sub_zero] at he
  have hu := (le_mul_of_one_le_left (mass_nonneg _) ht).trans (high_mass g.domain K)
  have hf : 0 ≤ factor L K := Real.sqrt_nonneg _
  apply (g.projected hm).trans
  apply div_le_div_of_nonneg_right _ hm.le
  unfold size at he
  unfold lost at *
  linarith [(le_abs_self _).trans he, mul_le_mul_of_nonneg_left hu hf]

def cost (C : ℝ) := C + C * (1 + C)

def denominator (p : Vector) (C L : ℝ) (K : ℕ) :=
  C * lost K p + (1 + factor L K * cost C) * mass p

private lemma bound (g : Ground Q p C) (h : LowerOrder Q L)
    (ht : 0 < threshold K) (hv : Band K v) :
    mass v * lost K p ≤ denominator p C L K * Q v := by
  obtain ⟨z, hz, hm⟩ := g.gap v hv.domain
  have hw := hv.residual g.domain z
  have hs : size (v - z • p) ≤ cost C * Q v := by
    have hc := g.coercive _ hw
    rw [g.shift v hv.domain] at hc
    unfold size cost
    linarith only [hm, hc, mul_le_mul_of_nonneg_left hm g.pos.le]
  have he := (abs_le.mp (estimate h hw ht)).1
  have hl := g.nonneg (band K (v - z • p)).domain
  have hk := split_kinetic hw K
  rw [lost_residual hv] at hk
  rw [g.shift v hv.domain] at he
  have hf : 0 ≤ factor L K := Real.sqrt_nonneg _
  have hu : ‖z‖ ^ 2 * lost K p ≤ (1 + factor L K * cost C) * Q v := by
    linarith only [he, hl, hk, mul_le_mul_of_nonneg_left hs hf]
  rw [hz, denominator]
  linarith only [mul_le_mul_of_nonneg_left hu g.positive.le,
    mul_le_mul_of_nonneg_right hm (show 0 ≤ lost K p from kinetic_nonneg _)]

private lemma ratio_lower (g : Ground Q p C) (h : LowerOrder Q L)
    (ht : 0 < threshold K) (hm : 0 < mass (cut K p)) (hl : 0 < lost K p) :
    1 / denominator p C L K ≤ error Q K / lost K p := by
  have hc := g.pos
  have hf : 0 ≤ factor L K := Real.sqrt_nonneg _
  have hp := g.positive
  have hd : 0 < denominator p C L K := by unfold denominator cost; positivity
  rw [le_div_iff₀ hl, one_div, ← div_eq_inv_mul]
  apply le_csInf
  · exact ⟨_, cut K p, band K p, hm, rfl⟩
  rintro _ ⟨v, hv, he, rfl⟩
  rw [div_le_div_iff₀ hd he, mul_comm, mul_comm (Q v)]
  exact bound g h ht hv

/-- Reoptimization preserves the leading kinetic error after division by
the squared norm of the ground orbital. -/
theorem leading (g : Ground Q p C) (h : LowerOrder Q L)
    (hl : ∀ᶠ K : ℕ in atTop, 0 < lost K p) :
    Tendsto (fun K => error Q K / lost K p) atTop (𝓝 (1 / mass p)) := by
  have hp := g.positive
  have ht := threshold_top.eventually (eventually_ge_atTop 1)
  have hm := (mass_cut g.domain).eventually (lt_mem_nhds hp)
  have hd : Tendsto (denominator p C L) atTop (𝓝 (mass p)) := by
    have hh := ((lost_zero g.domain).const_mul C).add
      (((factor_zero L).mul_const (cost C)).const_add 1 |>.mul_const (mass p))
    simpa only [mul_zero, zero_mul, add_zero, one_mul, zero_add] using! hh
  have hu : Tendsto (fun K => (1 + 2 * factor L K) / mass (cut K p)) atTop
      (𝓝 (1 / mass p)) := by
    simpa only [mul_zero, add_zero] using!
      (((factor_zero L).const_mul 2).const_add 1).div (mass_cut g.domain) hp.ne'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds.div hd hp.ne') hu ?_ ?_
  · filter_upwards [ht, hm, hl] with K hk he hh
    exact ratio_lower g h (zero_lt_one.trans_le hk) he hh
  filter_upwards [ht, hm, hl] with K hk he hh
  rw [div_le_iff₀ hh, div_mul_eq_mul_div]
  exact upper g h hk he

end
end QM.Schrodinger.Basis.Ritz
