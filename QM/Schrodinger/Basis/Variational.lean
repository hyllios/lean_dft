/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Schrodinger.Basis.FourierForm

/-!
# Variational plane-wave error for an isolated ground orbital

The energy form is shifted by the exact ground energy times the mass.
We use its invariance under addition of a ground orbital, form bounds and
a gap on the orthogonal complement. No restriction is put on spin-free
competitors inside the Fourier box.

## Main results

* `Ground.comparison` compares the Ritz error with the discarded kinetic energy.
* `cusp_rate` and `hydrogen_rate` give two-sided inverse-cubic rates.
-/

namespace QM.Schrodinger.Basis.Ritz
open QM.Schrodinger.Kato Filter Topology
noncomputable section

/-- Shifted form estimates, stationarity and a gap in mass norm. -/
structure Ground (Q : Vector → ℝ) (p : Vector) (C : ℝ) : Prop where
  domain : Domain p
  positive : 0 < mass p
  constant : 1 ≤ C
  shift : ∀ v, Domain v → ∀ z : ℂ, Q (v - z • p) = Q v
  coercive : ∀ v, Domain v → kinetic v ≤ C * (Q v + mass v)
  bounded : ∀ v, Domain v → Q v ≤ C * (kinetic v + mass v)
  gap : ∀ v, Domain v → ∃ z : ℂ,
    mass v = mass (v - z • p) + ‖z‖ ^ 2 * mass p ∧ mass (v - z • p) ≤ C * Q v

def values (Q : Vector → ℝ) (K : ℕ) :=
  {e : ℝ | ∃ v, Band K v ∧ 0 < mass v ∧ e = Q v / mass v}

def error (Q : Vector → ℝ) (K : ℕ) := sInf (values Q K)

variable {Q : Vector → ℝ} {C : ℝ} {p v : Vector} {K : ℕ}

namespace Ground
variable (g : Ground Q p C)
include g

lemma pos : 0 < C := lt_of_lt_of_le zero_lt_one g.constant

lemma nonneg (hv : Domain v) : 0 ≤ Q v := by
  obtain ⟨z, _, h⟩ := g.gap v hv
  exact nonneg_of_mul_nonneg_right ((mass_nonneg _).trans h) g.pos

lemma lower (hv : Band K v) :
    mass v * lost K p ≤
      (C * kinetic p + C * (1 + C) * mass p) * Q v := by
  have hc := g.pos
  have hn := g.nonneg hv.domain
  obtain ⟨z, he, hh⟩ := g.gap v hv.domain
  have hu := g.coercive _ (hv.residual g.domain z)
  rw [g.shift _ hv.domain] at hu
  have hl := (lost_le_residual hv g.domain z).trans (hu.trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hh) hc.le))
  have hm := mul_le_mul hh (lost_le g.domain K) (kinetic_nonneg _) (mul_nonneg hc.le hn)
  rw [he]
  linarith only [hm, mul_le_mul_of_nonneg_right hl g.positive.le]

lemma lower_error (hm : 0 < mass (cut K p)) :
    (C * kinetic p + C * (1 + C) * mass p)⁻¹ * lost K p ≤ error Q K := by
  have hc := g.pos
  have hp := g.positive
  have hd := kinetic_nonneg p
  apply le_csInf
  · exact ⟨_, cut K p, band K p, hm, rfl⟩
  rintro _ ⟨v, hv, he, rfl⟩
  rw [← div_eq_inv_mul, div_le_div_iff₀ (by positivity) he, mul_comm, mul_comm (Q v)]
  exact g.lower hv

lemma projected (hm : 0 < mass (cut K p)) :
    error Q K ≤ Q (cut K p - p) / mass (cut K p) := by
  have he := g.shift _ (band K p).domain 1
  rw [one_smul] at he
  rw [he]
  apply csInf_le _ (show Q (cut K p) / mass (cut K p) ∈ values Q K from
    ⟨cut K p, band K p, hm, rfl⟩)
  refine ⟨0, ?_⟩
  rintro _ ⟨v, hv, hh, rfl⟩
  exact div_nonneg (g.nonneg hv.domain) hh.le

lemma upper_error (hm : mass p / 2 ≤ mass (cut K p)) (ht : 1 ≤ threshold K) :
    error Q K ≤ 4 * C / mass p * lost K p := by
  have hc := g.pos
  have hp := g.positive
  have h := g.bounded _ (g.domain.high K)
  have he := (le_mul_of_one_le_left (mass_nonneg _) ht).trans (high_mass g.domain K)
  refine (g.projected (lt_of_lt_of_le (by positivity) hm)).trans ?_
  calc
    _ ≤ C * (lost K p + lost K p) / (mass p / 2) :=
      div_le_div₀ (mul_nonneg hc.le (add_nonneg (kinetic_nonneg _) (kinetic_nonneg _)))
        (h.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl he) hc.le))
        (by positivity) hm
    _ = _ := by ring

theorem comparison :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ᶠ K : ℕ in atTop,
      a * lost K p ≤ error Q K ∧ error Q K ≤ b * lost K p := by
  have hc := g.pos
  have hp := g.positive
  have hd := kinetic_nonneg p
  refine ⟨(C * kinetic p + C * (1 + C) * mass p)⁻¹, 4 * C / mass p, by positivity,
    by positivity, ?_⟩
  filter_upwards [(mass_cut g.domain).eventually (lt_mem_nhds (half_lt_self hp)),
    threshold_top.eventually (eventually_ge_atTop 1)] with K hm ht
  exact ⟨g.lower_error ((half_pos hp).trans hm), g.upper_error hm.le ht⟩

end Ground

def Cubic (Q : Vector → ℝ) :=
  ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ᶠ K : ℕ in atTop,
    a / K ^ 3 ≤ error Q K ∧ error Q K ≤ b / K ^ 3

private lemma transfer {f : R3 → ℝ} (g : Ground Q (coefficient f) C)
    (ht : ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ᶠ K : ℕ in atTop,
      Summable (fun j => layer f (K + j)) ∧ a / K ^ 3 ≤ tail f K ∧ tail f K ≤ b / K ^ 3) :
    Cubic Q := by
  obtain ⟨a, b, ha, hb, hh⟩ := ht
  obtain ⟨l, u, hl, hu, he⟩ := g.comparison
  refine ⟨l * a, u * b, by positivity, by positivity, ?_⟩
  filter_upwards [hh, he] with K hk hk'
  rw [lost_eq g.domain hk.1] at hk'
  rw [mul_div_assoc, mul_div_assoc]
  exact ⟨(mul_le_mul_of_nonneg_left hk.2.1 hl.le).trans hk'.1,
    hk'.2.trans (mul_le_mul_of_nonneg_left hk.2.2 hu.le)⟩

theorem cusp_rate {f r : R3 → ℝ} {c : ℝ} (g : Ground Q (coefficient f) C)
    (hc : WeakCusp f r c) (hn : c ≠ 0) : Cubic Q :=
  transfer g (hc.kinetic_cutoff hn)

theorem hydrogen_rate {Z : ℝ} (hz : 0 < Z)
    (g : Ground Q (coefficient (periodize (hydrogen Z))) C) : Cubic Q := by
  obtain ⟨a, b, ha, hab, hs⟩ := kinetic_cutoff hz
  exact transfer g ⟨a, b, ha, ha.trans_le hab, (eventually_gt_atTop 0).mono hs⟩

end
end QM.Schrodinger.Basis.Ritz
