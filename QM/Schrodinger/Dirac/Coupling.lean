/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Schrodinger.Dirac.HardyDirac
import QM.Schrodinger.Dirac.Essential

/-! # Small increments of the nuclear charge on a common core -/

noncomputable section

open MeasureTheory Filter Set Topology SchwartzMap LineDeriv
open scoped SchwartzMap InnerProductSpace ContDiff LineDeriv Real ComplexConjugate

namespace QM.Schrodinger.Dirac

namespace Frame

variable (M : Frame)

/-- Point nucleus with the given Clifford matrices. -/
def nucleus (c ν : ℝ) := M.free c + op (potential ν)

lemma nucleus_domain (c ν : ℝ) : (M.nucleus c ν).domain = inc.range := by
  change inc.range ⊓ inc.range = _
  rw [inf_idem]

lemma nucleus_apply (c ν : ℝ) (f : core) (h : J f.val ∈ (M.nucleus c ν).domain) :
    M.nucleus c ν ⟨J f.val, h⟩ = J (M.D c f.val) + potential ν f := by
  let A := J.toLinearMap.comp ((M.D c).comp core.subtype)
  change op A ⟨J f.val, ⟨f, rfl⟩⟩ + op (potential ν) ⟨J f.val, ⟨f, rfl⟩⟩ = _
  rw [op_apply A f ⟨f, rfl⟩, op_apply (potential ν) f ⟨f, rfl⟩]
  rfl

lemma increment (c ν μ : ℝ) :
    M.nucleus c ν + op (potential μ) = M.nucleus c (ν + μ) := by
  apply LinearPMap.ext
  · rw [LinearPMap.add_domain, M.nucleus_domain, M.nucleus_domain]
    change inc.range ⊓ inc.range = inc.range
    rw [inf_idem]
  intro x hx hy
  obtain ⟨f, rfl⟩ := M.nucleus_domain c (ν + μ) ▸ hy
  have hh : J f.val ∈ (M.nucleus c ν).domain := hx.1
  change M.nucleus c ν ⟨J f.val, hh⟩ + op (potential μ) ⟨J f.val, ⟨f, rfl⟩⟩ =
    M.nucleus c (ν + μ) ⟨J f.val, hy⟩
  rw [M.nucleus_apply c ν f hh, M.nucleus_apply c (ν + μ) f hy,
    op_apply (potential μ) f ⟨f, rfl⟩, potential_add, add_assoc]

/-- One step of the continuation. -/
lemma step {c ν μ : ℝ} (hc : 0 < c) (h : |μ| < c - √(ν ^ 2 + c ^ 2 / 4))
    (ha : (M.nucleus c ν).IsEssentiallySelfAdjoint) :
    (M.nucleus c (ν + μ)).IsEssentiallySelfAdjoint ∧
      (M.nucleus c (ν + μ)).closure.domain = (M.nucleus c ν).closure.domain := by
  let δ := c - √(ν ^ 2 + c ^ 2 / 4)
  have hd : 0 < δ := lt_of_le_of_lt (abs_nonneg μ) h
  have hi : (M.nucleus c ν).domain ≤ (op (potential μ)).domain :=
    le_of_eq (M.nucleus_domain c ν)
  rw [← M.increment]
  refine LinearPMap.isEssentiallySelfAdjoint_add_of_relBound (a := |μ| / δ)
    (b := |μ| / δ * c ^ 2) hi ?_ ha (potential_symmetric μ) (by positivity)
    ((div_lt_one hd).mpr (by simpa using h)) (by positivity)
  rintro ⟨x, hx⟩
  obtain ⟨f, rfl⟩ := M.nucleus_domain c ν ▸ hx
  change ‖op (potential μ) ⟨J f.val, ⟨f, rfl⟩⟩‖ ≤
    |μ| / δ * ‖M.nucleus c ν ⟨J f.val, hx⟩‖ + |μ| / δ * c ^ 2 * ‖J f.val‖
  rw [op_apply (potential μ) f ⟨f, rfl⟩, M.nucleus_apply c ν f hx, potential_norm]
  have ht := mul_le_mul_of_nonneg_left (M.control hc ν f)
    (by positivity : 0 ≤ |μ| / δ)
  rw [← mul_assoc, div_mul_cancel₀ _ hd.ne', mul_add, ← mul_assoc] at ht
  exact ht

/-- Continue along the straight segment of charges. The fixed step is smaller
than the worst margin on the whole segment. -/
theorem subcritical {c ν : ℝ} (hc : 0 < c) (h : 4 * ν ^ 2 < 3 * c ^ 2) :
    (M.nucleus c ν).IsEssentiallySelfAdjoint ∧
      (M.nucleus c ν).closure.domain = (M.free c).closure.domain := by
  let δ := c - √(ν ^ 2 + c ^ 2 / 4)
  have hd : 0 < δ := sub_pos.mpr
    ((Real.sqrt_lt (by positivity) hc.le).mpr (by linarith))
  obtain ⟨n, hn⟩ := exists_nat_gt (|ν| / δ)
  have hn' : 0 < (n : ℝ) := lt_of_le_of_lt (by positivity) hn
  let μ := ν / (n : ℝ)
  have he : n * μ = ν := mul_div_cancel₀ _ hn'.ne'
  have hu : |μ| < δ := by
    rw [div_lt_iff₀ hd] at hn
    rw [show μ = ν / n from rfl, abs_div, abs_of_pos hn', div_lt_iff₀ hn', mul_comm δ]
    exact hn
  suffices hh : ∀ k : ℕ, k ≤ n →
      (M.nucleus c (k * μ)).IsEssentiallySelfAdjoint ∧
        (M.nucleus c (k * μ)).closure.domain = (M.free c).closure.domain by
    simpa only [he] using hh n le_rfl
  intro k hk
  induction k with
  | zero =>
    rw [Nat.cast_zero, zero_mul]
    exact M.coulomb (by simpa using hc)
  | succ k ih =>
    obtain ⟨ha, hb⟩ := ih (Nat.le_of_succ_le hk)
    have hle : |(k : ℝ) * μ| ≤ |ν| := by
      conv_rhs => rw [← he]
      rw [abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_of_succ_le hk) (abs_nonneg μ)
    have hl : ((k : ℝ) * μ) ^ 2 ≤ ν ^ 2 := sq_le_sq.mpr hle
    have hm : |μ| < c - √(((k : ℝ) * μ) ^ 2 + c ^ 2 / 4) :=
      lt_of_lt_of_le hu (sub_le_sub_left (Real.sqrt_le_sqrt (by linarith)) _)
    rw [Nat.cast_succ, add_mul, one_mul]
    obtain ⟨ht, heq⟩ := M.step hc hm ha
    exact ⟨ht, heq.trans hb⟩

end Frame

/-- Dirac–Coulomb on the punctured spinor core, throughout the strict range
|ν| < √3 c/2. The closure domain is independent of the charge in this range. -/
theorem subcritical {c ν : ℝ} (hc : 0 < c) (h : 4 * ν ^ 2 < 3 * c ^ 2) :
    (hamiltonian c ν).IsEssentiallySelfAdjoint ∧
      (hamiltonian c ν).closure.domain = (standard.free c).closure.domain :=
  standard.subcritical hc h

end QM.Schrodinger.Dirac
end
