/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
module

public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FinCases

/-!
# Berezin integral of the zero-dimensional two-flavour quartic model

The ordered real Grassmann generators are the barred and unbarred variables
of the up flavour followed by those of the down flavour. Integration extracts
the coefficient of their ordered product. This convention gives the signs of
Rossi and Werner, J. Phys. A 48 (2015), 485202, equations (1)–(5).

## Main results

* `quartic_integrals` evaluates the partition function and both insertions.
* `exists_propagator_iff` and `propagator_eq_iff` give the range and fibres for negative coupling.
* `no_probability_moments` excludes an ordinary probability law for nonzero first moment.
-/

public section

namespace QM.Green.FermionicQuartic

open ExteriorAlgebra MeasureTheory
open Set.powersetCard

/-- Real Grassmann algebra on the four ordered flavour generators. -/
abbrev Grassmann := ExteriorAlgebra ℝ (Fin 4 → ℝ)

private noncomputable abbrev basis := Pi.basisFun ℝ (Fin 4)

private noncomputable def blade {k : ℕ} (e : Fin k ↪o Fin 4) : Grassmann :=
  ιMulti ℝ k (basis ∘ e)

/-- Berezin integration in the specified generator order. -/
noncomputable def berezin : Grassmann →ₗ[ℝ] ℝ := basis.ExteriorAlgebra.coord Finset.univ

private lemma berezin_blade {k : ℕ} (e : Fin k ↪o Fin 4) :
    berezin (blade e) = if (ofFinEmbEquiv e).val = Finset.univ then 1 else 0 := by
  have h := ExteriorAlgebra.basis_apply_powersetCard basis (ofFinEmbEquiv e)
  simp only [ιMulti_family, Equiv.symm_apply_apply] at h
  change basis.ExteriorAlgebra.repr (ιMulti ℝ k (basis ∘ e)) Finset.univ = _
  rw [← h, Module.Basis.repr_self_apply]

private lemma berezin_lower {k : ℕ} (e : Fin k ↪o Fin 4) (hk : k ≠ 4) :
    berezin (blade e) = 0 := by
  apply (berezin_blade e).trans
  apply ite_eq_right
  intro he
  exact hk (by simpa [he] using (ofFinEmbEquiv e).prop.symm)

private lemma berezin_one : berezin 1 = 0 := by
  let e : Fin 0 ↪o Fin 4 := Fin.castAddOrderEmb 4
  simpa [blade] using berezin_lower e (by decide)

/-- Ordered bilinear of the first flavour. -/
noncomputable def up : Grassmann := blade (Fin.castAddOrderEmb (n := 2) 2)

/-- Ordered bilinear of the second flavour. -/
noncomputable def down : Grassmann := blade (Fin.natAddOrderEmb (m := 2) 2)

private lemma blade_two_sq (e : Fin 2 ↪o Fin 4) : blade e * blade e = 0 := by
  rw [blade, ιMulti_mul_ιMulti]
  apply AlternatingMap.map_eq_zero_of_eq (i := (0 : Fin 4)) (j := 2) _ _ rfl (by decide)

private lemma down_up : down * up = up * down := by
  unfold down up blade
  simpa only [show (-1 : ℤˣ) ^ (2 * 2) = 1 by decide, one_smul] using ιMulti_mul_ιMulti_anticomm ℝ
    (basis ∘ (Fin.natAddOrderEmb (m := 2) 2)) (basis ∘ (Fin.castAddOrderEmb (n := 2) 2))

private lemma berezin_top : berezin (up * down) = 1 := by
  let e : Fin 4 ↪o Fin 4 := OrderEmbedding.ofStrictMono id strictMono_id
  have he : (ofFinEmbEquiv e).val = Finset.univ := by
    apply Finset.eq_univ_of_card
    simp
  have htop : up * down = blade e := by
    unfold up down blade
    rw [ιMulti_mul_ιMulti]
    congr 1
    funext j
    fin_cases j <;> rfl
  rw [htop, berezin_blade, ite_eq_left he]

private lemma up_top : up * (up * down) = 0 := by
  rw [← mul_assoc, show up * up = 0 from blade_two_sq _, zero_mul]

private lemma down_top : down * (up * down) = 0 := by
  rw [← mul_assoc, down_up, mul_assoc, show down * down = 0 from blade_two_sq _, mul_zero]

/-- The negative action in the quartic fermionic integral. -/
noncomputable def exponent (μ U : ℝ) : Grassmann := μ • (up + down) - U • (up * down)

/-- The exponential stops at degree two because the cube of the negative action vanishes. -/
noncomputable def weight (μ U : ℝ) : Grassmann :=
  1 + exponent μ U + (1 / 2 : ℝ) • exponent μ U ^ 2

private lemma exponent_sq (μ U : ℝ) : exponent μ U ^ 2 = (2 * μ ^ 2) • (up * down) := by
  have hu : up * up = 0 := blade_two_sq _
  have hd : down * down = 0 := blade_two_sq _
  have htu : up * down * up = 0 := by rw [mul_assoc, down_up, up_top]
  have htd : up * down * down = 0 := by rw [mul_assoc, hd, mul_zero]
  have htt : up * down * (up * down) = 0 := by rw [← mul_assoc, htu, zero_mul]
  simp only [exponent, pow_two, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
    add_mul, mul_add, hu, hd, htu, htd, htt, down_top, up_top, down_up, smul_zero,
    smul_add, smul_smul, sub_zero, zero_add, add_zero, ← add_smul]
  ring_nf

/-- All higher terms in the exponential vanish. -/
theorem exponent_cubed (μ U : ℝ) : exponent μ U ^ 3 = 0 := by
  rw [pow_succ', exponent_sq]
  simp [exponent, sub_mul, add_mul, up_top, down_top,
    mul_assoc]

private lemma weight_expansion (μ U : ℝ) :
    weight μ U = 1 + μ • (up + down) + (μ ^ 2 - U) • (up * down) := by
  rw [weight, exponent_sq, smul_smul, show (1 / 2 : ℝ) * (2 * μ ^ 2) = μ ^ 2 by ring,
    exponent, sub_smul]
  abel

/-- Partition function, the two unnormalized first moments, and the same-flavour second moment. -/
theorem quartic_integrals (μ U : ℝ) :
    berezin (weight μ U) = μ ^ 2 - U ∧
    berezin (up * weight μ U) = μ ∧ berezin (down * weight μ U) = μ ∧
    berezin (up ^ 2 * weight μ U) = 0 := by
  have bu : berezin up = 0 := berezin_lower _ (by decide : 2 ≠ 4)
  have bd : berezin down = 0 := berezin_lower _ (by decide : 2 ≠ 4)
  have hu : up * up = 0 := blade_two_sq _
  have hd : down * down = 0 := blade_two_sq _
  simp [weight_expansion, map_add, berezin_one, bu, bd, berezin_top, mul_add,
    hu, hd, down_up, up_top, down_top, pow_two]

/-- The up-flavour propagator obtained by normalized Berezin integration. -/
noncomputable def propagator (μ U : ℝ) : ℝ := berezin (up * weight μ U) / berezin (weight μ U)

/-- Evaluation of the normalized one-flavour insertion. For negative coupling the
partition function is strictly positive for every real source. -/
theorem propagator_formula (μ U : ℝ) : propagator μ U = μ / (μ ^ 2 - U) := by
  rw [propagator, (quartic_integrals μ U).2.1, (quartic_integrals μ U).1]

/-- Exact range of the dressed propagator, including zero and the two endpoints. -/
theorem exists_propagator_iff {U : ℝ} (hU : U < 0) (g : ℝ) :
    (∃ μ, propagator μ U = g) ↔ 4 * (-U) * g ^ 2 ≤ 1 := by
  have positive (μ : ℝ) : 0 < μ ^ 2 - U := sub_pos_of_lt (lt_of_lt_of_le hU (sq_nonneg μ))
  constructor
  · rintro ⟨μ, h⟩
    rw [propagator_formula, div_eq_iff (positive μ).ne'] at h
    nlinarith only [sq_nonneg (2 * g * μ - 1), congrArg (g * ·) h]
  · intro hg
    by_cases hzero : g = 0
    · exact ⟨0, by simp [propagator_formula, hzero]⟩
    have hd : 0 ≤ 1 + 4 * U * g ^ 2 := by linarith
    have hs := Real.sq_sqrt hd
    refine ⟨(1 + Real.sqrt (1 + 4 * U * g ^ 2)) / (2 * g), ?_⟩
    rw [propagator_formula, div_eq_iff (positive _).ne']
    field_simp [hzero]
    nlinarith only [hs]

/-- Two sources yield the same propagator exactly on the diagonal or the inverse branch. -/
theorem propagator_eq_iff {U : ℝ} (hU : U < 0) (μ ν : ℝ) :
    propagator μ U = propagator ν U ↔ μ = ν ∨ μ * ν = -U := by
  have hn (a : ℝ) : a ^ 2 - U ≠ 0 := by nlinarith [sq_nonneg a]
  rw [propagator_formula, propagator_formula, div_eq_div_iff (hn μ) (hn ν)]
  rw [← sub_eq_zero, ← add_eq_zero_iff_eq_neg, ← sub_eq_zero (a := μ) (b := ν),
    ← mul_eq_zero]
  constructor <;> intro h <;> nlinarith only [h]

/-- Ordinary probability moments cannot realize the Berezin first and second moments of
a single flavour when the propagator is nonzero. -/
theorem no_probability_moments {μ U : ℝ} (hg : propagator μ U ≠ 0)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ) (hX : Integrable (fun x => X x ^ 2) P) :
    ¬ ((∫ x, X x ∂P) = propagator μ U ∧
      (∫ x, X x ^ 2 ∂P) = berezin (up ^ 2 * weight μ U) / berezin (weight μ U)) := by
  rintro ⟨hfirst, hsecond⟩
  rw [(quartic_integrals μ U).2.2.2, zero_div] at hsecond
  have hz := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (X x)) hX).mp hsecond
  have hzero : X =ᵐ[P] 0 := by
    filter_upwards [hz] with x hx
    simpa using hx
  exact hg (hfirst.symm.trans ((integral_congr_ae hzero).trans (by simp)))

end QM.Green.FermionicQuartic
