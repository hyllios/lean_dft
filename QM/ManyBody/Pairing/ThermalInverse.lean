/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Pairing.ModeAlgebra
import QM.Finite.KMS
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Inverting the generalized density by a nonlocal quadratic Hamiltonian

The doubled fields need not be arranged in conjugate pairs. Both a mode
and its adjoint are counted, hence the factor one half in the Hamiltonian.

## Main results

* `mode_commutator` identifies the single-mode excitation energies.
* `inverse` realizes a compatible density with all occupations strictly
  between zero and one.
-/

namespace QM.ManyBody.Nambu

open Matrix QM.Finite
open scoped Matrix.Norms.L2Operator ComplexOrder
noncomputable section

variable {M : ℕ}
local notation "I" => Fin M ⊕ Fin M
local notation "Mat" => Matrix (I) (I) ℂ
local notation "Op" => FockOp M

/-- Inverse Fermi occupation relation. -/
def level (β p : ℝ) := Real.log ((1 - p) / p) / β

/-- The factor 1/2 removes the double counting of particle and hole modes. -/
def reference (β : ℝ) (V : Mat) (p : (I) → ℝ) : Op :=
  (2⁻¹ : ℂ) • ∑ i, (level β (p i) : ℂ) • ((mode V i)ᴴ * mode V i)

lemma mode_quadratic (V : Mat) (i : I) :
    QuadraticFermion ((mode V i)ᴴ * mode V i) := by
  simp only [mode, rotatedField, conjTranspose_sum, conjTranspose_smul, adj,
    Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul]
  apply QuadraticFermion.sum
  intro j
  apply QuadraticFermion.smul
  apply QuadraticFermion.sum
  intro k
  exact .smul _ (.pair _ _)

lemma quadratic (β : ℝ) (V : Mat) (p : (I) → ℝ) :
    QuadraticFermion (reference β V p) := by
  apply QuadraticFermion.smul
  apply QuadraticFermion.sum
  intro i
  apply QuadraticFermion.smul
  exact mode_quadratic V i

lemma hermitian (β : ℝ) (V : Mat) (p : (I) → ℝ) :
    (reference β V p).IsHermitian := by
  simp [reference, IsHermitian, conjTranspose_smul, conjTranspose_sum, conjTranspose_mul]

variable {V G : Matrix (Fin M ⊕ Fin M) (Fin M ⊕ Fin M) ℂ}
  {p : (Fin M ⊕ Fin M) → ℝ} (hu : V ∈ unitaryGroup (Fin M ⊕ Fin M) ℂ)
  (hc : Compatible G) (hd : Diagonalizes G V p)
  (hp : ∀ i, 0 < p i ∧ p i < 1)

include hu in
lemma number_commutator (i j : I) :
    ((mode V i)ᴴ * mode V i) * mode V j - mode V j * ((mode V i)ᴴ * mode V i) =
      overlap V i j • (mode V i)ᴴ - (if i = j then mode V i else 0) := by
  have he : (mode V i)ᴴ * (mode V i * mode V j + mode V j * mode V i) -
      ((mode V i)ᴴ * mode V j + mode V j * (mode V i)ᴴ) * mode V i =
      ((mode V i)ᴴ * mode V i) * mode V j - mode V j * ((mode V i)ᴴ * mode V i) := by
    noncomm_ring
  rw [← he, anticommutator, mixed hu, Matrix.mul_smul, Matrix.mul_one, ite_mul,
    Matrix.one_mul, Matrix.zero_mul]

include hc hd hp in
private lemma opposite (β : ℝ) (i j : I) :
    (level β (p i) : ℂ) • (overlap V i j • (mode V i)ᴴ) =
      ((-level β (p j) : ℝ) : ℂ) • (overlap V i j • (mode V i)ᴴ) := by
  by_cases hn : overlap V i j = 0
  · simp [hn]
  have he := partners hc hd i j hn
  have hi := (hp i).1.ne'
  have hj := (hp j).1.ne'
  have hl : level β (p i) = -level β (p j) := by
    rw [level, level, show 1 - p i = p j by linarith, show 1 - p j = p i by linarith,
      Real.log_div hj hi, Real.log_div hi hj]
    ring
  rw [hl]

include hu hc hd hp in
theorem mode_commutator (β : ℝ) (j : I) :
    reference β V p * mode V j - mode V j * reference β V p =
      ((-level β (p j) : ℝ) : ℂ) • mode V j := by
  rw [reference, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, Matrix.sum_mul,
    Matrix.mul_sum, ← Finset.sum_sub_distrib]
  simp_rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, number_commutator hu, smul_sub,
    opposite hc hd hp β _ j, smul_ite, smul_zero, Finset.sum_sub_distrib,
    ← Finset.smul_sum, expand hu, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Complex.ofReal_neg, ← sub_smul, smul_smul]
  congr 1
  ring

private lemma exchange {d : Type*} [Fintype d] [DecidableEq d]
    {H B : Matrix d d ℂ} (hH : H.IsHermitian) {e : ℝ} (β : ℝ)
    (he : H * B - B * H = ((-e : ℝ) : ℂ) • B) :
    B * gibbs H β = (Real.exp (-β * e) : ℂ) • (gibbs H β * B) := by
  let z : ℂ := ↑(-β * e)
  let A := ((-β : ℝ) : ℂ) • H
  have hc : SemiconjBy B A (z • 1 + A) := by
    change B * A = (z • 1 + A) * B
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul]
    unfold A z
    rw [Matrix.mul_smul, Matrix.smul_mul, Complex.ofReal_mul, ← smul_smul, ← smul_add]
    rw [Complex.ofReal_neg, neg_smul] at he
    congr 1
    linear_combination (norm := abel) -he
  have hmap : NormedSpace.exp (z • (1 : Matrix d d ℂ)) =
      (Real.exp (-β * e) : ℂ) • (1 : Matrix d d ℂ) := by
    rw [← Algebra.algebraMap_eq_smul_one, ← NormedSpace.map_exp _
      (continuous_algebraMap ℂ (Matrix d d ℂ)), Algebra.algebraMap_eq_smul_one,
      ← Complex.exp_eq_exp_ℂ, ← Complex.ofReal_exp]
  let : NormedAlgebra ℚ (Matrix d d ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  have hs := hc.exp_right.eq
  rw [NormedSpace.exp_add_of_commute ((Commute.one_left _).smul_left _), hmap,
    Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul] at hs
  rw [gibbs_eq_exp hH, Matrix.mul_smul, Matrix.smul_mul, hs, smul_comm]

private lemma factor {β p : ℝ} (hb : 0 < β) (h0 : 0 < p) (h1 : p < 1) :
    Real.exp (-β * level β p) = p / (1 - p) := by
  rw [level, neg_mul, mul_div_cancel₀ _ hb.ne', Real.exp_neg, Real.exp_log
    (div_pos (sub_pos.mpr h1) h0), inv_div]

include hu hc hd hp in
lemma mode_exchange {β : ℝ} (hb : 0 < β) (j : I) :
    let ρ := gibbs (reference β V p) β
    mode V j * ρ = (p j : ℂ) • (mode V j * ρ + ρ * mode V j) := by
  intro ρ
  have he := exchange (hermitian β V p) β (mode_commutator hu hc hd hp β j)
  rw [factor hb (hp j).1 (hp j).2] at he
  unfold ρ
  rw [he, smul_add, smul_smul, ← add_smul]
  congr 1
  push_cast
  have hn : (1 : ℂ) - p j ≠ 0 := by exact_mod_cast (sub_pos.mpr (hp j).2).ne'
  field_simp
  ring

include hu hc hd hp in
private lemma mode_two_point {β : ℝ} (hb : 0 < β) (i j : I) :
    trace (gibbs (reference β V p) β * ((mode V i)ᴴ * mode V j)) =
      if i = j then (p j : ℂ) else 0 := by
  let ρ := gibbs (reference β V p) β
  let x := trace (ρ * ((mode V i)ᴴ * mode V j))
  let y := trace (ρ * (mode V j * (mode V i)ᴴ))
  have hs : x + y = if i = j then 1 else 0 := by
    unfold x y ρ
    rw [← trace_add, ← Matrix.mul_add, mixed hu]
    split <;> simp [trace_gibbs (hermitian β V p)]
  have he : x = (p j : ℂ) * (x + y) := by
    unfold x y ρ
    conv_lhs =>
      rw [← Matrix.mul_assoc, trace_mul_comm _ (mode V j), ← Matrix.mul_assoc,
        mode_exchange hu hc hd hp hb j, Matrix.smul_mul, trace_smul, smul_eq_mul,
        Matrix.add_mul, trace_add, Matrix.mul_assoc, trace_mul_comm (mode V j),
        Matrix.mul_assoc, Matrix.mul_assoc]
  change x = _
  rw [he, hs]
  split <;> simp

include hu hd in
lemma recover {ρ : Op} (ht : ∀ i j, trace (ρ * ((mode V i)ᴴ * mode V j)) =
    if i = j then (p j : ℂ) else 0) : generalizedRDM ρ = G := by
  let D := diagonal (fun i => (p i : ℂ))
  have hl : Vᴴ * V = 1 := mem_unitaryGroup_iff'.mp hu
  have hr : V * Vᴴ = 1 := mem_unitaryGroup_iff.mp hu
  have hg : G * V = V * D := by
    ext k i
    rw [Matrix.mul_apply, hd, Matrix.mul_diagonal, mul_comm]
  have h : Vᴴ * generalizedRDM ρ * V = Vᴴ * G * V := by
    rw [Matrix.mul_assoc Vᴴ G, hg, ← Matrix.mul_assoc Vᴴ V,
      hl, Matrix.one_mul]
    ext i j
    have hm := change_modes (U := Vᵀ) ρ i j
    rw [transpose_transpose] at hm
    unfold D
    rw [hm, diagonal_apply]
    have he := ht i j
    by_cases h : i = j <;> simpa only [mode, h, ite_true, ite_false] using he
  have he := congrArg (fun A => V * A * Vᴴ) h
  simp only [← Matrix.mul_assoc, hr, Matrix.one_mul] at he
  simpa only [Matrix.mul_assoc, hr, Matrix.mul_one] using he

include hu hc hd hp in
/-- The nonlocal inverse at positive temperature in any orthonormal natural basis. -/
theorem inverse {β : ℝ} (hb : 0 < β) :
    generalizedRDM (gibbs (reference β V p) β) = G := by
  exact recover hu hd (mode_two_point hu hc hd hp hb)

end
end QM.ManyBody.Nambu
