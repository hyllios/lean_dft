/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.Finite.GibbsVariational

/-!
# Thermal correlations in an energy eigenbasis

## Main results

* `trace_heisC` gives the ordered two-observable Gibbs correlation at complex time.
-/

namespace QM.Finite.ThermalSpectrum

open Matrix Complex

variable {d : Type*} [Fintype d] [DecidableEq d] {K : Matrix d d ℂ}
variable {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ d))
  {E : ι → ℝ} (hb : ∀ k, K *ᵥ WithLp.ofLp (b k) = (E k : ℂ) • WithLp.ofLp (b k))

/-- Gibbs probability of an energy eigenstate. -/
noncomputable def prob (β : ℝ) (E : ι → ℝ) (k : ι) : ℂ :=
  ((Real.exp (-β * E k) / ∑ m, Real.exp (-β * E m) : ℝ) : ℂ)

/-- Matrix element in the supplied orthonormal energy eigenbasis. -/
noncomputable abbrev elem (A : Matrix d d ℂ) (k l : ι) : ℂ :=
  star (WithLp.ofLp (b k)) ⬝ᵥ (A *ᵥ WithLp.ofLp (b l))

omit [DecidableEq d] in
private lemma trace_pair (A B : Matrix d d ℂ) (k l : ι) :
    trace (proj (b k) * (A * (proj (b l) * B))) = elem b A k l * elem b B l k := by
  rw [trace_proj_mul]
  simp only [← mulVec_mulVec, proj, vecMulVec_mulVec, op_smul_eq_smul, mulVec_smul,
    dotProduct_smul, smul_eq_mul, elem, mul_comm]

include hb in
/-- Ordered thermal correlation expanded at any complex time. -/
lemma trace_heisC (hK : K.IsHermitian) (β : ℝ) (t : ℂ) (A B : Matrix d d ℂ) :
    trace (gibbs K β * heisC K t A * B) =
      ∑ k, ∑ l, prob β E k * Complex.exp (((E k : ℂ) - E l) * (I * t)) *
        (elem b A k l * elem b B l k) := by
  let X := NormedSpace.exp ((I * t) • K)
  have hc : gibbs K β * X = X * gibbs K β := by
    rw [gibbs_eq_exp hK, Matrix.smul_mul, Matrix.mul_smul, (exp_smul_commute K _ _).eq]
  have hX (k : ι) : X * proj (b k) = Complex.exp ((I * t) * (E k : ℂ)) • proj (b k) := by
    rw [proj, mul_vecMulVec, hK.exp_smul_mulVec_of_mulVec_eq (hb k), ← Complex.exp_eq_exp_ℂ,
      smul_vecMulVec]
    rfl
  rw [heisC, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hc, gibbs_eq_sum hK b hb,
    Matrix.mul_sum, hK.exp_smul_eq_sum b hb]
  simp only [Matrix.mul_smul, hX, ← Complex.exp_eq_exp_ℂ, Matrix.sum_mul, Matrix.mul_sum,
    Matrix.smul_mul, Matrix.mul_smul, trace_sum, trace_smul, smul_eq_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [show ((E k : ℂ) - E l) * (I * t) = (I * t) * E k + -(I * t) * E l by ring, exp_add]
  simp only [Matrix.mul_assoc, trace_pair, prob, neg_mul]
  ac_rfl

/-- Detailed balance for a single transition. -/
lemma prob_balance (β : ℝ) (k l : ι) :
    prob β E k * Complex.exp (((E k : ℂ) - E l) * β) = prob β E l := by
  unfold prob
  push_cast
  rw [div_mul_eq_mul_div, ← exp_add]
  ring_nf

end QM.Finite.ThermalSpectrum
