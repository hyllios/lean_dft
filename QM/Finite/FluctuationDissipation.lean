/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.Finite.Kubo
import QM.Finite.ThermalSpectrum

/-!
# Equilibrium fluctuation–dissipation relation

For the positive perturbation convention in `retardedSusceptibility`, the ordered
correlation has time dependence `exp (-iωt)` at the gap `ω = Eₙ - Eₘ`.

## Main results

* `orderedWeight_detailedBalance` relates the weights at opposite gaps.
* `commutatorWeight_eq_thermalFactor` and `symmetrizedWeight_eq_coth` give the
  ordered and symmetrized fluctuation–dissipation relations.
* `retardedSusceptibility_eq_gapSum` reconstructs the Kubo kernel from the commutator weights.
-/

namespace QM.Finite

open Matrix Complex ThermalSpectrum

variable {d ι : Type*} [Fintype d] [Fintype ι]
  (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ d)) (E : ι → ℝ)

/-- Distinct energy gaps, including zero in every nonempty spectrum. -/
noncomputable def energyGaps (E : ι → ℝ) : Finset ℝ :=
  Finset.univ.image fun p : ι × ι => E p.2 - E p.1

/-- Weight of an ordered Gibbs correlation at a single gap, summed over all transitions. -/
noncomputable def orderedWeight (β : ℝ) (A B : Matrix d d ℂ) (ω : ℝ) : ℂ :=
  ∑ m, ∑ n, if E n - E m = ω then prob β E m * (elem b A m n * elem b B n m) else 0

/-- Weight of the thermal commutator at a single gap. -/
noncomputable def commutatorWeight (β : ℝ) (A B : Matrix d d ℂ) (ω : ℝ) : ℂ :=
  orderedWeight b E β A B ω - orderedWeight b E β B A (-ω)

private lemma sum_orderedWeight (β : ℝ) (A B : Matrix d d ℂ) (F : ℝ → ℂ) :
    ∑ ω ∈ energyGaps E, F ω * orderedWeight b E β A B ω =
      ∑ m, ∑ n, F (E n - E m) * (prob β E m * (elem b A m n * elem b B n m)) := by
  classical
  unfold orderedWeight
  simp only [Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  have h : E n - E m ∈ energyGaps E :=
    Finset.mem_image.mpr ⟨(m, n), Finset.mem_univ _, rfl⟩
  simp [h]

/-- The ordered correlation is the finite sum of its distinct-gap weights at complex time. -/
theorem orderedCorrelation_eq_gapSum [DecidableEq d] {H : Matrix d d ℂ} (hH : H.IsHermitian)
    (hb : ∀ m, H *ᵥ (b m).ofLp = (E m : ℂ) • (b m).ofLp) (β : ℝ) (A B : Matrix d d ℂ) (t : ℂ) :
    trace (gibbs H β * heisC H t A * B) =
      ∑ ω ∈ energyGaps E, Complex.exp (-I * t * ω) * orderedWeight b E β A B ω := by
  rw [sum_orderedWeight, trace_heisC b hb hH]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
  rw [Complex.ofReal_sub, show ((E m : ℂ) - E n) * (I * t) = -I * t * (E n - E m) by ring]
  ring

/-- Exchanging observables and reversing the gap multiplies the ordered weight by exp(-βω). -/
theorem orderedWeight_detailedBalance (β : ℝ) (A B : Matrix d d ℂ) (ω : ℝ) :
    orderedWeight b E β B A (-ω) = (Real.exp (-β * ω) : ℂ) * orderedWeight b E β A B ω := by
  unfold orderedWeight
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum, mul_ite, mul_zero]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
  by_cases h : E n - E m = ω
  · have rev : E m - E n = -ω := by linarith
    simp only [h, rev, ite_true]
    have hb := prob_balance (E := E) β m n
    have hex : ((E m : ℂ) - E n) * β = ((-β * ω : ℝ) : ℂ) := by
      exact_mod_cast (show (E m - E n) * β = -β * ω by rw [rev]; ring)
    rw [hex, ← Complex.ofReal_exp] at hb
    rw [← hb]
    ring
  · have rev : E m - E n ≠ -ω := by intro e; apply h; linarith
    simp [h, rev]

/-- Ordered fluctuation–dissipation identity, valid also at zero frequency. -/
theorem commutatorWeight_eq_thermalFactor (β : ℝ) (A B : Matrix d d ℂ) (ω : ℝ) :
    commutatorWeight b E β A B ω =
      (1 - (Real.exp (-β * ω) : ℂ)) * orderedWeight b E β A B ω := by
  rw [commutatorWeight, orderedWeight_detailedBalance]
  ring

/-- Equal-energy transitions carry zero commutator weight, including for degenerate levels. -/
theorem commutatorWeight_zero (β : ℝ) (A B : Matrix d d ℂ) :
    commutatorWeight b E β A B 0 = 0 := by
  simp [commutatorWeight_eq_thermalFactor]

/-- The identity on a single level has ordered weight one at the elastic line. -/
theorem orderedWeight_zero_singleLevel (β : ℝ) :
    orderedWeight (EuclideanSpace.basisFun Unit ℂ) (fun _ => 0) β 1 1 0 = 1 := by
  simp [orderedWeight, prob, elem, EuclideanSpace.basisFun_apply, dotProduct]

private lemma tanh_half_thermalFactor (x : ℝ) :
    Real.tanh (x / 2) = (1 - Real.exp (-x)) / (1 + Real.exp (-x)) := by
  rw [Real.tanh_eq]
  have h : Real.exp (-x) * Real.exp (x / 2) = Real.exp (-(x / 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  rw [← h]
  ring

/-- At a nonzero gap the symmetrized weight is one half coth(βω/2) times the commutator weight. -/
theorem symmetrizedWeight_eq_coth {β ω : ℝ} (hβ : 0 < β) (hω : ω ≠ 0) (A B : Matrix d d ℂ) :
    (orderedWeight b E β A B ω + orderedWeight b E β B A (-ω)) / 2 =
      (Real.tanh (β * ω / 2) : ℂ)⁻¹ * commutatorWeight b E β A B ω / 2 := by
  have hn : Real.exp (-(β * ω)) ≠ 1 :=
    fun h => (mul_ne_zero hβ.ne' hω) (neg_eq_zero.mp (by simpa using h))
  have hd : (1 - (Real.exp (-(β * ω)) : ℂ)) ≠ 0 := by
    exact_mod_cast sub_ne_zero.mpr (Ne.symm hn)
  rw [orderedWeight_detailedBalance, commutatorWeight_eq_thermalFactor, tanh_half_thermalFactor]
  simp only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_one,
    inv_div, neg_mul]
  field_simp [hd]

/-- The positive-time Kubo susceptibility is the sum of the equilibrium commutator weights. -/
theorem retardedSusceptibility_eq_gapSum [DecidableEq d] {H : Matrix d d ℂ} (hH : H.IsHermitian)
    (hb : ∀ m, H *ᵥ (b m).ofLp = (E m : ℂ) • (b m).ofLp) (β : ℝ) (A B : Matrix d d ℂ)
    {t : ℝ} (ht : 0 < t) :
    retardedSusceptibility H (gibbs H β) A B t =
      -I * ∑ ω ∈ energyGaps E, Complex.exp (-I * t * ω) * commutatorWeight b E β A B ω := by
  rw [retardedSusceptibility, ite_eq_left ht]
  congr 1
  have rev := kms hH β A B ((t : ℂ) - I * β)
  rw [sub_add_cancel] at rev
  simp only [expect, Ring.lie_def, Matrix.mul_sub, trace_sub, ← Matrix.mul_assoc]
  rw [← rev, orderedCorrelation_eq_gapSum b E hH hb, orderedCorrelation_eq_gapSum b E hH hb,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [commutatorWeight_eq_thermalFactor]
  have hex : -I * ((t : ℂ) - I * β) * ω = -I * t * ω + ((-β * ω : ℝ) : ℂ) := by
    push_cast
    linear_combination (β : ℂ) * ω * I_sq
  rw [hex, Complex.exp_add, ← Complex.ofReal_exp]
  ring

end QM.Finite
