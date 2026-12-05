/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.GroundState.EnergyCompactness
import QM.ManyBody.Torus.Ring.Thermal
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Canonical heat bound for interacting ring fermions

## Main results

* `canonical_family_heat_bound` controls the Boltzmann sum of every finite
  orthonormal family by a product of one-dimensional free heat traces.
-/

noncomputable section

namespace DFT.Continuum.Torus.Thermal

open ForMathlib UnitAddTorus Real MeasureTheory
open DFT.Continuum.Torus.GroundState QM.ManyBody.Torus.Ring
open scoped InnerProductSpace

/-- Spin components with the physical Hilbert sum inner product. -/
abbrev SpinHilbert (N : ℕ) := PiLp 2 (fun _ : Fin N → Fin 2 => TorusL2 (Fin N))

def physicalState {n : ℕ} (u : UnitFermion n) : SpinHilbert (n + 1) := WithLp.toLp 2 u.val.val

private lemma free_modes (N : ℕ) {b : ℝ} (hb : 0 < b) :
    HasSum (fun k : Mom N => exp (-b * kSq k)) (freeHeatTrace b ^ N) := by
  induction N with
  | zero =>
    simp [kSq]
  | succ N ih =>
    let e := Fin.consEquiv (fun _ : Fin (N + 1) => ℤ)
    have h := hasSum_freeHeatTrace hb
    have H := h.mul ih (h.summable.mul_of_nonneg ih.summable
      (fun _ => exp_nonneg _) (fun _ => exp_nonneg _))
    apply e.hasSum_iff.mp
    rw [pow_succ, mul_comm]
    apply H.congr_fun
    intro x
    symm
    change exp (-b * fluxModeEnergy 0 x.1) * exp (-b * kSq x.2) =
      exp (-b * kSq (Fin.cons x.1 x.2))
    rw [← exp_add, fluxModeEnergy_zero_flux]
    congr 1
    simp [kSq, Fin.sum_univ_succ]
    ring

private lemma mass_modes {N : ℕ} (x : TorusL2 (Fin N)) :
    HasSum (fun k => ‖mFourierCoeff x k‖ ^ 2) (‖x‖ ^ 2) := by
  rw [norm_sq_eq_tsum_mFourierCoeff x]
  exact (summable_sq_mFourierCoeff x).hasSum

private lemma kinetic_modes {N : ℕ} {x : TorusL2 (Fin N)} (hx : MemWs 1 x) :
    HasSum (fun k => kSq k * ‖mFourierCoeff x k‖ ^ 2)
      (∑ j : Fin N, ‖(hx (Pi.single j 1) (by simp)).choose‖ ^ 2) := by
  let d (j : Fin N) := (hx (Pi.single j 1) (by simp)).choose
  have H := hasSum_sum (s := Finset.univ) (fun j _ => mass_modes (d j))
  apply H.congr_fun
  intro k
  have coeff (j : Fin N) : ‖mFourierCoeff (d j) k‖ ^ 2 =
      kPowOn (Pi.single j 1) k * ‖mFourierCoeff x k‖ ^ 2 := by
    rw [(hasWeakDerivMulti_iff _ _ _).mp (hx (Pi.single j 1) (by simp)).choose_spec,
      norm_mul, mul_pow, ← norm_sq_symbolPowOn]
    rfl
  symm
  change ∑ j, ‖mFourierCoeff (d j) k‖ ^ 2 = _
  simp only [coeff, ← Finset.sum_mul, kPowOn_single, pow_one, ← Finset.mul_sum, kSq]

private def weight {n : ℕ} (u : UnitFermion n) (k : Mom (n + 1)) :=
  ∑ s, ‖mFourierCoeff (u.val.val s) k‖ ^ 2

private lemma weight_mass {n : ℕ} (u : UnitFermion n) : HasSum (weight u) 1 := by
  rw [← u.prop]
  exact hasSum_sum (fun s _ => mass_modes (u.val.val s))

private lemma weight_kinetic {n : ℕ} (u : UnitFermion n) :
    HasSum (fun k => kSq k * weight u k) (stateKinetic u) := by
  unfold stateKinetic spinorKinetic
  rw [Finset.sum_comm]
  simpa only [weight, Finset.mul_sum] using
    hasSum_sum (s := Finset.univ) (fun s _ => kinetic_modes (u.val.prop.1 s))

/-- Scalar Jensen inequality for the exponential and a probability with finite first moment. -/
lemma exp_neg_mean_le {ι : Type*} (p E : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hE : ∀ i, 0 ≤ E i) (hm : HasSum p 1) {T b : ℝ} (hb : 0 < b)
    (hT : HasSum (fun i => E i * p i) T) :
    exp (-b * T) ≤ ∑' i, exp (-b * E i) * p i := by
  have hs : Summable (fun i => exp (-b * E i) * p i) :=
    hm.summable.of_nonneg_of_le (fun i => mul_nonneg (exp_nonneg _) (hp i)) (fun i =>
      mul_le_of_le_one_left (hp i) (exp_le_one_iff.mpr (by nlinarith [hE i])))
  let a := exp (-b * T)
  have tangent := ((hm.mul_left (a * (1 + b*T))).sub (hT.mul_left (a*b)))
  have cmp (i) : a * (1 + b*T) * p i - a*b * (E i * p i) ≤ exp (-b * E i) * p i := by
    have hh := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-b * E i + b*T)) (exp_nonneg (-b*T))
    rw [← Real.exp_add, show -b * T + (-b * E i + b*T) = -b * E i by ring] at hh
    dsimp [a]
    nlinarith [mul_le_mul_of_nonneg_right hh (hp i)]
  have H := hasSum_le cmp tangent hs.hasSum
  change a ≤ _
  linarith

private lemma bessel {n m : ℕ} (u : Fin m → UnitFermion n)
    (h : Orthonormal ℂ (physicalState ∘ u)) (k : Mom (n + 1)) :
    ∑ i, weight (u i) k ≤ (2 : ℝ) ^ (n + 1) := by
  classical
  have hb (s : Fin (n + 1) → Fin 2) :
      ∑ i, ‖mFourierCoeff ((u i).val.val s) k‖ ^ 2 ≤ 1 := by
    let x : SpinHilbert (n + 1) := PiLp.single 2 s (torusBasis k)
    have H := h.sum_inner_products_le (x := x) (s := Finset.univ)
    have coeff (i) : ‖inner ℂ ((physicalState ∘ u) i) x‖ =
        ‖mFourierCoeff ((u i).val.val s) k‖ := by
      rw [norm_inner_symm, ← torusBasis_repr, HilbertBasis.repr_apply_apply, PiLp.inner_apply]
      congr 1
      rw [Finset.sum_eq_single s]
      · simp [x, physicalState]
      · intro t _ ht
        simp [x, ht]
      · simp
    simpa only [coeff, x, PiLp.norm_single, torusBasis.orthonormal.1, one_pow] using H
  unfold weight
  rw [Finset.sum_comm]
  exact (Finset.sum_le_sum (fun s _ => hb s)).trans_eq (by simp [Fintype.card_pi])

theorem canonical_family_heat_bound {n : ℕ} (W : RingInteraction n) (v : RingDual)
    {η : ℝ} (hη : 0 < η) (hη1 : η < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ β : ℝ, 0 < β → ∀ m : ℕ, ∀ u : Fin m → UnitFermion n,
      Orthonormal ℂ (physicalState ∘ u) →
      ∑ i, exp (-β * (internalEnergy W (u i) + v (stateDensity (u i)))) ≤
        exp (β * C) * (2 * freeHeatTrace (β * η)) ^ (n + 1) := by
  obtain ⟨c, hc, bound⟩ := many_particle_form_bound v (ε := 1 - η) (sub_pos.mpr hη1)
  let C := c * (n + 1 : ℕ)
  refine ⟨C, by dsimp [C]; positivity, fun β hβ m u ho => ?_⟩
  let b := β * η
  let f (k : Mom (n + 1)) := exp (-b * kSq k)
  have hb : 0 < b := mul_pos hβ hη
  have hf := free_modes (n + 1) hb
  have hmass (i k) : 0 ≤ weight (u i) k := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hs i : Summable (fun k => f k * weight (u i) k) :=
    (weight_mass _).summable.of_nonneg_of_le (fun k => mul_nonneg (exp_nonneg _) (hmass i k))
      (fun k => mul_le_of_le_one_left (hmass i k) (exp_le_one_iff.mpr (by nlinarith [kSq_nonneg k])))
  have low (z : UnitFermion n) : η * stateKinetic z - C ≤ internalEnergy W z + v (stateDensity z) := by
    have H := (abs_le.mp (bound n _ z.val.val z.val.prop.1)).1
    rw [z.prop, mul_one] at H
    change -((1 - η) * stateKinetic z + C) ≤ v (stateDensity z) at H
    unfold internalEnergy
    linarith [W.nonnegative z.val]
  have hi i : exp (-β * (internalEnergy W (u i) + v (stateDensity (u i)))) ≤
      exp (β * C) * ∑' k, f k * weight (u i) k := by
    apply le_trans (exp_le_exp.mpr (mul_le_mul_of_nonpos_left (low _) (neg_nonpos.mpr hβ.le)))
    rw [show -β * (η * stateKinetic (u i) - C) = β * C + -(β * η) * stateKinetic (u i) by ring,
      exp_add]
    exact mul_le_mul_of_nonneg_left
      (exp_neg_mean_le _ _ (hmass i) kSq_nonneg (weight_mass _) hb (weight_kinetic _)) (exp_nonneg _)
  apply (Finset.sum_le_sum fun i _ => hi i).trans
  rw [← Finset.mul_sum, ← Summable.tsum_finsetSum (fun i _ => hs i), mul_pow]
  apply mul_le_mul_of_nonneg_left _ (exp_nonneg _)
  rw [← hf.tsum_eq, ← tsum_mul_left]
  apply Summable.tsum_le_tsum _ (summable_sum (fun i _ => hs i)) (hf.summable.mul_left _)
  intro k
  rw [← Finset.mul_sum, mul_comm ((2 : ℝ) ^ (n + 1))]
  exact mul_le_mul_of_nonneg_left (bessel u ho k) (exp_nonneg _)

/-- Finite orthonormal tests control the full diagonal series of every ensemble. -/
theorem heat_sum_of_finite_bound {n : ℕ} (E : UnitFermion n → ℝ) (β Z : ℝ)
    (bound : ∀ m : ℕ, ∀ u : Fin m → UnitFermion n, Orthonormal ℂ (physicalState ∘ u) →
      ∑ i, exp (-β * E (u i)) ≤ Z) {ι : Type*} (u : ι → UnitFermion n)
    (hu : Orthonormal ℂ (physicalState ∘ u)) :
    Summable (fun i => exp (-β * E (u i))) ∧ ∑' i, exp (-β * E (u i)) ≤ Z := by
  classical
  let f := fun i => exp (-β * E (u i))
  have partialSum (s : Finset ι) : ∑ i ∈ s, f i ≤ Z := by
    let e := (Fintype.equivFin ↥s).symm
    let g (j : Fin (Fintype.card ↥s)) : ι := (e j).val
    have hg : Function.Injective g := Subtype.val_injective.comp e.injective
    have H := bound _ (u ∘ g) (hu.comp g hg)
    change ∑ j, f (g j) ≤ _ at H
    simpa only [g, Equiv.sum_comp e (fun j : s => f j.val), Finset.sum_coe_sort] using H
  exact ⟨summable_of_sum_le (fun _ => exp_nonneg _) partialSum,
    Real.tsum_le_of_sum_le (fun _ => exp_nonneg _) partialSum⟩

/-- The diagonal Boltzmann sum of an arbitrary orthonormal family converges, with
the same temperature-independent comparison constant as for finite families. -/
theorem canonical_family_heat_summable {n : ℕ} (W : RingInteraction n) (v : RingDual)
    {η : ℝ} (hη : 0 < η) (hη1 : η < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ β : ℝ, 0 < β → ∀ {ι : Type*} (u : ι → UnitFermion n),
      Orthonormal ℂ (physicalState ∘ u) →
      let f := fun i => exp (-β * (internalEnergy W (u i) + v (stateDensity (u i))))
      Summable f ∧ ∑' i, f i ≤ exp (β * C) * (2 * freeHeatTrace (β * η)) ^ (n + 1) := by
  classical
  obtain ⟨C, hC, bound⟩ := canonical_family_heat_bound W v hη hη1
  refine ⟨C, hC, fun β hβ ι u hu => ?_⟩
  dsimp only
  exact heat_sum_of_finite_bound (n := n) (fun x => internalEnergy W x + v (stateDensity x))
    β _ (bound β hβ) u hu

end DFT.Continuum.Torus.Thermal
