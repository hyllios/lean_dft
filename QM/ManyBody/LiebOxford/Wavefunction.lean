/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.LiebOxford.Indirect
import QM.ManyBody.Marginal

/-!
# Indirect energy of an arbitrary normalized spinor
-/

open Filter MeasureTheory Finset
open scoped ENNReal

namespace QM.ManyBody.LiebOxford
noncomputable section

open Marginal

variable {n : ℕ} {S : Type*} [Fintype S]
  (ψ : S → ConfigL2 (volume : Measure X) (n + 1))

private abbrev μ (k : ℕ) := configMeasure (volume : Measure X) k

/-- Spin-summed position law. -/
def law := (μ (n + 1)).withDensity fun a => ENNReal.ofReal (∑ s, ‖ψ s a‖ ^ 2)

omit [Fintype S] in
private theorem component (s : S) :
    Integrable (fun a => ‖ψ s a‖ ^ 2) (μ (n + 1)) :=
  (Lp.memLp (ψ s)).integrable_norm_pow (p := 2) two_ne_zero

theorem normalized (h : ∑ s, ‖ψ s‖ ^ 2 = 1) : IsProbabilityMeasure (law ψ) := by
  constructor
  rw [law, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_finsetSum _ (fun s _ => component ψ s))
      (.of_forall fun _ => sum_nonneg fun _ _ => sq_nonneg _),
    integral_finsetSum _ (fun s _ => component ψ s)]
  have he (s : S) : (∫ a, ‖ψ s a‖ ^ 2 ∂μ (n + 1)) = ‖ψ s‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq (x := ψ s), L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
  simp_rw [he, h, ENNReal.ofReal_one]

private theorem distinct (i j : Fin (n + 1)) (h : i ≠ j) :
    ∀ᵐ a ∂μ (n + 1), a i ≠ a j := by
  obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq h.symm
  have hp := (insert_preserving (μ := (volume : Measure X)) i).comp
    Measure.measurePreserving_swap
  rw [μ, ← hp.map_eq, ae_map_iff hp.measurable.aemeasurable
    (p := fun a => a i ≠ a (i.succAbove k))
    (measurableSet_eq_fun (measurable_pi_apply i)
      (measurable_pi_apply (i.succAbove k))).compl]
  have he : ∀ᵐ p ∂(μ n).prod volume, p.2 ≠ p.1 k := by
    apply (Measure.ae_prod_iff_ae_ae (p := fun p : (Fin n → X) × X => p.2 ≠ p.1 k)
      (measurableSet_eq_fun measurable_snd (by fun_prop)).compl).mpr
    exact .of_forall fun a => Measure.ae_ne _ (a k)
  filter_upwards [he] with p hp'
  change (i.insertNth p.2 p.1 : Fin (n + 1) → X) i ≠
    (i.insertNth p.2 p.1 : Fin (n + 1) → X) (i.succAbove k)
  simpa using hp'

theorem no_collisions : ∀ᵐ a ∂law ψ, Function.Injective a := by
  apply (withDensity_absolutelyContinuous _ _).ae_le
  have h (i j : Fin (n + 1)) : ∀ᵐ a ∂μ (n + 1), a i = a j → i = j := by
    by_cases hij : i = j
    · exact .of_forall fun _ _ => hij
    filter_upwards [distinct i j hij] with a ha using fun h => (ha h).elim
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (h i)] with a ha
  exact fun {i j} => ha i j

theorem density_measurable : Measurable (totalDensity ψ) := by
  have hm (p : Fin (n + 1) × S) :
      Measurable (coordMarginal (μ := (volume : Measure X)) p.1
        (fun a => ‖ψ p.2 a‖ ^ 2)) := by
    have hu := (Lp.stronglyMeasurable (ψ p.2)).measurable
    exact (StronglyMeasurable.integral_prod_right'
      (f := fun q : X × (Fin n → X) =>
        ‖ψ p.2 ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X) p.1).symm q)‖ ^ 2)
      (by apply Measurable.stronglyMeasurable; fun_prop)).measurable
  exact Finset.measurable_fun_sum _ fun p _ => hm p

omit [Fintype S] in
private theorem weighted (u : Param) (i : Fin (n + 1)) (s : S) :
    Integrable (fun a => g u.1 u.2 (a i) * ‖ψ s a‖ ^ 2) (μ (n + 1)) :=
  (component ψ s).bdd_mul (by
    apply Measurable.aestronglyMeasurable; unfold g; fun_prop) <| .of_forall fun a => by
      rw [Real.norm_of_nonneg (g_pos _ _ _).le]
      exact g_le _ _ _

omit [Fintype S] in
private theorem test_coord (u : Param) (i : Fin (n + 1)) (s : S) :
    (∫ x, g u.1 u.2 x * coordMarginal (μ := (volume : Measure X)) i
      (fun a => ‖ψ s a‖ ^ 2) x) =
    ∫ a, g u.1 u.2 (a i) * ‖ψ s a‖ ^ 2 ∂μ (n + 1) := by
  rw [← (coord_int i (weighted ψ u i s)).2]
  apply integral_congr_ae
  refine .of_forall fun x => ?_
  simp only [coordMarginal]
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine .of_forall fun z => ?_
  change g u.1 u.2 x * ‖ψ s (i.insertNth x z)‖ ^ 2 =
    g u.1 u.2 ((i.insertNth x z : Fin (n + 1) → X) i) * ‖ψ s (i.insertNth x z)‖ ^ 2
  simp

theorem marginal : HasDensity (law ψ) (totalDensity ψ) := by
  intro t _ z
  let f (p : Fin (n + 1) × S) (a : Fin (n + 1) → X) := g t z (a p.1) * ‖ψ p.2 a‖ ^ 2
  have hm : Measurable fun a => ENNReal.ofReal (∑ s, ‖ψ s a‖ ^ 2) := by
    have hu (s : S) := (Lp.stronglyMeasurable (ψ s)).measurable
    fun_prop
  rw [law, integral_withDensity_eq_integral_toReal_smul hm
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  calc
    _ = ∫ a, ∑ p, f p a ∂μ (n + 1) := by
      apply integral_congr_ae
      refine .of_forall fun a => ?_
      dsimp only [count, f, smul_eq_mul]
      rw [ENNReal.toReal_ofReal (sum_nonneg fun _ _ => sq_nonneg _), Fintype.sum_prod_type,
        mul_comm, sum_mul]
      simp_rw [mul_sum]
    _ = _ := by
      rw [integral_finsetSum _ (fun p _ => weighted ψ (t, z) p.1 p.2)]
      unfold mean totalDensity
      simp only [mul_sum]
      rw [integral_finsetSum _ (fun p _ =>
        integrable_mean (coord_int p.1 (component ψ p.2)).1 (t, z))]
      exact sum_congr rfl fun p _ => (test_coord ψ (t, z) p.1 p.2).symm

/-- Spinor form of the Lieb–Oxford inequality. -/
theorem wavefunction (h : ∑ s, ‖ψ s‖ ^ 2 = 1)
    (hr : Integrable fun x => totalDensity ψ x ^ (4 / 3 : ℝ)) :
    direct (totalDensity ψ) / 2 ≤ repulsion (law ψ) / 2 +
      ENNReal.ofReal (9 / 2 * ∫ x, totalDensity ψ x ^ (4 / 3 : ℝ)) := by
  let := normalized ψ h
  exact lieb_oxford (no_collisions ψ) (marginal ψ) (totalDensity_nonneg ψ)
    (integrable_totalDensity ψ) (density_measurable ψ) hr

end
end QM.ManyBody.LiebOxford
