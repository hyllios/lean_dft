/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.Schrodinger.Kato.JastrowCut
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The coalescence set is null, and Coulomb terms times Schwartz functions are in `L²`

Two measure-theoretic facts used in K2.2 of the Kato regularity proposal (`git show
8f005a9:docs/proposals/kato-regularity-2026-11.md`).

## Main results

* `ae_regPt_molTerms`: almost every configuration has no coalescence.
* `memLp_coulombSize_smul`: for a Schwartz `f`, `(Σ_q 1/r_q) f ∈ L²` (Hardy's inequality).
-/

open QuantumMechanics QuantumMechanics.SpaceDQuantumSystem

open MeasureTheory Set Filter Topology

namespace QM.Schrodinger.Kato

variable {N K : ℕ}

/-! ### The coalescence set is null -/

variable {n : ℕ}

lemma RTerm.P_ne_zero (t : RTerm n) (hlam : 0 < t.lam) : t.P ≠ 0 := by
  intro h
  have := t.adj (EuclideanSpace.single 0 1)
  rw [h, map_zero, zero_apply, norm_zero] at this
  simp at this
  exact hlam.ne' this.symm

/-- For a term with `λ > 0`, the set `{P x = v}` is null. -/
lemma RTerm.volume_eq (t : RTerm n) (hlam : 0 < t.lam) : volume {x | t.P x = t.v} = 0 := by
  rcases Set.eq_empty_or_nonempty {x | t.P x = t.v} with h | ⟨x₀, hx₀⟩
  · rw [h, measure_empty]
  have hS : {x | t.P x = t.v} = (fun x => x + -x₀) ⁻¹' (LinearMap.ker t.P.toLinearMap : Set _) := by
    ext x
    simp only [mem_ofPred_eq] at hx₀
    simp [mem_preimage, SetLike.mem_coe, LinearMap.mem_ker, map_add, map_neg, hx₀, add_neg_eq_zero]
  rw [hS, measure_preimage_add_right]
  refine Measure.addHaar_submodule _ _ fun htop => t.P_ne_zero hlam ?_
  refine ContinuousLinearMap.ext fun x => ?_
  have : x ∈ LinearMap.ker t.P.toLinearMap := by rw [htop]; trivial
  simpa using this

lemma RTerm.continuous_dist (t : RTerm n) : Continuous t.dist :=
  (t.P.continuous.sub continuous_const).norm

lemma molTerms_lam_pos (R : Fin K → R3) (Z : Fin K → ℝ) (q : (Fin N × Fin K) ⊕ ElecPair N) :
    0 < (molTerms R Z q).lam := by
  rcases q with q | q <;> simp [molTerms]

/-- **The coalescence set is null**: almost every configuration has no coalescence. -/
theorem ae_regPt_molTerms (R : Fin K → R3) (Z : Fin K → ℝ) :
    ∀ᵐ x : Space (N * 3), RegPt (molTerms R Z) x := by
  have : ∀ q, ∀ᵐ x : Space (N * 3), (molTerms R Z q).P x ≠ (molTerms R Z q).v := fun q => by
    rw [ae_iff]
    simpa using (molTerms R Z q).volume_eq (molTerms_lam_pos R Z q)
  exact (ae_all_iff.mpr this).mono fun x hx q => hx q

/-! ### Coulomb terms times Schwartz functions -/

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- `(1/r) f ∈ L²` for a Coulomb term `1/r = 1/√(λ ρ)` of `Molecular` and a Schwartz `f`. -/
lemma CoulombTerm.memLp_inv_smul (t : CoulombTerm n) (f : SchwartzMap (Space n) F) :
    MemLp (fun x => (1 / Real.sqrt (t.scale * t.weight x)) • f x) 2 := by
  have hmeas :
      AEStronglyMeasurable (fun x => (1 / Real.sqrt (t.scale * t.weight x)) • f x) volume :=
    ((measurable_const.div ((measurable_const.mul
      t.continuous_weight.measurable).sqrt)).aestronglyMeasurable).smul
      f.continuous.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  have hi := (SchwartzMap.integrable_norm_sq_div_partialSqOf t.basis t.dirs t.center t.three_le
    f).const_mul (1 / t.scale)
  refine hi.congr (Eventually.of_forall fun x => ?_)
  have hw := t.weight_nonneg x
  have hsc := t.scale_pos
  simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, div_pow, one_pow,
    Real.sq_sqrt (mul_nonneg hsc.le hw)]
  change 1 / t.scale * (‖f x‖ ^ 2 / t.weight x) = _
  by_cases hw0 : t.weight x = 0
  · simp [hw0]
  · field_simp

lemma memLp_inv_dist_smul_inl (R : Fin K → R3) (Z : Fin K → ℝ) (q : Fin N × Fin K)
    (f : SchwartzMap (Space (N * 3)) F) :
    MemLp (fun x => (1 / (molTerms R Z (.inl q)).dist x) • f x) 2 := by
  refine (CoulombTerm.memLp_inv_smul (nucleusTerm q.1 (R q.2) 1) f).congr_norm
    (((measurable_const.div (RTerm.continuous_dist _).measurable).aestronglyMeasurable).smul
      f.continuous.aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)
  have h := nucleusTerm_toFun q.1 (R q.2) 1 x
  simp only [CoulombTerm.toFun] at h
  have hc : (nucleusTerm q.1 (R q.2) 1).coeff = 1 := rfl
  rw [hc] at h
  rw [molTerms_dist_inl, ← h]

lemma memLp_inv_dist_smul_inr (R : Fin K → R3) (Z : Fin K → ℝ) (p : ElecPair N)
    (f : SchwartzMap (Space (N * 3)) F) :
    MemLp (fun x => (1 / (molTerms R Z (.inr p)).dist x) • f x) 2 := by
  refine (CoulombTerm.memLp_inv_smul (pairTerm p.2.ne 1) f).congr_norm
    (((measurable_const.div (RTerm.continuous_dist _).measurable).aestronglyMeasurable).smul
      f.continuous.aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)
  have h := pairTerm_toFun p.2.ne 1 x
  simp only [CoulombTerm.toFun] at h
  have hc : (pairTerm p.2.ne 1).coeff = 1 := rfl
  rw [hc] at h
  rw [molTerms_dist_inr, ← h]

/-- **Coulomb terms times Schwartz functions are in `L²`**: `(Σ_q 1/r_q) f ∈ L²`. -/
theorem memLp_coulombSize_smul (R : Fin K → R3) (Z : Fin K → ℝ)
    (f : SchwartzMap (Space (N * 3)) F) :
    MemLp (fun x => coulombSize (molTerms R Z) x • f x) 2 := by
  have : (fun x => coulombSize (molTerms R Z) x • f x) =
      fun x => ∑ q, (1 / (molTerms R Z q).dist x) • f x := by
    funext x; rw [coulombSize, Finset.sum_smul]
  rw [this]
  refine memLp_finsetSum _ fun q _ => ?_
  rcases q with q | p
  · exact memLp_inv_dist_smul_inl R Z q f
  · exact memLp_inv_dist_smul_inr R Z p f

end QM.Schrodinger.Kato
