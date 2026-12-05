/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.ManyBody.Torus.Ring.DensityIncrements

/-!
# Products of one-particle orbitals on the ring

## Main results

* `orbitalProduct_coeff` factors the Fourier coefficients.
* `orbitalProduct_partial` differentiates one factor in its own coordinate.
-/

noncomputable section

namespace QM.ManyBody.Torus.Ring

open MeasureTheory UnitAddTorus ForMathlib AddCircle
open scoped ComplexConjugate

abbrev CircleL2 := Lp ℂ 2 (haarAddCircle (T := 1))

variable {N : ℕ}

private lemma product_mem (f : Fin N → CircleL2) :
    MemLp (fun x : UnitAddTorus (Fin N) => ∏ i, f i (x i)) 2 (torusMeasure _) := by
  apply (memLp_two_iff_integrable_sq_norm ?_).2
  · simp only [norm_prod, ← Finset.prod_pow]
    exact Integrable.fintype_prod (μ := fun _ : Fin N => haarAddCircle (T := 1))
      (f := fun i x => ‖f i x‖ ^ 2) fun i =>
        (Lp.memLp (f i)).integrable_norm_pow (p := 2) two_ne_zero
  · apply Finset.aestronglyMeasurable_fun_prod
    intro i _
    exact (Lp.aestronglyMeasurable _).comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_eval (fun _ => haarAddCircle) i)

/-- The tensor product of scalar orbitals in position space. -/
def orbitalProduct (f : Fin N → CircleL2) : TorusL2 (Fin N) := (product_mem f).toLp _

lemma orbitalProduct_ae (f : Fin N → CircleL2) :
    ⇑(orbitalProduct f) =ᵐ[torusMeasure _] fun x => ∏ i, f i (x i) := (product_mem f).coeFn_toLp

lemma circle_norm_sq (f : CircleL2) : (∫ x, ‖f x‖ ^ 2 ∂haarAddCircle) = ‖f‖ ^ 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ) f, L2.inner_def,
    ← integral_re (L2.integrable_inner (𝕜 := ℂ) f f)]
  exact integral_congr_ae (ae_of_all _ fun x => (inner_self_eq_norm_sq (𝕜 := ℂ) (f x)).symm)

lemma orbitalProduct_norm_sq (f : Fin N → CircleL2) :
    ‖orbitalProduct f‖ ^ 2 = ∏ i, ‖f i‖ ^ 2 := by
  rw [← integral_sq_norm_torusL2, integral_congr_ae ((orbitalProduct_ae f).mono fun _ e =>
    congrArg (fun z : ℂ => ‖z‖ ^ 2) e)]
  simp only [norm_prod, ← Finset.prod_pow]
  exact (integral_fintype_prod_eq_prod (μ := fun _ => haarAddCircle)
    (fun (i : Fin N) x => ‖f i x‖ ^ 2)).trans (Finset.prod_congr rfl fun i _ => circle_norm_sq _)

lemma orbitalProduct_inner (f g : Fin N → CircleL2) :
    inner ℂ (orbitalProduct f) (orbitalProduct g) = ∏ i, inner ℂ (f i) (g i) := by
  rw [L2.inner_def]
  calc
    _ = ∫ x, ∏ i, inner ℂ (f i (x i)) (g i (x i)) ∂torusMeasure _ := by
      apply integral_congr_ae
      filter_upwards [orbitalProduct_ae f, orbitalProduct_ae g] with x hf hg
      simp only [hf, hg, RCLike.inner_apply', map_prod, Finset.prod_mul_distrib]
    _ = _ := integral_fintype_prod_eq_prod (μ := fun _ => haarAddCircle)
      (fun (i : Fin N) x => inner ℂ (f i x) (g i x))

theorem orbitalProduct_coeff (f : Fin N → CircleL2) (m : Fin N → ℤ) :
    mFourierCoeff (orbitalProduct f) m = ∏ i, fourierCoeff (f i) (m i) := by
  rw [mFourierCoeff_congr_ae (orbitalProduct_ae f)]
  change (∫ x, (∏ i, fourier (-(m i)) (x i)) * ∏ i, f i (x i) ∂torusMeasure _) = _
  simp_rw [← Finset.prod_mul_distrib]
  exact integral_fintype_prod_eq_prod (μ := fun _ => haarAddCircle)
    (fun (i : Fin N) x => fourier (-(m i)) x * f i x)

/-- Differentiating a product in coordinate `j` replaces its `j`th orbital. -/
theorem orbitalProduct_partial (f : Fin N → CircleL2) (j : Fin N) (v : CircleL2)
    (hv : ∀ k, fourierCoeff v k = 2 * Real.pi * Complex.I * k * fourierCoeff (f j) k) :
    HasWeakDeriv j (orbitalProduct f) (orbitalProduct (Function.update f j v)) := by
  apply (hasWeakDeriv_iff _ _ _).2
  intro m
  rw [orbitalProduct_coeff, orbitalProduct_coeff]
  rw [← Finset.mul_prod_erase Finset.univ (fun i => fourierCoeff (Function.update f j v i) (m i))
      (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ (fun i => fourierCoeff (f i) (m i)) (Finset.mem_univ j)]
  have tail : (∏ i ∈ Finset.univ.erase j, fourierCoeff (Function.update f j v i) (m i)) =
      ∏ i ∈ Finset.univ.erase j, fourierCoeff (f i) (m i) := by
    apply Finset.prod_congr rfl
    intro i hi
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  simp only [tail, Function.update_self, hv, mul_assoc]

lemma memWs_one_of_partials {f : TorusL2 (Fin N)} (h : ∀ j, ∃ v, HasWeakDeriv j f v) :
    MemWs 1 f := by
  intro α hα
  rcases Nat.eq_zero_or_pos (∑ i, α i) with hz | hp
  · have he : α = 0 := funext fun i => Nat.eq_zero_of_le_zero
      (hz ▸ Finset.single_le_sum (f := α) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
    subst α
    exact ⟨_, (hasWeakDerivMulti_zero _ _).2 rfl⟩
  · obtain ⟨j, hj⟩ := (Finsupp.sum_eq_one_iff _).mp
      ((Finsupp.equivFunOnFinite_symm_sum α).trans (show ∑ i, α i = 1 by omega))
    have he : α = Pi.single j 1 :=
      (congrArg DFunLike.coe hj).trans (Finsupp.single_eq_pi_single _ _)
    subst α
    obtain ⟨v, hv⟩ := h j
    exact ⟨v, (hasWeakDerivMulti_single _ _ _).2 hv⟩

end QM.ManyBody.Torus.Ring
