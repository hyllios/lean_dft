/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.ManyBody.Torus.Ring.OrbitalProducts

/-!
# Position-space Slater trial states on the ring

## Main results

* `ringSlater_ae` identifies the antisymmetrized tensor with the normalized determinant.
* `ringSlater_derivative` constructs its coordinate weak derivatives and bounds their norms.
-/

noncomputable section

namespace QM.ManyBody.Torus.Ring

open MeasureTheory UnitAddTorus ForMathlib Complex
open scoped ComplexConjugate

variable {N : ℕ}

def slaterWeight (σ : Equiv.Perm (Fin N)) : ℂ :=
  ((Equiv.Perm.sign σ : ℤ) : ℂ) / (Real.sqrt N.factorial : ℝ)

lemma slaterWeight_sq (σ : Equiv.Perm (Fin N)) : ‖slaterWeight σ‖ ^ 2 = 1 / (N.factorial : ℝ) := by
  rcases Int.isUnit_eq_one_or (Equiv.Perm.sign σ).isUnit with h | h <;>
    simp [slaterWeight, h, Real.sq_sqrt]

def ringSlater (f : Fin N → CircleL2) : TorusL2 (Fin N) :=
  ∑ σ : Equiv.Perm (Fin N), slaterWeight σ • orbitalProduct (f ∘ σ)

def ringDet (f : Fin N → UnitAddCircle → ℂ) (x : UnitAddTorus (Fin N)) : ℂ :=
  (Matrix.of fun i j => f i (x j)).det / (Real.sqrt N.factorial : ℝ)

lemma ringDet_sum (f : Fin N → UnitAddCircle → ℂ) (x : UnitAddTorus (Fin N)) :
    ringDet f x = ∑ σ : Equiv.Perm (Fin N), slaterWeight σ * ∏ i, f (σ i) (x i) := by
  simp only [ringDet, Matrix.det_apply', Matrix.of_apply, Finset.sum_div, slaterWeight]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma ringDet_permute (f : Fin N → UnitAddCircle → ℂ) (x : UnitAddTorus (Fin N))
    (σ : Equiv.Perm (Fin N)) :
    ringDet f (x ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℂ) * ringDet f x := by
  unfold ringDet
  rw [← mul_div_assoc, ← Matrix.det_permute' σ]
  rfl

lemma tensor_sum_ae {ι : Type*} [Fintype ι] (c : ι → ℂ) (f : ι → Fin N → CircleL2) :
    ⇑(∑ i, c i • orbitalProduct (f i)) =ᵐ[torusMeasure _] fun x =>
      ∑ i, c i * ∏ j, f i j (x j) := by
  have he (i : ι) := (Lp.coeFn_smul (c i) (orbitalProduct (f i))).trans
    ((orbitalProduct_ae (f i)).const_smul (c i))
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i => c i • orbitalProduct (f i)),
    ae_all_iff.mpr he] with x hx hxe
  rw [hx, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => hxe i

theorem ringSlater_ae (f : Fin N → CircleL2) :
    ⇑(ringSlater f) =ᵐ[torusMeasure _] ringDet (fun i => (f i : UnitAddCircle → ℂ)) := by
  filter_upwards [tensor_sum_ae slaterWeight (fun σ : Equiv.Perm (Fin N) => f ∘ σ)] with x hx
  exact hx.trans (ringDet_sum (fun i => ⇑(f i)) x).symm

lemma ringSlater_ae_repr {f : Fin N → CircleL2} {a : Fin N → UnitAddCircle → ℂ}
    (h : ∀ i, ⇑(f i) =ᵐ[AddCircle.haarAddCircle] a i) :
    ⇑(ringSlater f) =ᵐ[torusMeasure _] ringDet a := by
  have hxy (j : Fin N) := (Measure.quasiMeasurePreserving_eval
    (fun _ : Fin N => AddCircle.haarAddCircle) j).ae (ae_all_iff.mpr h)
  filter_upwards [ringSlater_ae f, ae_all_iff.mpr hxy] with x hx hx'
  rw [hx]; unfold ringDet
  congr 2
  exact Matrix.ext fun i j => hx' j i

/-- Permutation averaging distributes the occupied orbitals over all coordinates. -/
lemma slaterWeight_average (a : Fin N → ℝ) :
    (∑ j, ∑ σ : Equiv.Perm (Fin N), ‖slaterWeight σ‖ ^ 2 * a (σ j)) = ∑ i, a i := by
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, fun σ : Equiv.Perm (Fin N) => Equiv.sum_comp σ a,
    slaterWeight_sq, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp

/-- Differentiate the determinant in one particle coordinate, term by term in L². -/
theorem ringSlater_hasWeakDeriv (f d : Fin N → CircleL2)
    (hd : ∀ i k, fourierCoeff (d i) k =
      2 * Real.pi * I * k * fourierCoeff (f i) k) (j : Fin N) :
    HasWeakDeriv j (ringSlater f) (∑ σ : Equiv.Perm (Fin N), slaterWeight σ •
      orbitalProduct (Function.update (f ∘ σ) j (d (σ j)))) := by
  let G (σ : Equiv.Perm (Fin N)) := orbitalProduct (Function.update (f ∘ σ) j (d (σ j)))
  have derivG (σ : Equiv.Perm (Fin N)) : HasWeakDeriv j (orbitalProduct (f ∘ σ)) (G σ) :=
    orbitalProduct_partial _ _ _ (hd (σ j))
  apply (hasWeakDeriv_iff _ _ _).mpr
  intro m
  change mFourierCoeff (∑ σ, slaterWeight σ • G σ : TorusL2 (Fin N)) m = _
  simp only [ringSlater, ← torusBasis_repr, map_sum, map_smul, lp.coeFn_sum, lp.coeFn_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [torusBasis_repr, (hasWeakDeriv_iff _ _ _).mp (derivG σ), torusBasis_repr]
  ring

theorem ringSlater_derivative (f d : Fin N → CircleL2) (hon : Orthonormal ℂ f)
    (hd : ∀ i k, fourierCoeff (d i) k =
      2 * Real.pi * I * k * fourierCoeff (f i) k)
    {K : ℝ} (hK : 0 ≤ K) (hbound : ∀ i, ‖d i‖ ^ 2 ≤ K) (j : Fin N) :
    ∃ v, HasWeakDeriv j (ringSlater f) v ∧ ‖v‖ ^ 2 ≤ (N.factorial : ℝ) ^ 2 * K := by
  let G (σ : Equiv.Perm (Fin N)) := orbitalProduct (Function.update (f ∘ σ) j (d (σ j)))
  refine ⟨∑ σ, slaterWeight σ • G σ, ringSlater_hasWeakDeriv f d hd j, ?_⟩
  have hb (σ : Equiv.Perm (Fin N)) : ‖G σ‖ ≤ √K := by
    apply Real.le_sqrt_of_sq_le
    dsimp only [G]
    rw [orbitalProduct_norm_sq, Finset.prod_eq_single j]
    · simpa using hbound (σ j)
    · intro i _ hi
      simp [Function.update_of_ne hi, hon.1]
    · simp
  have hw (σ : Equiv.Perm (Fin N)) : ‖slaterWeight σ‖ ≤ 1 := by
    have hh := slaterWeight_sq σ
    have hfac : (1 : ℝ) ≤ N.factorial := by exact_mod_cast Nat.factorial_pos N
    have := one_div_le_one_div_of_le zero_lt_one hfac
    nlinarith
  have hnorm : ‖∑ σ, slaterWeight σ • G σ‖ ≤ (N.factorial : ℝ) * √K := calc
    _ ≤ ∑ σ : Equiv.Perm (Fin N), ‖slaterWeight σ • G σ‖ := norm_sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin N), √K := Finset.sum_le_sum fun σ _ => by
      rw [norm_smul]
      exact (mul_le_mul_of_nonneg_right (hw σ) (norm_nonneg _)).trans (by simpa using hb σ)
    _ = _ := by simp [Fintype.card_perm, nsmul_eq_mul]
  simpa only [mul_pow, Real.sq_sqrt hK] using pow_le_pow_left₀ (norm_nonneg _) hnorm 2

end QM.ManyBody.Torus.Ring
