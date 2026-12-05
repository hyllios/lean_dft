/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.ManyBody.Torus.Ring.SlaterForm
import DFT.Continuum.Line.GroundState.H1.Represent

/-!
# Marginals of a normalized periodic Slater determinant

## Main results

* `slater_coord_density` computes every coordinate marginal for orthonormal orbitals
  of equal pointwise modulus.
-/

noncomputable section

namespace DFT.Continuum.Torus.GroundState

open MeasureTheory UnitAddTorus ForMathlib QM.ManyBody.Torus.Ring DFT.Continuum.Line.GroundState
open scoped ComplexConjugate

variable {n : ℕ}

private lemma tail_orthonormal (f : Fin (n + 1) → CircleL2) (ho : Orthonormal ℂ f)
    (j : Fin (n + 1)) : Orthonormal ℂ (fun σ : Equiv.Perm (Fin (n + 1)) =>
      orbitalProduct (fun i => f (σ (j.succAbove i)))) := by
  classical
  apply orthonormal_iff_ite.mpr
  intro σ τ
  rw [orbitalProduct_inner]
  split_ifs with he
  · subst τ
    simp [ho.1]
  · have h : ∃ i, σ (j.succAbove i) ≠ τ (j.succAbove i) := by
      by_contra! h
      apply he
      apply perm_eq_of_agree j
      intro i hi
      obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hi
      exact h l
    obtain ⟨i, hi⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ho.inner_eq_zero hi)

/-- The diagonal terms after integrating out all coordinates except `j`. -/
theorem slater_marginal_sum (f : Fin (n + 1) → CircleL2) (ho : Orthonormal ℂ f)
    (j : Fin (n + 1)) :
    coordMarginal j (fun y => ‖ringSlater f y‖ ^ 2) =ᵐ[AddCircle.haarAddCircle] fun x =>
      ∑ σ : Equiv.Perm (Fin (n + 1)), ‖slaterWeight σ‖ ^ 2 * ‖f (σ j) x‖ ^ 2 := by
  classical
  apply (coordMarginal_congr j ((ringSlater_ae f).mono fun _ e =>
    congrArg (fun z : ℂ => ‖z‖ ^ 2) e)).trans
  apply Filter.Eventually.of_forall
  intro x
  let c (σ : Equiv.Perm (Fin (n + 1))) := slaterWeight σ * f (σ j) x
  let a (σ : Equiv.Perm (Fin (n + 1))) (i : Fin n) := f (σ (j.succAbove i))
  let v := ∑ σ, c σ • orbitalProduct (a σ)
  have he : ⇑v =ᵐ[torusMeasure _] fun z => ringDet (fun i => ⇑(f i)) (j.insertNth x z) := by
    filter_upwards [tensor_sum_ae c a] with z hz
    rw [hz, ringDet_sum]
    apply Finset.sum_congr rfl
    intro σ _
    rw [Fin.prod_univ_succAbove
      (fun i => f (σ i) ((j.insertNth x z : UnitAddTorus (Fin (n + 1))) i)) j]
    simp [c, a, mul_assoc]
  have H : Orthonormal ℂ (fun σ => orbitalProduct (a σ)) := tail_orthonormal f ho j
  have hn : ‖v‖ ^ 2 = ∑ σ, ‖c σ‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ) v]
    unfold v
    rw [H.inner_sum c c Finset.univ]
    change (∑ i, conj (c i) * c i).re = _
    rw [Complex.re_sum]
    simp only [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  change (∫ z, ‖ringDet _ (j.insertNth x z)‖ ^ 2 ∂torusMeasure _) = _
  rw [← integral_congr_ae (he.mono fun _ e => congrArg (fun z : ℂ => ‖z‖ ^ 2) e),
    integral_sq_norm_torusL2, hn]
  simp only [c, norm_mul, mul_pow]

theorem slater_coord_density (f : Fin (n + 1) → CircleL2) (ho : Orthonormal ℂ f)
    {q : UnitAddCircle → ℝ} (hq : ∀ i, (fun x => ‖f i x‖ ^ 2) =ᵐ[AddCircle.haarAddCircle] q)
    (j : Fin (n + 1)) :
    coordMarginal j (fun y => ‖ringSlater f y‖ ^ 2) =ᵐ[AddCircle.haarAddCircle] q := by
  apply (slater_marginal_sum f ho j).trans
  filter_upwards [ae_all_iff.mpr hq] with x hx
  simp only [slaterWeight_sq, hx, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- For arbitrary orthonormal occupied orbitals, the spinless density is the sum
of their squared moduli. -/
theorem spinless_slater_density (f : Fin (n + 1) → CircleL2) (ho : Orthonormal ℂ f) :
    totalDensity (fun _ : Unit => ringSlater f) =ᵐ[AddCircle.haarAddCircle]
      fun x => ∑ i, ‖f i x‖ ^ 2 := by
  filter_upwards [ae_all_iff.mpr (slater_marginal_sum f ho)] with x hx
  unfold totalDensity
  simp only [Fintype.sum_prod_type, Fintype.sum_unique]
  change (∑ j, coordMarginal j (fun y => ‖ringSlater f y‖ ^ 2) x) = _
  simp only [hx]
  exact slaterWeight_average (fun i => ‖f i x‖ ^ 2)

end DFT.Continuum.Torus.GroundState
