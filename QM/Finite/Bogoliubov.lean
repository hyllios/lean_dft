/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Finite.Matsubara
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Thermal Bogoliubov inequality

## Main results

* `thermal_bogoliubov` controls the thermal commutator by a double commutator.
-/

namespace QM.Finite
open Matrix Complex ThermalSpectrum Finset
open scoped Matrix.Norms.L2Operator ComplexOrder
noncomputable section

private lemma exp_trapezoid {x : ℝ} (hx : 0 ≤ x) :
    2 * (Real.exp x - 1) ≤ x * (Real.exp x + 1) := by
  let f (t : ℝ) := t * (Real.exp t + 1) - 2 * (Real.exp t - 1)
  have hd (t) : HasDerivAt f ((t - 1) * Real.exp t + 1) t := by
    have ht := Real.hasDerivAt_exp t
    convert ((hasDerivAt_id' t).mul (ht.add_const 1)).sub
      ((ht.sub_const 1).const_mul 2) using 1
    ring
  have hm : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _) (by unfold f; fun_prop)
      (fun t _ => (hd t).hasDerivWithinAt) ?_
    intro t _
    have ht := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-t)) (Real.exp_pos t).le
    rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos t).ne'] at ht
    linarith
  have h := hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  simpa [f, sub_nonneg] using h

private lemma weight_aux {β x y Z : ℝ} (hb : 0 < β) (hz : 0 < Z) (hxy : x ≤ y) :
    let p := Real.exp (-β * x) / Z
    let q := Real.exp (-β * y) / Z
    0 ≤ (p - q) * (y - x) ∧ (p - q)^2 ≤ (p - q) * (y - x) * (β * ((p + q) / 2)) := by
  intro p q
  have hq : 0 ≤ q := by unfold q; positivity
  have hp : q ≤ p := div_le_div_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hxy (by linarith))) hz.le
  have he : Real.exp (β * (y - x)) * q = p := by
    unfold q p
    rw [← mul_div_assoc, ← Real.exp_add, show β * (y-x) + -β * y = -β * x by ring]
  have h := mul_le_mul_of_nonneg_right (exp_trapezoid (mul_nonneg hb.le (sub_nonneg.mpr hxy))) hq
  rw [mul_assoc, sub_mul, he, one_mul, mul_assoc, add_mul, he, one_mul] at h
  refine ⟨mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hxy), ?_⟩
  rw [sq, mul_assoc (p-q)]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hp)
  linarith

variable {d : Type*} [Fintype d] [DecidableEq d] {K A C : Matrix d d ℂ}

theorem norm_expect_gibbs_le [Nonempty d] (hK : K.IsHermitian) (β : ℝ) (A : Matrix d d ℂ) :
    ‖expect (gibbs K β) A‖ ≤ ‖A‖ := by
  let ρ := gibbsState hK β
  have hr : ρ.M.mat.IsHermitian := (HermitianMat.zero_le_iff.mp ρ.nonneg).isHermitian
  let b := hr.eigenvectorBasis
  let r := hr.eigenvalues
  have hb := mulVec_eigenvectorBasis' hr
  have ht := trace_MState_mul ρ b hb A
  have hm : ρ.M.mat = gibbs K β := gibbsState_mat hK β
  rw [expect, ← hm, ht]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i, r i * ‖A‖ := by
      refine sum_le_sum fun i _ => ?_
      have hn : ‖b i‖ = 1 := b.norm_eq_one i
      have hp : 0 ≤ r i := MState_eigen_nonneg ρ b hb i
      rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg hp]
      apply mul_le_mul_of_nonneg_left _ hp
      let v := (EuclideanSpace.equiv d ℂ).symm (A *ᵥ (b i).ofLp)
      have hi := norm_inner_le_norm (𝕜 := ℂ) (b i) v
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, hn, one_mul] at hi
      have ha := A.l2_opNorm_mulVec (b i)
      rw [hn, mul_one] at ha
      exact hi.trans ha
    _ = _ := by rw [← sum_mul, show ∑ i, r i = 1 from MState_eigen_sum ρ b hb, one_mul]
section Spectral

variable (b : OrthonormalBasis d ℂ (EuclideanSpace ℂ d)) {E : d → ℝ}
  (hb : ∀ i, K *ᵥ (b i).ofLp = (E i : ℂ) • (b i).ofLp)

private def p (β : ℝ) (E : d → ℝ) (i : d) : ℝ :=
  Real.exp (-β * E i) / ∑ j, Real.exp (-β * E j)

include hb in
private lemma comm (hK : K.IsHermitian) (β : ℝ) (C A : Matrix d d ℂ) :
    expect (gibbs K β) ⁅C,A⁆ =
      ∑ i, ∑ j, (↑(p β E i - p β E j) : ℂ) * (elem b C i j * elem b A j i) := by
  change trace (gibbs K β * (C * A - A * C)) = _
  rw [Matrix.mul_sub, trace_sub]
  simpa [prob, p, sub_eq_add_neg] using trace_combination b hb hK β C A 1 (-1)

include hb in
private lemma fluct (hK : K.IsHermitian) (hA : A.IsHermitian) (β : ℝ) :
    (expect (gibbs K β) (A * A)).re =
      ∑ i, ∑ j, (p β E i + p β E j) / 2 * ‖elem b A j i‖ ^ 2 := by
  have ht := trace_combination b hb hK β A A (1/2) (1/2)
  have he (i j) : elem b A i j * elem b A j i =
      ((‖elem b A j i‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, ← show star (elem b A j i) = elem b A i j from
      hA.star_dotProduct_mulVec_comm _ _, Complex.star_def, Complex.mul_conj, normSq_eq_norm_sq]
  have hel (z : ℂ) : 1/2 * z + 1/2 * z = z := by ring
  rw [hel] at ht
  rw [expect, ht]
  simp only [Complex.re_sum, he, prob, p, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_re, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.one_re, Complex.one_im]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

include hb in
private lemma double (hK : K.IsHermitian) (hC : C.IsHermitian) (β : ℝ) :
    (expect (gibbs K β) ⁅C,⁅K,C⁆⁆).re =
      ∑ i, ∑ j, (p β E i - p β E j) * (E j - E i) * ‖elem b C i j‖ ^ 2 := by
  have hleft (i : d) (x : d → ℂ) :
      star (b i).ofLp ⬝ᵥ (K *ᵥ x) = (E i : ℂ) * (star (b i).ofLp ⬝ᵥ x) := by
    rw [dotProduct_mulVec, ← hK.eq, ← star_mulVec, hb i, star_smul, smul_dotProduct]
    simp
  have hB (j i : d) : elem b ⁅K,C⁆ j i = ((E j : ℂ) - E i) * elem b C j i := by
    change elem b (K * C - C * K) j i = _
    simp only [elem, sub_mulVec, ← mulVec_mulVec, dotProduct_sub, hleft, hb,
      mulVec_smul, dotProduct_smul, smul_eq_mul, sub_mul]
  rw [comm b hb hK]
  simp only [Complex.re_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have hnorm : elem b C i j * elem b C j i = ((‖elem b C i j‖ ^ 2 : ℝ) : ℂ) := by
    rw [← show star (elem b C i j) = elem b C j i from hC.star_dotProduct_mulVec_comm _ _,
      Complex.star_def, Complex.mul_conj, normSq_eq_norm_sq]
  rw [hB, mul_left_comm (elem b C i j), hnorm, ← ofReal_sub, ← ofReal_mul,
    ← ofReal_mul, ofReal_re, mul_assoc]

end Spectral
/-- Thermal Bogoliubov inequality for Hermitian observables. The estimate
includes degenerate energy levels and has no spectral gap assumption. -/
theorem thermal_bogoliubov [Nonempty d] (hK : K.IsHermitian) (hC : C.IsHermitian)
    (hA : A.IsHermitian) {β : ℝ} (hβ : 0 < β) :
    ‖expect (gibbs K β) ⁅C,A⁆‖ ^ 2 ≤
      (expect (gibbs K β) ⁅C,⁅K,C⁆⁆).re * (β * (expect (gibbs K β) (A * A)).re) := by
  let E := hK.eigenvalues
  let b := hK.eigenvectorBasis
  have hb := mulVec_eigenvectorBasis' hK
  have hz : 0 < ∑ j, Real.exp (-β * E j) :=
    sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty
  have hp (i) : 0 ≤ p β E i := div_nonneg (Real.exp_pos _).le hz.le
  let w (i j : d) := (p β E i - p β E j) * (E j - E i)
  let v (i j : d) := β * ((p β E i + p β E j) / 2)
  have hw (i j : d) : 0 ≤ w i j ∧ (p β E i - p β E j)^2 ≤ w i j * v i j := by
    rcases le_total (E i) (E j) with h|h
    · exact weight_aux hβ hz h
    · have h₁ : w i j = w j i := by unfold w; ring
      have h₂ : v i j = v j i := by unfold v; ring
      rw [h₁, h₂, sub_sq_comm]
      exact weight_aux hβ hz h
  let F (z : d × d) := w z.1 z.2 * ‖elem b C z.1 z.2‖ ^ 2
  let G (z : d × d) := v z.1 z.2 * ‖elem b A z.2 z.1‖ ^ 2
  let R (z : d × d) := (↑(p β E z.1 - p β E z.2) : ℂ) *
    (elem b C z.1 z.2 * elem b A z.2 z.1)
  have hc : expect (gibbs K β) ⁅C,A⁆ = ∑ z, R z := by
    rw [Fintype.sum_prod_type]; exact comm b hb hK β C A
  have hf : (expect (gibbs K β) ⁅C,⁅K,C⁆⁆).re = ∑ z, F z := by
    rw [Fintype.sum_prod_type]; exact double b hb hK hC β
  have hg : β * (expect (gibbs K β) (A * A)).re = ∑ z, G z := by
    rw [Fintype.sum_prod_type, fluct b hb hK hA]
    simp only [G, v, E, Finset.mul_sum, mul_assoc]
  rw [hc, hf, hg]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul
  · exact fun z _ => mul_nonneg (hw _ _).1 (sq_nonneg _)
  · exact fun z _ => mul_nonneg (mul_nonneg hβ.le
      (div_nonneg (add_nonneg (hp _) (hp _)) (by norm_num))) (sq_nonneg _)
  · rintro ⟨i,j⟩ _
    simp only [R,F,G,norm_mul,norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
    exact (mul_le_mul_of_nonneg_right (hw i j).2 (by positivity)).trans_eq (by ring)

end
end QM.Finite
