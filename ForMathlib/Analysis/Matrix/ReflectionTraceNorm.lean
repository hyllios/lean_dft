/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import ForMathlib.Analysis.Matrix.HermitianCFC
import ForMathlib.Analysis.SpecialFunctions.LogOneAddSqDivSq
import ForMathlib.LinearAlgebra.Matrix.DetCauchySchwarz
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# A reflection inequality for the trace norm

Let `A`, `C` be Hermitian `n × n` matrices and `B ≥ 0`. Then
`2 Tr |[[A, B], [B, C]]| ≤ Tr |[[A, B], [B, -A]]| + Tr |[[-C, B], [B, C]]|`.

This is the free-fermion form of Lieb's reflection positivity for the flux-phase problem
(E. H. Lieb, *Flux phase of the half-filled band*, PRL 73, 2158 (1994)). The half-filled energy of a
hopping matrix `T` is `(Tr T - Tr |T|)/2`. When the hopping across a mirror plane is a positive
semidefinite matrix `B`, the energy of `T` is at least the average of the energies of the two
configurations obtained by reflecting either half onto the other.

The proof goes through determinants. For `s > 0`, with `A' = A + i s`, `C' = C + i s`, `B = G²`
(`G = √B`), `X = G A'⁻¹ G` and `Y = G C'⁻¹ G`, the Schur complement and Sylvester's identity give

* `det ([[A, B], [B, C]] + i s) = det A' det C' det (1 - X Y)`,
* `det ([[A, B], [B, -A]] + i s) = det A' det (-A'†) det (1 + X X†)`,
* `det ([[-C, B], [B, C]] + i s) = det (-C'†) det C' det (1 + Y† Y)`,

and the Cauchy–Schwarz inequality for determinants (`Matrix.norm_det_one_sub_mul_sq_le`) gives
`|det (H₁ + i s)|² ≤ |det (H₂ + i s)| |det (H₃ + i s)|`. Since `|det (H + i s)|² = Π (λ² + s²)`
and `∫₀^∞ log (1 + λ²/s²) ds = π |λ|`, integrating the logarithm over `s` gives the inequality
for `Σ |λ|`.

## Main results

* `Matrix.IsHermitian.norm_det_add_I_smul_sq`: `|det (H + i s)|² = Π (λ_k² + s²)`.
* `Matrix.norm_det_reflection_sq_le`: the determinant inequality for every `s ≠ 0`.
* `Matrix.IsHermitian.pi_mul_sum_abs_eigenvalues`: `π Σ |λ_k| = ∫₀^∞ Σ log (1 + λ_k²/s²) ds`.
* `Matrix.sum_abs_eigenvalues_reflection_le`, `Matrix.trace_cfc_abs_reflection_le`: the
  reflection inequality for the trace norm.
-/

namespace Matrix

open Complex MeasureTheory Set
open scoped MatrixOrder ComplexOrder

section Shift

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `|det (H + i s)|² = Π_k (λ_k² + s²)` for Hermitian `H`. -/
theorem IsHermitian.norm_det_add_I_smul_sq {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (s : ℝ) :
    ‖(H + ((s : ℂ) * I) • (1 : Matrix ι ι ℂ)).det‖ ^ 2 =
      ∏ i, (hH.eigenvalues i ^ 2 + s ^ 2) := by
  have h := congrArg (Polynomial.eval (-((s : ℂ) * I))) hH.charpoly_eq
  rw [eval_charpoly, Polynomial.eval_prod] at h
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h
  have hM : H + ((s : ℂ) * I) • (1 : Matrix ι ι ℂ) = -(scalar ι (-((s : ℂ) * I)) - H) := by
    rw [scalar_apply, neg_sub, ← smul_one_eq_diagonal, neg_smul, sub_neg_eq_add]
  rw [hM, det_neg, h, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_prod,
    ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp
  ring

theorem IsHermitian.det_add_I_smul_ne_zero {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {s : ℝ}
    (hs : s ≠ 0) : (H + ((s : ℂ) * I) • (1 : Matrix ι ι ℂ)).det ≠ 0 := by
  intro h0
  have h := hH.norm_det_add_I_smul_sq s
  rw [h0, norm_zero, zero_pow two_ne_zero] at h
  exact (Finset.prod_pos fun i _ => by positivity : (0 : ℝ) < _).ne h

/-- For `s > 0`, `Σ_k log (1 + λ_k²/s²) = log |det (H + i s)|² - |ι| log s²`. -/
theorem IsHermitian.sum_log_one_add_sq_div_sq {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {s : ℝ}
    (hs : s ≠ 0) :
    ∑ i, Real.log (1 + hH.eigenvalues i ^ 2 / s ^ 2) =
      Real.log (‖(H + ((s : ℂ) * I) • (1 : Matrix ι ι ℂ)).det‖ ^ 2) -
        Fintype.card ι * Real.log (s ^ 2) := by
  have hs2 : 0 < s ^ 2 := by positivity
  rw [hH.norm_det_add_I_smul_sq, Real.log_prod (fun i _ => by positivity)]
  rw [← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show 1 + hH.eigenvalues i ^ 2 / s ^ 2 = (hH.eigenvalues i ^ 2 + s ^ 2) / s ^ 2 by
    field_simp; ring, Real.log_div (by positivity) hs2.ne']

/-- `π Σ_k |λ_k| = ∫₀^∞ Σ_k log (1 + λ_k²/s²) ds`. -/
theorem IsHermitian.pi_mul_sum_abs_eigenvalues {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    Real.pi * ∑ i, |hH.eigenvalues i| =
      ∫ s in Ioi 0, ∑ i, Real.log (1 + hH.eigenvalues i ^ 2 / s ^ 2) := by
  rw [integral_finsetSum _ fun i _ => Real.integrableOn_log_one_add_sq_div_sq _, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => (Real.integral_log_one_add_sq_div_sq _).symm

theorem IsHermitian.integrableOn_sum_log {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    IntegrableOn (fun s => ∑ i, Real.log (1 + hH.eigenvalues i ^ 2 / s ^ 2)) (Ioi 0) :=
  integrable_finsetSum _ fun _ _ => Real.integrableOn_log_one_add_sq_div_sq _

/-- `Tr |H| = Σ_k |λ_k|`, with `|H|` from the continuous functional calculus. -/
theorem IsHermitian.trace_cfc_abs {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    (cfc (fun x : ℝ => |x|) H).trace.re = ∑ i, |hH.eigenvalues i| := by
  rw [hH.trace_cfc hH.eigenvectorBasis (E := hH.eigenvalues) (fun k => by
    rw [hH.mulVec_eigenvectorBasis, RCLike.real_smul_eq_coe_smul (K := ℂ)]), Complex.re_sum]
  simp

end Shift

section Blocks

variable {k : Type*} [Fintype k] [DecidableEq k]

/-- `det [[P, G²], [G², Q]] = det P det Q det (1 - (G P⁻¹ G)(G Q⁻¹ G))`. -/
theorem det_fromBlocks_mul_self (P Q G : Matrix k k ℂ) (hP : IsUnit P.det) (hQ : IsUnit Q.det) :
    (fromBlocks P (G * G) (G * G) Q).det =
      P.det * Q.det * (1 - (G * P⁻¹ * G) * (G * Q⁻¹ * G)).det := by
  let _ := invertibleOfIsUnitDet P hP
  rw [det_fromBlocks₁₁, invOf_eq_nonsing_inv]
  have h : Q - G * G * P⁻¹ * (G * G) = Q * (1 - (Q⁻¹ * G) * (G * P⁻¹ * G * G)) := by
    simp only [mul_sub, mul_one, ← mul_assoc, mul_nonsing_inv Q hQ, one_mul]
  rw [h, det_mul, det_one_sub_mul_comm]
  have h2 : G * P⁻¹ * G * G * (Q⁻¹ * G) = G * P⁻¹ * G * (G * Q⁻¹ * G) := by
    simp only [mul_assoc]
  rw [h2]
  ring

/-- `(-Mᴴ)⁻¹ = -(M⁻¹)ᴴ`. -/
private lemma inv_neg_conjTranspose {M : Matrix k k ℂ} (hM : IsUnit M.det) :
    (-Mᴴ)⁻¹ = -(M⁻¹)ᴴ := by
  refine inv_eq_left_inv ?_
  rw [neg_mul_neg, ← conjTranspose_mul, mul_nonsing_inv M hM, conjTranspose_one]

omit [Fintype k] in
private lemma conj_shift {A : Matrix k k ℂ} (hA : A.IsHermitian) (s : ℝ) :
    -A + ((s : ℂ) * I) • (1 : Matrix k k ℂ) = -(A + ((s : ℂ) * I) • (1 : Matrix k k ℂ))ᴴ := by
  rw [conjTranspose_add, hA.eq, conjTranspose_smul, conjTranspose_one]
  have : star ((s : ℂ) * I) = -((s : ℂ) * I) := by
    rw [Complex.star_def, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
  rw [this, neg_smul, neg_add, neg_neg]

omit [Fintype k] in
private lemma fromBlocks_add_smul_one (A B C : Matrix k k ℂ) (z : ℂ) :
    fromBlocks A B B C + z • (1 : Matrix (k ⊕ k) (k ⊕ k) ℂ) =
      fromBlocks (A + z • 1) B B (C + z • 1) := by
  rw [← fromBlocks_one, fromBlocks_smul, fromBlocks_add]
  simp

private lemma isUnit_shift {A : Matrix k k ℂ} (hA : A.IsHermitian) {s : ℝ} (hs : s ≠ 0) :
    IsUnit (A + ((s : ℂ) * I) • (1 : Matrix k k ℂ)).det :=
  isUnit_iff_ne_zero.mpr (hA.det_add_I_smul_ne_zero hs)

private lemma isUnit_neg_conjTranspose {M : Matrix k k ℂ} (hM : IsUnit M.det) :
    IsUnit (-Mᴴ).det := by
  rw [det_neg, det_conjTranspose]
  exact (isUnit_one.neg.pow _).mul ((isUnit_iff_ne_zero.mpr
    (star_ne_zero.mpr (isUnit_iff_ne_zero.mp hM))))

private lemma norm_det_neg_conjTranspose (M : Matrix k k ℂ) : ‖(-Mᴴ).det‖ = ‖M.det‖ := by
  rw [det_neg, det_conjTranspose, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    norm_star]

end Blocks

section Reflection

variable {n : ℕ}

/-- **The determinant reflection inequality.** For Hermitian `A`, `C`, `B ≥ 0` and real `s ≠ 0`,
`|det (H(A, C) + i s)|² ≤ |det (H(A, -A) + i s)| |det (H(-C, C) + i s)|`,
where `H(A, C) = [[A, B], [B, C]]`. -/
theorem norm_det_reflection_sq_le {A B C : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian)
    (hC : C.IsHermitian) (hB : B.PosSemidef) {s : ℝ} (hs : s ≠ 0) :
    ‖(fromBlocks A B B C + ((s : ℂ) * I) • (1 : Matrix _ _ ℂ)).det‖ ^ 2 ≤
      ‖(fromBlocks A B B (-A) + ((s : ℂ) * I) • (1 : Matrix _ _ ℂ)).det‖ *
        ‖(fromBlocks (-C) B B C + ((s : ℂ) * I) • (1 : Matrix _ _ ℂ)).det‖ := by
  set z : ℂ := (s : ℂ) * I
  set G : Matrix (Fin n) (Fin n) ℂ := CFC.sqrt B
  have hG : G * G = B := CFC.sqrt_mul_sqrt_self B hB.nonneg
  have hGh : Gᴴ = G := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian.eq
  set A' := A + z • (1 : Matrix (Fin n) (Fin n) ℂ)
  set C' := C + z • (1 : Matrix (Fin n) (Fin n) ℂ)
  have hA' : IsUnit A'.det := isUnit_shift hA hs
  have hC' : IsUnit C'.det := isUnit_shift hC hs
  set X := G * A'⁻¹ * G
  set Y := G * C'⁻¹ * G
  -- the three determinants
  have h1 : (fromBlocks A B B C + z • (1 : Matrix _ _ ℂ)).det =
      A'.det * C'.det * (1 - X * Y).det := by
    rw [fromBlocks_add_smul_one, ← hG]
    exact det_fromBlocks_mul_self _ _ _ hA' hC'
  have h2 : (fromBlocks A B B (-A) + z • (1 : Matrix _ _ ℂ)).det =
      A'.det * (-A'ᴴ).det * (1 + X * Xᴴ).det := by
    rw [fromBlocks_add_smul_one, conj_shift hA, ← hG,
      det_fromBlocks_mul_self _ _ _ hA' (isUnit_neg_conjTranspose hA'), inv_neg_conjTranspose hA']
    congr 2
    simp only [X, conjTranspose_mul, hGh, mul_neg, neg_mul, sub_neg_eq_add, mul_assoc]
  have h3 : (fromBlocks (-C) B B C + z • (1 : Matrix _ _ ℂ)).det =
      (-C'ᴴ).det * C'.det * (1 + Yᴴ * Y).det := by
    rw [fromBlocks_add_smul_one, conj_shift hC, ← hG,
      det_fromBlocks_mul_self _ _ _ (isUnit_neg_conjTranspose hC') hC', inv_neg_conjTranspose hC']
    congr 2
    simp only [Y, conjTranspose_mul, hGh, mul_neg, neg_mul, sub_neg_eq_add, mul_assoc]
  rw [h1, h2, h3]
  simp only [norm_mul, norm_det_neg_conjTranspose]
  have hcs := norm_det_one_sub_mul_sq_le X Y
  have hre : (1 + X * Xᴴ).det.re * (1 + Yᴴ * Y).det.re ≤
      ‖(1 + X * Xᴴ).det‖ * ‖(1 + Yᴴ * Y).det‖ :=
    (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_mul (abs_re_le_norm _) (abs_re_le_norm _) (abs_nonneg _) (norm_nonneg _))
  have hfin := hcs.trans hre
  have ha := norm_nonneg A'.det
  have hc := norm_nonneg C'.det
  calc (‖A'.det‖ * ‖C'.det‖ * ‖(1 - X * Y).det‖) ^ 2
      = (‖A'.det‖ ^ 2 * ‖C'.det‖ ^ 2) * ‖(1 - X * Y).det‖ ^ 2 := by ring
    _ ≤ (‖A'.det‖ ^ 2 * ‖C'.det‖ ^ 2) * (‖(1 + X * Xᴴ).det‖ * ‖(1 + Yᴴ * Y).det‖) :=
        mul_le_mul_of_nonneg_left hfin (by positivity)
    _ = ‖A'.det‖ * ‖A'.det‖ * ‖(1 + X * Xᴴ).det‖ *
          (‖C'.det‖ * ‖C'.det‖ * ‖(1 + Yᴴ * Y).det‖) := by ring

/-- **Reflection inequality for the trace norm**, in terms of eigenvalues. -/
theorem sum_abs_eigenvalues_reflection_le {A B C : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (hC : C.IsHermitian) (hB : B.PosSemidef) :
    2 * ∑ i, |(hA.fromBlocks hB.isHermitian hC).eigenvalues i| ≤
      ∑ i, |(hA.fromBlocks hB.isHermitian hA.neg).eigenvalues i| +
        ∑ i, |(hC.neg.fromBlocks hB.isHermitian hC).eigenvalues i| := by
  set h1 := hA.fromBlocks hB.isHermitian hC
  set h2 := hA.fromBlocks hB.isHermitian hA.neg
  set h3 := hC.neg.fromBlocks hB.isHermitian hC
  -- pointwise inequality of the integrands
  have hpt : ∀ s ∈ Ioi (0 : ℝ),
      2 * ∑ i, Real.log (1 + h1.eigenvalues i ^ 2 / s ^ 2) ≤
        ∑ i, Real.log (1 + h2.eigenvalues i ^ 2 / s ^ 2) +
          ∑ i, Real.log (1 + h3.eigenvalues i ^ 2 / s ^ 2) := by
    intro s hs
    have hs0 : s ≠ 0 := (mem_Ioi.mp hs).ne'
    rw [h1.sum_log_one_add_sq_div_sq hs0, h2.sum_log_one_add_sq_div_sq hs0,
      h3.sum_log_one_add_sq_div_sq hs0]
    set d1 := ‖(fromBlocks A B B C + ((s : ℂ) * I) • (1 : Matrix _ _ ℂ)).det‖
    set d2 := ‖(fromBlocks A B B (-A) + ((s : ℂ) * I) • (1 : Matrix _ _ ℂ)).det‖
    set d3 := ‖(fromBlocks (-C) B B C + ((s : ℂ) * I) • (1 : Matrix _ _ ℂ)).det‖
    have hd1 : 0 < d1 := norm_pos_iff.mpr (h1.det_add_I_smul_ne_zero hs0)
    have hd2 : 0 < d2 := norm_pos_iff.mpr (h2.det_add_I_smul_ne_zero hs0)
    have hd3 : 0 < d3 := norm_pos_iff.mpr (h3.det_add_I_smul_ne_zero hs0)
    have hineq : d1 ^ 2 ≤ d2 * d3 := norm_det_reflection_sq_le hA hC hB hs0
    have hlog : 2 * Real.log (d1 ^ 2) ≤ Real.log (d2 ^ 2) + Real.log (d3 ^ 2) := by
      rw [← Real.log_mul (by positivity) (by positivity),
        show 2 * Real.log (d1 ^ 2) = Real.log ((d1 ^ 2) ^ 2) by rw [Real.log_pow]; norm_num]
      exact Real.log_le_log (by positivity) (by nlinarith [hineq, sq_nonneg (d1 ^ 2)])
    linarith
  have hint : ∫ s in Ioi 0, 2 * ∑ i, Real.log (1 + h1.eigenvalues i ^ 2 / s ^ 2) ≤
      ∫ s in Ioi 0, (∑ i, Real.log (1 + h2.eigenvalues i ^ 2 / s ^ 2) +
        ∑ i, Real.log (1 + h3.eigenvalues i ^ 2 / s ^ 2)) :=
    setIntegral_mono_on (h1.integrableOn_sum_log.const_mul 2)
      (h2.integrableOn_sum_log.add h3.integrableOn_sum_log) measurableSet_Ioi hpt
  rw [integral_const_mul, integral_add h2.integrableOn_sum_log h3.integrableOn_sum_log,
    ← h1.pi_mul_sum_abs_eigenvalues, ← h2.pi_mul_sum_abs_eigenvalues,
    ← h3.pi_mul_sum_abs_eigenvalues] at hint
  have hpi := Real.pi_pos
  nlinarith

/-- **Reflection inequality for the trace norm.** For Hermitian `A`, `C` and `B ≥ 0`,
`2 Tr |[[A, B], [B, C]]| ≤ Tr |[[A, B], [B, -A]]| + Tr |[[-C, B], [B, C]]|`. -/
theorem trace_cfc_abs_reflection_le {A B C : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (hC : C.IsHermitian) (hB : B.PosSemidef) :
    2 * (cfc (fun x : ℝ => |x|) (fromBlocks A B B C)).trace.re ≤
      (cfc (fun x : ℝ => |x|) (fromBlocks A B B (-A))).trace.re +
        (cfc (fun x : ℝ => |x|) (fromBlocks (-C) B B C)).trace.re := by
  rw [(hA.fromBlocks hB.isHermitian hC).trace_cfc_abs,
    (hA.fromBlocks hB.isHermitian hA.neg).trace_cfc_abs,
    (hC.neg.fromBlocks hB.isHermitian hC).trace_cfc_abs]
  exact sum_abs_eigenvalues_reflection_le hA hC hB

end Reflection

end Matrix
