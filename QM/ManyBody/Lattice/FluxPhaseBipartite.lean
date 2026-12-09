/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.ManyBody.Lattice.FluxPhase

/-!
# Flux and energy for bipartite hopping matrices

For the hopping block `B`, the negative levels of the bipartite Hamiltonian sum to
minus the sum of the square roots of the eigenvalues of its row Gram matrix.

## Main results

* `fermiSeaEnergy_twoRows` expresses the energy using the trace and determinant of a
  two-row Gram matrix, including singular matrices.
-/

open Matrix Complex MeasureTheory Set
open scoped MatrixOrder ComplexOrder

namespace QM.ManyBody

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- Hermitian hopping Hamiltonian on the two sublattices. -/
def bipartiteHop (B : Matrix m n ℂ) : Matrix (m ⊕ n) (m ⊕ n) ℂ :=
  fromBlocks 0 B Bᴴ 0

omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
private lemma bipartiteHop_hermitian (B : Matrix m n ℂ) : (bipartiteHop B).IsHermitian :=
  isHermitian_zero.fromBlocks rfl isHermitian_zero

private lemma det_one_add_smul_hermitian {A : Matrix m m ℂ} (h : A.IsHermitian) (c : ℂ) :
    (1 + c • A).det = ∏ i, (1 + c * (h.eigenvalues i : ℂ)) := by
  let f := Unitary.conjStarAlgAut ℂ _ h.eigenvectorUnitary
  have he : A = f (diagonal (RCLike.ofReal ∘ h.eigenvalues)) := h.spectral_theorem
  conv_lhs => rw [he, ← map_smul, ← map_one f, ← map_add, det_map]
  rw [← diagonal_one, ← diagonal_smul, diagonal_add, det_diagonal]
  rfl

private lemma det_bipartite_normalized (B : Matrix m n ℂ) (c : ℂ) :
    (1 + c • bipartiteHop B).det = (1 - (c * c) • (B * Bᴴ)).det := by
  have he : 1 + c • bipartiteHop B =
      fromBlocks 1 (c • B) (c • Bᴴ) 1 := by
    conv_lhs => rw [← fromBlocks_one (l := m) (m := n)]
    rw [bipartiteHop, fromBlocks_smul, fromBlocks_add]
    simp
  rw [he, det_fromBlocks_one₂₂, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

private lemma normalized_log (B : Matrix m n ℂ) {s : ℝ} (hs : 0 < s) :
    let h := bipartiteHop_hermitian B
    ∑ i, Real.log (1 + h.eigenvalues i ^ 2 / s ^ 2) =
      2 * Real.log ‖(1 + (((s ^ 2)⁻¹ : ℝ) : ℂ) • (B * Bᴴ)).det‖ := by
  let h := bipartiteHop_hermitian B
  let c : ℂ := I / s
  have hsq : c * c = -(((s ^ 2)⁻¹ : ℝ) : ℂ) := by
    dsimp [c]; push_cast; field_simp; linear_combination I_mul_I
  have hdet := det_bipartite_normalized B c
  rw [hsq, neg_smul, sub_neg_eq_add, det_one_add_smul_hermitian h] at hdet
  have factor (r : ℝ) : ‖1 + c * (r : ℂ)‖ ^ 2 = 1 + r ^ 2 / s ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [c, div_eq_mul_inv, mul_comm, mul_left_comm]
    field_simp
  change _ = 2 * Real.log _
  rw [← hdet, norm_prod, ← Nat.cast_ofNat (R := ℝ) (n := 2), ← Real.log_pow,
    ← Finset.prod_pow, Real.log_prod]
  · exact Finset.sum_congr rfl fun i _ => congrArg Real.log (factor _).symm
  · intro i _
    rw [factor]
    positivity

/-- A pointwise comparison of normalized Gram determinants bounds the half-filled energy. -/
theorem fermiSeaEnergy_le_of_gram_det (B C : Matrix m n ℂ)
    (hBC : ∀ r : ℝ, 0 < r →
      ‖(1 + (r : ℂ) • (B * Bᴴ)).det‖ ≤ ‖(1 + (r : ℂ) • (C * Cᴴ)).det‖) :
    fermiSeaEnergy (bipartiteHop C) ≤ fermiSeaEnergy (bipartiteHop B) := by
  let h := bipartiteHop_hermitian B
  let g := bipartiteHop_hermitian C
  have hz (D : Matrix m n ℂ) : (bipartiteHop D).trace = 0 := by
    simp [bipartiteHop, trace, Fintype.sum_sum_type]
  have hpt : ∀ s ∈ Ioi (0 : ℝ), (∑ i, Real.log (1 + h.eigenvalues i ^ 2 / s ^ 2)) ≤
      ∑ i, Real.log (1 + g.eigenvalues i ^ 2 / s ^ 2) := by
    intro s hs
    rw [normalized_log B hs, normalized_log C hs]
    have hpos : (1 + (((s ^ 2)⁻¹ : ℝ) : ℂ) • (B * Bᴴ)).PosDef := by
      exact (PosDef.one (R := ℂ)).add_posSemidef
        ((posSemidef_self_mul_conjTranspose B).smul (by exact_mod_cast
          (show 0 ≤ (s ^ 2)⁻¹ by positivity)))
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (norm_pos_iff.mpr hpos.det_pos.ne')
      (hBC _ (by have := mem_Ioi.mp hs; positivity))) (by norm_num)
  have hi := setIntegral_mono_on h.integrableOn_sum_log g.integrableOn_sum_log measurableSet_Ioi hpt
  rw [← h.pi_mul_sum_abs_eigenvalues, ← g.pi_mul_sum_abs_eigenvalues] at hi
  rw [fermiSeaEnergy_eq g, fermiSeaEnergy_eq h, g.trace_cfc_abs, h.trace_cfc_abs, hz, hz]
  linarith [le_of_mul_le_mul_left hi Real.pi_pos]

/-- The two rectangular sublattices may have different sizes and the Gram matrix may be singular. -/
theorem fermiSeaEnergy_bipartite (B : Matrix m n ℂ) :
    fermiSeaEnergy (bipartiteHop B) =
      -∑ i, Real.sqrt ((posSemidef_self_mul_conjTranspose B).1.eigenvalues i) := by
  let h := bipartiteHop_hermitian B
  let p := posSemidef_self_mul_conjTranspose B
  let a := fun i => Real.sqrt (p.1.eigenvalues i)
  have hpt (s : ℝ) (hs : 0 < s) :
      ∑ i, Real.log (1 + h.eigenvalues i ^ 2 / s ^ 2) =
      2 * ∑ i, Real.log (1 + (a i) ^ 2 / s ^ 2) := by
    rw [normalized_log B hs, det_one_add_smul_hermitian p.1, norm_prod, Real.log_prod]
    · congr 1
      apply Finset.sum_congr rfl
      intro i _
      have hn := p.eigenvalues_nonneg i
      apply congrArg Real.log
      rw [show (a i) ^ 2 = _ from Real.sq_sqrt (p.eigenvalues_nonneg i)]
      rw [← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      ring
    · intro i _
      rw [← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real]
      have := p.eigenvalues_nonneg i
      exact (abs_pos.mpr (by positivity)).ne'
  have hi := setIntegral_congr_fun (μ := volume) (s := Ioi (0 : ℝ)) measurableSet_Ioi
    (f := fun s => ∑ i, Real.log (1 + h.eigenvalues i ^ 2 / s ^ 2))
    (g := fun s => 2 * ∑ i, Real.log (1 + (a i) ^ 2 / s ^ 2)) (fun s hs => hpt s hs)
  rw [← h.pi_mul_sum_abs_eigenvalues, integral_const_mul, integral_finsetSum _
    (fun i _ => Real.integrableOn_log_one_add_sq_div_sq (a i))] at hi
  simp_rw [Real.integral_log_one_add_sq_div_sq,
    (show ∀ i, |a i| = a i from fun i => abs_of_nonneg (Real.sqrt_nonneg _))] at hi
  rw [← Finset.mul_sum] at hi
  rw [fermiSeaEnergy_eq h, h.trace_cfc_abs]
  have hz : (bipartiteHop B).trace = 0 := by simp [bipartiteHop, trace, Fintype.sum_sum_type]
  rw [hz, zero_re, zero_sub]
  change _ = -∑ i, a i
  have := Real.pi_ne_zero
  have he : ∑ i, |h.eigenvalues i| = 2 * ∑ i, a i := by
    apply mul_left_cancel₀ this
    linarith only [hi]
  rw [he]
  ring

/-- Two-row bipartite energy in terms of just the trace and determinant of the row Gram matrix. -/
theorem fermiSeaEnergy_twoRows (B : Matrix (Fin 2) n ℂ) :
    fermiSeaEnergy (bipartiteHop B) =
      -Real.sqrt ((B * Bᴴ).trace.re + 2 * Real.sqrt (B * Bᴴ).det.re) := by
  let p := posSemidef_self_mul_conjTranspose B
  let e := p.1.eigenvalues
  have h₀ : 0 ≤ e 0 := p.eigenvalues_nonneg 0
  have h₁ : 0 ≤ e 1 := p.eigenvalues_nonneg 1
  have ht : (B * Bᴴ).trace.re = e 0 + e 1 := by
    simpa [e, Fin.sum_univ_two] using congrArg Complex.re p.1.trace_eq_sum_eigenvalues
  have hd : (B * Bᴴ).det.re = e 0 * e 1 := by
    simpa [e, Fin.prod_univ_two, ← Complex.ofReal_mul] using
      congrArg Complex.re p.1.det_eq_prod_eigenvalues
  rw [fermiSeaEnergy_bipartite, Fin.sum_univ_two, ht, hd, Real.sqrt_mul h₀]
  change -(√(e 0) + √(e 1)) = _
  congr 1
  symm
  apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).2
  nlinarith [Real.sq_sqrt h₀, Real.sq_sqrt h₁]

/-- The two squares in the three-path embedding of `K₂,₃` both have flux π. -/
def thetaCanonical : Matrix (Fin 2) (Fin 3) ℂ := !![1, 1, 1; 3, -4, 5]

/-- A phase assignment with the same hopping moduli and orthogonal rows. -/
def thetaTrial : Matrix (Fin 2) (Fin 3) ℂ := !![1, 1, 1; 3, 4 * I, -3 - 4 * I]

/-- The oriented hopping products around the two bounded faces of the chosen embedding
are negative real numbers, so both faces carry flux π. -/
theorem theta_face_products :
    let face := fun j k => thetaCanonical 0 j * star (thetaCanonical 1 j) *
      thetaCanonical 1 k * star (thetaCanonical 0 k)
    face 0 1 = -12 ∧ face 1 2 = -20 := by
  norm_num [thetaCanonical]

theorem theta_same_moduli (i : Fin 2) (j : Fin 3) :
    ‖thetaTrial i j‖ = ‖thetaCanonical i j‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  fin_cases i <;> fin_cases j <;> norm_num [thetaTrial, thetaCanonical, Complex.sq_norm,
    Complex.normSq_apply, Complex.mul_re, Complex.mul_im]

/-- Both bounded faces have four edges, yet imposing π on each strictly raises the energy. -/
theorem theta_flux_counterexample :
    fermiSeaEnergy (bipartiteHop thetaTrial) < fermiSeaEnergy (bipartiteHop thetaCanonical) := by
  have hc : thetaCanonical * thetaCanonicalᴴ = !![3, 4; 4, 50] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [thetaCanonical, vecMul, dotProduct, Fin.sum_univ_three, Complex.ext_iff,
        Complex.mul_re, Complex.mul_im]
  have ht : thetaTrial * thetaTrialᴴ = !![3, 0; 0, 50] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [thetaTrial, vecMul, dotProduct, mul_apply, Fin.sum_univ_three, Complex.ext_iff,
        Complex.mul_re, Complex.mul_im]
  rw [fermiSeaEnergy_twoRows, fermiSeaEnergy_twoRows, hc, ht]
  norm_num [trace, Fin.sum_univ_two, det_fin_two, Complex.mul_re, Complex.mul_im]
  gcongr
  norm_num

/-- Gauge-fixed square with a pendant edge of modulus `p`. The sole cycle phase is `w`. -/
def pendantBlock (a b c d p : ℝ) (w : ℂ) : Matrix (Fin 2) (Fin 3) ℂ :=
  !![(a : ℂ), b, p; c, d * w, 0]

private lemma pendant_invariants (a b c d p : ℝ) {w : ℂ} (hw : ‖w‖ = 1) :
    let B := pendantBlock a b c d p w
    (B * Bᴴ).trace.re = a ^ 2 + b ^ 2 + p ^ 2 + c ^ 2 + d ^ 2 ∧
    (B * Bᴴ).det.re = (a * d) ^ 2 + (b * c) ^ 2 + p ^ 2 * (c ^ 2 + d ^ 2) -
      2 * a * b * c * d * w.re := by
  have hn : w.re * w.re + w.im * w.im = 1 := by
    simp [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hw]
  constructor
  · simp [pendantBlock, trace, Fin.sum_univ_two, Fin.sum_univ_three, vecMul, dotProduct,
      Complex.mul_re, Complex.mul_im]
    linear_combination d ^ 2 * hn
  · simp [pendantBlock, det_fin_two, Fin.sum_univ_three, vecMul, dotProduct,
      Complex.mul_re, Complex.mul_im]
    linear_combination (a ^ 2 + p ^ 2) * d ^ 2 * hn

/-- For arbitrary positive square hoppings, equality with π flux forces the same cycle phase. -/
theorem pendant_flux_minimum {a b c d p : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) {w : ℂ} (hw : ‖w‖ = 1) :
    let E := fun phase => fermiSeaEnergy (bipartiteHop (pendantBlock a b c d p phase))
    E (-1) ≤ E w ∧ (E (-1) = E w ↔ w = -1) := by
  have hn : w.re * w.re + w.im * w.im = 1 := by
    simp [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hw]
  have hr : -1 ≤ w.re := by simpa [hw] using (abs_le.mp (Complex.abs_re_le_norm w)).1
  have hpos : 0 < 2 * a * b * c * d := by positivity
  obtain ⟨tw, dw⟩ := pendant_invariants a b c d p hw
  obtain ⟨tπ, dπ⟩ := pendant_invariants a b c d p (w := -1) (by simp)
  have dn (u : ℂ) : 0 ≤ ((pendantBlock a b c d p u) * (pendantBlock a b c d p u)ᴴ).det.re :=
    (Complex.nonneg_iff.mp (posSemidef_self_mul_conjTranspose _).det_nonneg).1
  dsimp only
  simp only [fermiSeaEnergy_twoRows, tw, tπ, neg_le_neg_iff, neg_inj]
  have hle : ((pendantBlock a b c d p w) * (pendantBlock a b c d p w)ᴴ).det.re ≤
      ((pendantBlock a b c d p (-1)) * (pendantBlock a b c d p (-1))ᴴ).det.re := by
    rw [dw, dπ]; simp; nlinarith [mul_nonneg hpos.le (show 0 ≤ w.re + 1 by linarith)]
  refine ⟨by gcongr, ⟨fun h => ?_, by rintro rfl; rfl⟩⟩
  have hi := (Real.sqrt_inj (by positivity) (by positivity)).mp h
  have he' : Real.sqrt ((pendantBlock a b c d p (-1) * (pendantBlock a b c d p (-1))ᴴ).det.re) =
      Real.sqrt ((pendantBlock a b c d p w * (pendantBlock a b c d p w)ᴴ).det.re) := by linarith
  have heq := (Real.sqrt_inj (dn _) (dn _)).mp he'
  rw [dw, dπ] at heq
  simp only [Complex.neg_re, Complex.one_re] at heq
  have hreal : w.re = -1 := by
    apply mul_left_cancel₀ hpos.ne'
    linarith only [heq]
  apply Complex.ext
  · simpa using hreal
  · rw [hreal] at hn
    simp
    nlinarith [sq_nonneg w.im]

end QM.ManyBody
