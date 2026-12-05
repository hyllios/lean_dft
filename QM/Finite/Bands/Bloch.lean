/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Bloch's theorem and k-point sampling

A tight-binding Hamiltonian on a periodic lattice has cells indexed by a finite abelian group
`G`, for example `(ℤ/L)ᵈ`, and orbitals indexed by a finite type `m`. When it commutes with lattice
translations, the discrete Fourier transform block-diagonalizes it. The blocks are indexed by
the characters `ψ` of `G`, which are the k-points `R ↦ e^{ik·R}` of the grid. The block at `ψ`
is the Bloch matrix `h(ψ)_ij = Σ_S ψ(S) H_{(0,i),(S,j)}`, which reads `Σ_R e^{ik·R} H_{0R}`.

As a consequence `tr f(H) = Σ_ψ tr f(h(ψ))` for every function `f` of a Hermitian `H`. A
calculation on the whole supercell at Γ equals the calculation on the `|G|`-point k-grid.

## Main results

* `mul_blochMatrix` is Bloch's theorem `H F = F ⊕_ψ h(ψ)` for the Fourier matrix `F`.
* `blochMatrix_conjTranspose_mul` and `blochMatrix_mul_conjTranspose` show that the Fourier
  matrix is unitary.
* `blochMatrix_conj` gives the block diagonalization `Fᴴ H F = ⊕_ψ h(ψ)`.
* `mulVec_blochWave` states Bloch's theorem for Bloch waves.
* `trace_cfc_eq_sum` is the supercell–k-grid identity `tr f(H) = Σ_ψ tr f(h(ψ))`.
* `trace_cfc_eq_sum_kGrid` writes it on `(ℤ/L)ᵈ` as a sum over the grid `k ∈ (ℤ/L)ᵈ` with the
  phases `e^{2πi k·R/L}`.
-/

namespace QM.Finite

open Matrix Finset

variable {G : Type*} [AddCommGroup G] [Fintype G]
variable {m : Type*} [Fintype m] [DecidableEq m]

/-- Distinct characters are orthogonal on the group. -/
lemma sum_star_mul_addChar (ψ ψ' : AddChar G ℂ) :
    ∑ R, star (ψ R) * ψ' R = if ψ = ψ' then (Fintype.card G : ℂ) else 0 := by
  have h : ∀ R, star (ψ R) * ψ' R = (ψ⁻¹ * ψ') R := fun R => by
    rw [mul_apply, AddChar.inv_apply, AddChar.map_neg_eq_conj]; rfl
  simp_rw [h]
  classical
  rw [AddChar.sum_eq_ite]
  congr 1
  rw [← AddChar.one_eq_zero, inv_mul_eq_one]

/-- Distinct group elements are orthogonal on the characters. -/
lemma sum_addChar_mul_star [DecidableEq G] (R R' : G) :
    ∑ ψ : AddChar G ℂ, ψ R * star (ψ R') = if R = R' then (Fintype.card G : ℂ) else 0 := by
  have h : ∀ ψ : AddChar G ℂ, ψ R * star (ψ R') = ψ (R - R') := fun ψ => by
    rw [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj]; rfl
  simp_rw [h, AddChar.sum_apply_eq_ite, sub_eq_zero]

/-- A Hamiltonian on `G × m` commutes with lattice translations. -/
def IsTranslationInvariant (H : Matrix (G × m) (G × m) ℂ) : Prop :=
  ∀ a R R' i j, H (R + a, i) (R' + a, j) = H (R, i) (R', j)

/-- The Bloch matrix at the k-point `ψ`, `h(ψ)_ij = Σ_S ψ(S) H_{(0,i),(S,j)}`. -/
def blochBlock (H : Matrix (G × m) (G × m) ℂ) (ψ : AddChar G ℂ) : Matrix m m ℂ :=
  fun i j => ∑ S, ψ S * H (0, i) (S, j)

/-- The normalization `|G|^{-1/2}`. -/
noncomputable def blochNorm (G : Type*) [Fintype G] : ℂ := ((Real.sqrt (Fintype.card G) : ℝ) : ℂ)⁻¹

lemma blochNorm_sq (G : Type*) [Fintype G] :
    star (blochNorm G) * blochNorm G = (Fintype.card G : ℂ)⁻¹ := by
  have hpos : (0 : ℝ) ≤ Fintype.card G := Nat.cast_nonneg _
  rw [blochNorm, star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
    Real.mul_self_sqrt hpos]
  push_cast; rfl

/-- The Fourier matrix. Its column `(j, ψ)` is the Bloch wave `|G|^{-1/2} ψ(R)` on orbital `j`. -/
noncomputable def blochMatrix (G m : Type*) [AddCommGroup G] [Fintype G] [DecidableEq m] :
    Matrix (G × m) (m × AddChar G ℂ) ℂ :=
  fun p q => if p.2 = q.1 then blochNorm G * q.2 p.1 else 0

/-- **Bloch's theorem.** A translation-invariant Hamiltonian maps each Bloch wave to a Bloch wave
with the same k-point, `H F = F ⊕_ψ h(ψ)`. -/
theorem mul_blochMatrix {H : Matrix (G × m) (G × m) ℂ} (hH : IsTranslationInvariant H) :
    H * blochMatrix G m = blochMatrix G m * blockDiagonal (blochBlock H) := by
  ext ⟨R, i⟩ ⟨j, ψ⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, blochMatrix, blockDiagonal_apply,
    blochBlock, mul_ite, mul_zero, ite_mul, zero_mul]
  simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.addLeft (-R)) _ _ fun R' => ?_
  simp only [Equiv.coe_addLeft]
  have h1 := hH (-R) R R' i j
  rw [add_neg_cancel, show R' + -R = -R + R' by abel] at h1
  rw [← h1]
  conv_lhs => rw [show R' = R + (-R + R') by abel]
  rw [AddChar.map_add_eq_mul, add_neg_cancel_left]
  ring

/-- The Fourier matrix is unitary. -/
theorem blochMatrix_conjTranspose_mul :
    (blochMatrix G m)ᴴ * blochMatrix G m = 1 := by
  ext ⟨j, ψ⟩ ⟨j', ψ'⟩
  by_cases hj : j = j'
  · subst hj
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, conjTranspose_apply, blochMatrix,
      Matrix.one_apply, Prod.mk.injEq, true_and, apply_ite star, star_zero, ite_mul, zero_mul,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, star_mul']
    calc ∑ R, star (blochNorm G) * star (ψ R) * (blochNorm G * ψ' R)
        = star (blochNorm G) * blochNorm G * ∑ R, star (ψ R) * ψ' R := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by
          rw [sum_star_mul_addChar, blochNorm_sq]
          split_ifs <;> simp [Fintype.card_ne_zero]
  · simp [Matrix.mul_apply, Fintype.sum_prod_type, blochMatrix, hj,
      apply_ite star, ite_mul, mul_ite, Ne.symm hj]

theorem blochMatrix_mul_conjTranspose [DecidableEq G] :
    blochMatrix G m * (blochMatrix G m)ᴴ = 1 := by
  ext ⟨R, i⟩ ⟨R', i'⟩
  by_cases hi : i = i'
  · subst hi
    simp only [Matrix.mul_apply, Fintype.sum_prod_type_right, conjTranspose_apply, blochMatrix,
      Matrix.one_apply, Prod.mk.injEq, and_true, apply_ite star, star_zero, ite_mul, zero_mul,
      mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, star_mul']
    calc ∑ ψ : AddChar G ℂ, blochNorm G * ψ R * (star (blochNorm G) * star (ψ R'))
        = star (blochNorm G) * blochNorm G * ∑ ψ : AddChar G ℂ, ψ R * star (ψ R') := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by
          rw [sum_addChar_mul_star, blochNorm_sq]
          split_ifs <;> simp [Fintype.card_ne_zero]
  · simp [Matrix.mul_apply, Fintype.sum_prod_type, blochMatrix, hi, apply_ite star, ite_mul,
      mul_ite]

/-- **Block diagonalization.** `Fᴴ H F = ⊕_ψ h(ψ)`. -/
theorem blochMatrix_conj {H : Matrix (G × m) (G × m) ℂ}
    (hH : IsTranslationInvariant H) :
    (blochMatrix G m)ᴴ * H * blochMatrix G m = blockDiagonal (blochBlock H) := by
  rw [Matrix.mul_assoc, mul_blochMatrix hH, ← Matrix.mul_assoc, blochMatrix_conjTranspose_mul,
    Matrix.one_mul]

theorem eq_blochMatrix_conj {H : Matrix (G × m) (G × m) ℂ}
    (hH : IsTranslationInvariant H) :
    H = blochMatrix G m * blockDiagonal (blochBlock H) * (blochMatrix G m)ᴴ := by
  classical
  rw [← mul_blochMatrix hH, Matrix.mul_assoc, blochMatrix_mul_conjTranspose, Matrix.mul_one]

/-- The Bloch wave `R, i ↦ ψ(R) vᵢ`. -/
def blochWave (ψ : AddChar G ℂ) (v : m → ℂ) : G × m → ℂ := fun p => ψ p.1 * v p.2

omit [DecidableEq m] in
/-- **Bloch's theorem for Bloch waves.** `H (ψ ⊗ v) = ψ ⊗ h(ψ) v`. In particular an eigenvector
of `h(ψ)` gives an eigenvector of `H` with the same eigenvalue. -/
theorem mulVec_blochWave {H : Matrix (G × m) (G × m) ℂ} (hH : IsTranslationInvariant H)
    (ψ : AddChar G ℂ) (v : m → ℂ) :
    H *ᵥ blochWave ψ v = blochWave ψ (blochBlock H ψ *ᵥ v) := by
  ext ⟨R, i⟩
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, blochWave, blochBlock, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ (α := m))]
  refine Fintype.sum_equiv (Equiv.addLeft (-R)) _ _ fun R' => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Equiv.coe_addLeft]
  have h1 := hH (-R) R R' i j
  rw [add_neg_cancel, show R' + -R = -R + R' by abel] at h1
  rw [← h1]
  conv_lhs => rw [show R' = R + (-R + R') by abel]
  rw [AddChar.map_add_eq_mul, add_neg_cancel_left]
  ring

/-! ### Functions of the Hamiltonian and k-point sums -/

omit [Fintype m] [DecidableEq m] in
/-- The Bloch matrices of a Hermitian translation-invariant Hamiltonian are Hermitian. -/
theorem blochBlock_isHermitian [Finite m] {H : Matrix (G × m) (G × m) ℂ}
    (hT : IsTranslationInvariant H) (hH : H.IsHermitian) (ψ : AddChar G ℂ) :
    (blochBlock H ψ).IsHermitian := by
  cases nonempty_fintype m
  classical
  have hB : (blockDiagonal (blochBlock H)).IsHermitian := by
    rw [← blochMatrix_conj hT]
    exact isHermitian_conjTranspose_mul_mul _ hH
  have h := hB.eq
  rw [blockDiagonal_conjTranspose] at h
  exact congrFun (blockDiagonal_injective h) ψ

open Polynomial in
lemma aeval_unitary_conj {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]
    (F : Matrix n p ℂ) (hF1 : Fᴴ * F = 1) (hF2 : F * Fᴴ = 1) (B : Matrix p p ℂ) (q : ℝ[X]) :
    aeval (F * B * Fᴴ) q = F * aeval B q * Fᴴ := by
  have hpow : ∀ k : ℕ, (F * B * Fᴴ) ^ k = F * B ^ k * Fᴴ := by
    intro k
    induction k with
    | zero => simp [hF2]
    | succ k ih =>
      rw [pow_succ, ih, pow_succ]
      calc F * B ^ k * Fᴴ * (F * B * Fᴴ) = F * B ^ k * (Fᴴ * F) * B * Fᴴ := by
            simp only [Matrix.mul_assoc]
        _ = F * (B ^ k * B) * Fᴴ := by rw [hF1, Matrix.mul_one, Matrix.mul_assoc F]
  simp only [aeval_eq_sum_range, hpow, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
    Matrix.smul_mul]

open Polynomial in
lemma aeval_blockDiagonal {n o : Type*} [Fintype n] [DecidableEq n] [Fintype o] [DecidableEq o]
    (M : o → Matrix n n ℂ) (q : ℝ[X]) :
    aeval (blockDiagonal M) q = blockDiagonal fun k => aeval (M k) q := by
  simp only [aeval_eq_sum_range]
  rw [show (fun k => ∑ i ∈ Finset.range (q.natDegree + 1), q.coeff i • M k ^ i) =
      ∑ i ∈ Finset.range (q.natDegree + 1), q.coeff i • M ^ i from by
    ext k : 1; simp [Finset.sum_apply]]
  calc _ = ∑ i ∈ Finset.range (q.natDegree + 1), blockDiagonal (q.coeff i • M ^ i) :=
        Finset.sum_congr rfl fun i _ => by rw [blockDiagonal_smul, blockDiagonal_pow]
    _ = _ := (map_sum (blockDiagonalAddMonoidHom n n o ℂ) _ _).symm

open Polynomial in
/-- On a finite set containing the eigenvalues, a function of a Hermitian matrix is the
interpolating polynomial of the matrix. -/
lemma cfc_eq_aeval_interpolate {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
    (hA : A.IsHermitian) (f : ℝ → ℝ) {s : Finset ℝ} (hs : ∀ i, hA.eigenvalues i ∈ s) :
    cfc f A = aeval A (Lagrange.interpolate s id f) := by
  have hAsa : IsSelfAdjoint A := hA
  rw [← cfc_polynomial _ A]
  refine cfc_congr ?_
  rw [hA.spectrum_real_eq_range_eigenvalues]
  rintro - ⟨i, rfl⟩
  exact (Lagrange.eval_interpolate_at_node f (Set.injOn_id _) (hs i)).symm

/-- **Supercell = k-grid.** For a Hermitian translation-invariant Hamiltonian and every
function `f`, `tr f(H) = Σ_ψ tr f(h(ψ))`. A Γ-point calculation on the `|G|`-cell supercell gives
the same traces as the `|G|`-point k-grid. -/
theorem trace_cfc_eq_sum [DecidableEq G] {H : Matrix (G × m) (G × m) ℂ}
    (hT : IsTranslationInvariant H) (hH : H.IsHermitian) (f : ℝ → ℝ) :
    (cfc f H).trace = ∑ ψ, (cfc f (blochBlock H ψ)).trace := by
  classical
  have hb := blochBlock_isHermitian hT hH
  set s : Finset ℝ :=
    Finset.univ.image hH.eigenvalues ∪
      Finset.univ.biUnion fun ψ => Finset.univ.image (hb ψ).eigenvalues
  set q := Lagrange.interpolate s id f
  have hsH : ∀ i, hH.eigenvalues i ∈ s := fun i =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hsb : ∀ ψ i, (hb ψ).eigenvalues i ∈ s := fun ψ i =>
    Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨ψ, Finset.mem_univ _,
      Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
  rw [cfc_eq_aeval_interpolate hH f hsH]
  simp_rw [fun ψ => cfc_eq_aeval_interpolate (hb ψ) f (hsb ψ)]
  have hconj : Polynomial.aeval H q =
      blochMatrix G m * Polynomial.aeval (blockDiagonal (blochBlock H)) q * (blochMatrix G m)ᴴ := by
    conv_lhs => rw [eq_blochMatrix_conj hT]
    exact aeval_unitary_conj _ blochMatrix_conjTranspose_mul blochMatrix_mul_conjTranspose _ q
  rw [hconj, Matrix.trace_mul_comm, ← Matrix.mul_assoc, blochMatrix_conjTranspose_mul,
    Matrix.one_mul, aeval_blockDiagonal, trace_blockDiagonal]

/-! ### The k-grid of `(ℤ/L)ᵈ` -/

section KGrid

variable {d L : ℕ}

/-- The phase `k·R` on `(ℤ/L)ᵈ`, additive in `R`. -/
def kDot (k : Fin d → ZMod L) : (Fin d → ZMod L) →+ ZMod L where
  toFun R := ∑ a, k a * R a
  map_zero' := by simp
  map_add' R R' := by simp [mul_add, Finset.sum_add_distrib]

/-- The k-point `k ∈ (ℤ/L)ᵈ` as the character `R ↦ e^{2πi k·R/L}`. -/
noncomputable def kPoint [NeZero L] (k : Fin d → ZMod L) : AddChar (Fin d → ZMod L) ℂ :=
  ZMod.stdAddChar.compAddMonoidHom (kDot k)

lemma kPoint_apply [NeZero L] (k R : Fin d → ZMod L) :
    kPoint k R = Complex.exp (2 * Real.pi * Complex.I * ((∑ a, k a * R a).val : ℂ) / L) := by
  rw [kPoint, AddChar.compAddMonoidHom_apply, ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  rfl

lemma kPoint_injective [NeZero L] : Function.Injective (kPoint : (Fin d → ZMod L) → _) := by
  intro k k' h
  funext a
  have h1 := DFunLike.congr_fun h (Pi.single a 1)
  simp only [kPoint, AddChar.compAddMonoidHom_apply] at h1
  have h2 := ZMod.injective_stdAddChar h1
  simpa [kDot, Pi.single_apply] using h2

/-- Every character of `(ℤ/L)ᵈ` is a k-point of the grid, and distinct grid points give distinct
characters. -/
lemma kPoint_bijective [NeZero L] : Function.Bijective (kPoint : (Fin d → ZMod L) → _) :=
  (Fintype.bijective_iff_injective_and_card _).2 ⟨kPoint_injective, by rw [AddChar.card_eq]⟩

/-- **Supercell = k-grid on `(ℤ/L)ᵈ`.** `tr f(H) = Σ_{k ∈ (ℤ/L)ᵈ} tr f(h(k))` with
`h(k)_ij = Σ_R e^{2πi k·R/L} H_{(0,i),(R,j)}`. -/
theorem trace_cfc_eq_sum_kGrid [NeZero L]
    {H : Matrix ((Fin d → ZMod L) × m) ((Fin d → ZMod L) × m) ℂ}
    (hT : IsTranslationInvariant H) (hH : H.IsHermitian) (f : ℝ → ℝ) :
    (cfc f H).trace = ∑ k : Fin d → ZMod L, (cfc f (blochBlock H (kPoint k))).trace := by
  rw [trace_cfc_eq_sum hT hH f]
  exact (Fintype.sum_bijective _ kPoint_bijective _ _ fun _ => rfl).symm

end KGrid

end QM.Finite
