/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.Green.Free

/-!
# The self-energy and its Herglotz property

A Green's function of Lehmann form `G(z) = Σ_k W_k / (z - ω_k)`, with positive semidefinite weights
`W_k` that add up to the identity and real poles `ω_k`, is invertible in the upper half plane, and
its inverse satisfies `Im G(z)⁻¹ ≥ Im z`. The key step is the Kadison–Schwarz inequality for the
unital positive map `f ↦ Σ_k f(k) W_k`:
`G G† ≤ Σ_k |z - ω_k|⁻² W_k`, which follows from the identity
`Σ_k |a_k|² W_k - G G† = Σ_k (a_k - G) W_k (a_k - G)†` (with `a_k = (z - ω_k)⁻¹`).

With `G₀(z) = (z - h)⁻¹` and `Σ = G₀⁻¹ - G⁻¹ = z - h - G⁻¹`, this says that the self-energy is
Herglotz: `-Im Σ(z) ≥ 0` for `Im z > 0`. It holds for eigenstates and for ensembles of eigenstates
of any Hermitian `H` on the Fock space.

## Main definitions

* `greenEns H w Ψ z = Σ_k w_k G[Ψ_k](z)`: the Green's function of an ensemble of states.
* `selfEnergy h G z = (z - h) - G(z)⁻¹`: the self-energy (Dyson's equation).

## Main results

* `neg_imPart_lehmann`: `-Im G = Σ_k Im z / |z - ω_k|² W_k`.
* `lehmann_kadison`: the Kadison–Schwarz identity above.
* `isUnit_lehmann`, `posSemidef_imPart_inv_lehmann`: invertibility and `Im G⁻¹ ≥ Im z`.
* `isUnit_greenMat`, `isUnit_greenEns` (S1): the Green's function is invertible for `Im z > 0`.
* `posSemidef_neg_imPart_selfEnergy`, `posSemidef_neg_imPart_selfEnergy_ens` (S2): `-Im Σ ≥ 0`.
* `isUnit_greenFree`, `inv_greenFree`, `greenFree_injective`: `(z - h)⁻¹` is invertible and
  determines `h`.
* `lehmann_eq_greenFree`: a Lehmann sum whose `M` rank-one weights add up to `1` is free.
-/

namespace QM.Green

open Matrix Complex QM.ManyBody
open scoped ComplexOrder

variable {M : ℕ}

/-! ### Green's functions of Lehmann form -/

section Lehmann

variable {ι : Type*} [Fintype ι] {W : ι → Matrix (Fin M) (Fin M) ℂ} {ω : ι → ℝ} {z : ℂ}

lemma im_inv_sub_ofReal (z : ℂ) (x : ℝ) : ((z - x)⁻¹).im = -z.im / normSq (z - x) := by
  simp [Complex.inv_im]

lemma imPart_smul_of_isHermitian {A : Matrix (Fin M) (Fin M) ℂ} (hA : A.IsHermitian) (c : ℂ) :
    imPart (c • A) = (c.im : ℂ) • A := by
  rw [imPart, conjTranspose_smul, hA.eq, ← sub_smul, smul_smul]
  congr 1
  rw [Complex.star_def, Complex.sub_conj]
  push_cast
  field_simp

lemma imPart_sum {κ : Type*} (S : Finset κ) (A : κ → Matrix (Fin M) (Fin M) ℂ) :
    imPart (∑ k ∈ S, A k) = ∑ k ∈ S, imPart (A k) := by
  simp only [imPart, conjTranspose_sum, ← Finset.sum_sub_distrib, Finset.smul_sum]

/-- `-Im G(z) = Σ_k Im z / |z - ω_k|² W_k`. -/
theorem neg_imPart_lehmann (hW : ∀ k, (W k).IsHermitian) (z : ℂ) :
    -imPart (∑ k, (z - ω k)⁻¹ • W k) =
      ∑ k, ((z.im / normSq (z - ω k) : ℝ) : ℂ) • W k := by
  rw [imPart_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [imPart_smul_of_isHermitian (hW k), im_inv_sub_ofReal, ← neg_smul]
  congr 1
  push_cast; ring

/-- **Kadison–Schwarz identity**: with `a_k = (z - ω_k)⁻¹` and `G = Σ_k a_k W_k`,
`Σ_k |a_k|² W_k - G G† = Σ_k (a_k - G) W_k (a_k - G)†`, provided `Σ_k W_k = 1`. -/
theorem lehmann_kadison (hW : ∀ k, (W k).IsHermitian) (hsum : ∑ k, W k = 1) (z : ℂ) :
    (∑ k, (normSq (z - ω k)⁻¹ : ℂ) • W k) -
        (∑ k, (z - ω k)⁻¹ • W k) * (∑ k, (z - ω k)⁻¹ • W k)ᴴ =
      ∑ k, ((z - ω k)⁻¹ • 1 - ∑ l, (z - ω l)⁻¹ • W l) * W k *
        ((z - ω k)⁻¹ • 1 - ∑ l, (z - ω l)⁻¹ • W l)ᴴ := by
  set G := ∑ l, (z - ω l)⁻¹ • W l with hG
  have hGH : Gᴴ = ∑ k, star (z - ω k)⁻¹ • W k := by
    simp only [hG, conjTranspose_sum, conjTranspose_smul, (hW _).eq]
  have expand : ∀ k, ((z - ω k)⁻¹ • 1 - G) * W k * ((z - ω k)⁻¹ • 1 - G)ᴴ =
      (normSq (z - ω k)⁻¹ : ℂ) • W k - (z - ω k)⁻¹ • (W k * Gᴴ) - star (z - ω k)⁻¹ • (G * W k) +
        G * W k * Gᴴ := by
    intro k
    rw [conjTranspose_sub, conjTranspose_smul, conjTranspose_one]
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    rw [Complex.normSq_eq_conj_mul_self, smul_sub, smul_smul]
    simp only [Complex.star_def]
    abel
  simp only [expand, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [← Finset.sum_mul, ← Finset.mul_sum, hsum, mul_one]
  have h1 : ∑ k, (z - ω k)⁻¹ • (W k * Gᴴ) = G * Gᴴ := by
    rw [hG, Finset.sum_mul]; simp only [smul_mul_assoc]
  have h2 : ∑ k, star (z - ω k)⁻¹ • (G * W k) = G * Gᴴ := by
    rw [hGH, Finset.mul_sum]; simp only [mul_smul_comm]
  rw [h1, h2]
  abel

/-- `-Im G(z) - Im z · G G† ≥ 0`. -/
theorem posSemidef_neg_imPart_sub_lehmann (hW : ∀ k, (W k).PosSemidef) (hsum : ∑ k, W k = 1)
    (hz : 0 < z.im) :
    (-imPart (∑ k, (z - ω k)⁻¹ • W k) -
      (z.im : ℂ) • ((∑ k, (z - ω k)⁻¹ • W k) * (∑ k, (z - ω k)⁻¹ • W k)ᴴ)).PosSemidef := by
  have hne : ∀ k, z - ω k ≠ 0 := by
    intro k h0; have := congrArg Complex.im h0; simp at this; linarith
  have hc : ∀ k, ((z.im / normSq (z - ω k) : ℝ) : ℂ) = (z.im : ℂ) * (normSq (z - ω k)⁻¹ : ℂ) := by
    intro k; rw [Complex.normSq_inv]; push_cast; ring
  rw [neg_imPart_lehmann (fun k => (hW k).isHermitian)]
  simp only [hc, ← smul_smul, ← Finset.smul_sum, ← smul_sub]
  rw [lehmann_kadison (fun k => (hW k).isHermitian) hsum]
  refine PosSemidef.smul ?_ (by exact_mod_cast hz.le)
  exact posSemidef_sum _ fun k _ => (hW k).mul_mul_conjTranspose_same _

/-- `-Im G(z)` is positive definite. -/
theorem posDef_neg_imPart_lehmann (hW : ∀ k, (W k).PosSemidef) (hsum : ∑ k, W k = 1)
    (hz : 0 < z.im) : (-imPart (∑ k, (z - ω k)⁻¹ • W k)).PosDef := by
  set D : ℝ := 1 + ∑ k, normSq (z - ω k) with hD
  have hD0 : 0 < D := by
    have : 0 ≤ ∑ k, normSq (z - ω k) := Finset.sum_nonneg fun k _ => normSq_nonneg _
    linarith
  have hne : ∀ k, 0 < normSq (z - ω k) := by
    intro k; rw [normSq_pos]; intro h0; have := congrArg Complex.im h0; simp at this; linarith
  have hle : ∀ k, z.im / D ≤ z.im / normSq (z - ω k) := by
    intro k
    apply div_le_div_of_nonneg_left hz.le (hne k)
    have : normSq (z - ω k) ≤ ∑ l, normSq (z - ω l) :=
      Finset.single_le_sum (fun l _ => normSq_nonneg (z - ω l)) (Finset.mem_univ k)
    linarith
  rw [neg_imPart_lehmann (fun k => (hW k).isHermitian)]
  have hsplit : ∑ k, ((z.im / normSq (z - ω k) : ℝ) : ℂ) • W k =
      ∑ k, ((z.im / normSq (z - ω k) - z.im / D : ℝ) : ℂ) • W k + ((z.im / D : ℝ) : ℂ) • 1 := by
    rw [← hsum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← add_smul]; push_cast; ring_nf
  rw [hsplit]
  refine PosDef.posSemidef_add ?_ ?_
  · refine posSemidef_sum _ fun k _ => (hW k).smul ?_
    exact_mod_cast sub_nonneg.mpr (hle k)
  · exact PosDef.one.smul (by exact_mod_cast div_pos hz hD0)

/-- **Invertibility**: a Green's function of Lehmann form is invertible in the upper half plane. -/
theorem isUnit_lehmann (hW : ∀ k, (W k).PosSemidef) (hsum : ∑ k, W k = 1) (hz : 0 < z.im) :
    IsUnit (∑ k, (z - ω k)⁻¹ • W k) := by
  set G := ∑ k, (z - ω k)⁻¹ • W k
  have hP := posDef_neg_imPart_lehmann (ω := ω) hW hsum hz
  rw [← mulVec_injective_iff_isUnit]
  intro x y hxy
  rw [← sub_eq_zero]
  set v := x - y
  have hv : G *ᵥ v = 0 := by simp [v, mulVec_sub, hxy]
  by_contra hv0
  have hpos := hP.dotProduct_mulVec_pos hv0
  have h1 : star v ⬝ᵥ (G *ᵥ v) = 0 := by rw [hv, dotProduct_zero]
  have h2 : star v ⬝ᵥ (Gᴴ *ᵥ v) = 0 := by
    rw [dotProduct_mulVec, ← star_mulVec, hv, star_zero, zero_dotProduct]
  have h3 : star v ⬝ᵥ ((-imPart G) *ᵥ v) = 0 := by
    simp only [imPart, neg_mulVec, smul_mulVec, sub_mulVec, dotProduct_neg, dotProduct_smul,
      dotProduct_sub, h1, h2, sub_zero, smul_zero, neg_zero]
  rw [h3] at hpos
  exact lt_irrefl _ hpos

lemma imPart_sub (A B : Matrix (Fin M) (Fin M) ℂ) : imPart (A - B) = imPart A - imPart B := by
  simp only [imPart, conjTranspose_sub, ← smul_sub]
  congr 1; abel

lemma imPart_of_isHermitian {A : Matrix (Fin M) (Fin M) ℂ} (hA : A.IsHermitian) : imPart A = 0 := by
  rw [imPart, hA.eq, sub_self, smul_zero]

/-- **`Im G(z)⁻¹ ≥ Im z`** for a Green's function of Lehmann form. -/
theorem posSemidef_imPart_inv_lehmann (hW : ∀ k, (W k).PosSemidef) (hsum : ∑ k, W k = 1)
    (hz : 0 < z.im) :
    (imPart (∑ k, (z - ω k)⁻¹ • W k)⁻¹ - (z.im : ℂ) • 1).PosSemidef := by
  set G := ∑ k, (z - ω k)⁻¹ • W k with hG
  have hdet : IsUnit G.det := (isUnit_iff_isUnit_det G).mp (isUnit_lehmann hW hsum hz)
  have hA : G⁻¹ * G = 1 := nonsing_inv_mul G hdet
  have hB : Gᴴ * G⁻¹ᴴ = 1 := by rw [← conjTranspose_mul, hA, conjTranspose_one]
  have key : imPart G⁻¹ - (z.im : ℂ) • 1 =
      G⁻¹ * (-imPart G - (z.im : ℂ) • (G * Gᴴ)) * G⁻¹ᴴ := by
    have e1 : G⁻¹ * G * G⁻¹ᴴ = G⁻¹ᴴ := by rw [hA, one_mul]
    have e2 : G⁻¹ * Gᴴ * G⁻¹ᴴ = G⁻¹ := by rw [mul_assoc, hB, mul_one]
    have e3 : G⁻¹ * (G * Gᴴ) * G⁻¹ᴴ = 1 := by rw [← mul_assoc, hA, one_mul, hB]
    simp only [imPart, mul_sub, sub_mul, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc, e1, e2,
      e3]
    rw [smul_sub, smul_sub]
    abel
  rw [key]
  exact (posSemidef_neg_imPart_sub_lehmann hW hsum hz).mul_mul_conjTranspose_same _

end Lehmann

/-! ### Eigenstates and ensembles -/

/-- The Green's function of an ensemble: `G(z) = Σ_k w_k G[Ψ_k](z)`. -/
noncomputable def greenEns {ι : Type*} [Fintype ι] (H : FockOp M) (w : ι → ℝ) (Ψ : ι → Fock M)
    (z : ℂ) : Matrix (Fin M) (Fin M) ℂ :=
  ∑ k, (w k : ℂ) • greenMat H (Ψ k) z

/-- The self-energy `Σ(z) = G₀(z)⁻¹ - G(z)⁻¹ = (z - h) - G(z)⁻¹` (Dyson's equation). -/
noncomputable def selfEnergy (h : Matrix (Fin M) (Fin M) ℂ) (G : ℂ → Matrix (Fin M) (Fin M) ℂ)
    (z : ℂ) : Matrix (Fin M) (Fin M) ℂ :=
  (z • 1 - h) - (G z)⁻¹

/-- The Lehmann representation as a sum of matrices. -/
lemma greenMat_eq_lehmann {H : FockOp M} (hH : H.IsHermitian) {Ψ : Fock M} {E₀ : ℝ}
    (hΨ : toFockCLM H Ψ = (E₀ : ℂ) • Ψ) {z : ℂ} (hz : 0 < z.im) :
    greenMat H Ψ z = ∑ k, (z - lehmannPole hH E₀ k)⁻¹ • lehmannWeight hH Ψ k := by
  ext i j
  rw [greenMat, of_apply, greenZ_eq_sum hH hΨ i j hz, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.smul_apply, smul_eq_mul, div_eq_inv_mul]

/-- The ensemble Green's function as one Lehmann sum over (state, excitation). -/
lemma greenEns_eq_lehmann {ι : Type*} [Fintype ι] {H : FockOp M} (hH : H.IsHermitian)
    {w : ι → ℝ} {Ψ : ι → Fock M} {E : ι → ℝ} (hΨ : ∀ k, toFockCLM H (Ψ k) = (E k : ℂ) • Ψ k)
    {z : ℂ} (hz : 0 < z.im) :
    greenEns H w Ψ z = ∑ p : ι × (Finset (Fin M) ⊕ Finset (Fin M)),
      (z - lehmannPole hH (E p.1) p.2)⁻¹ • ((w p.1 : ℂ) • lehmannWeight hH (Ψ p.1) p.2) := by
  rw [greenEns, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [greenMat_eq_lehmann hH (hΨ k) hz, Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [smul_comm]

lemma ens_weight_posSemidef {ι : Type*} [Fintype ι] {H : FockOp M} (hH : H.IsHermitian)
    {w : ι → ℝ} (hw : ∀ k, 0 ≤ w k) (Ψ : ι → Fock M)
    (p : ι × (Finset (Fin M) ⊕ Finset (Fin M))) :
    ((w p.1 : ℂ) • lehmannWeight hH (Ψ p.1) p.2).PosSemidef :=
  (lehmannWeight_posSemidef hH _ _).smul (by exact_mod_cast hw p.1)

lemma sum_ens_weight {ι : Type*} [Fintype ι] {H : FockOp M} (hH : H.IsHermitian)
    {w : ι → ℝ} (hw1 : ∑ k, w k = 1) {Ψ : ι → Fock M} (hn : ∀ k, ‖Ψ k‖ = 1) :
    ∑ p : ι × (Finset (Fin M) ⊕ Finset (Fin M)),
      (w p.1 : ℂ) • lehmannWeight hH (Ψ p.1) p.2 = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [← Finset.smul_sum, sum_lehmannWeight hH (hn _), ← Finset.sum_smul]
  rw [← Complex.ofReal_sum, hw1, Complex.ofReal_one, one_smul]

/-- **S1 (eigenstates)**: the Green's function of a normalized eigenstate is invertible for
`Im z > 0`. -/
theorem isUnit_greenMat {H : FockOp M} (hH : H.IsHermitian) {Ψ : Fock M} {E₀ : ℝ}
    (hΨ : toFockCLM H Ψ = (E₀ : ℂ) • Ψ) (hn : ‖Ψ‖ = 1) {z : ℂ} (hz : 0 < z.im) :
    IsUnit (greenMat H Ψ z) := by
  rw [greenMat_eq_lehmann hH hΨ hz]
  exact isUnit_lehmann (lehmannWeight_posSemidef hH Ψ) (sum_lehmannWeight hH hn) hz

/-- **S1 (ensembles)**: the Green's function of an ensemble of normalized eigenstates is invertible
for `Im z > 0`. -/
theorem isUnit_greenEns {ι : Type*} [Fintype ι] {H : FockOp M} (hH : H.IsHermitian)
    {w : ι → ℝ} (hw : ∀ k, 0 ≤ w k) (hw1 : ∑ k, w k = 1) {Ψ : ι → Fock M} {E : ι → ℝ}
    (hΨ : ∀ k, toFockCLM H (Ψ k) = (E k : ℂ) • Ψ k) (hn : ∀ k, ‖Ψ k‖ = 1) {z : ℂ}
    (hz : 0 < z.im) : IsUnit (greenEns H w Ψ z) := by
  rw [greenEns_eq_lehmann hH hΨ hz]
  exact isUnit_lehmann (ens_weight_posSemidef hH hw Ψ) (sum_ens_weight hH hw1 hn) hz

/-- `-Im Σ(z) = Im G(z)⁻¹ - Im z` for Hermitian `h`. -/
lemma neg_imPart_selfEnergy {h : Matrix (Fin M) (Fin M) ℂ} (hh : h.IsHermitian)
    (G : ℂ → Matrix (Fin M) (Fin M) ℂ) (z : ℂ) :
    -imPart (selfEnergy h G z) = imPart (G z)⁻¹ - (z.im : ℂ) • 1 := by
  rw [selfEnergy, imPart_sub, imPart_sub, imPart_of_isHermitian hh,
    imPart_smul_of_isHermitian isHermitian_one]
  abel

/-- **S2 (eigenstates)**: the self-energy is Herglotz, `-Im Σ(z) ≥ 0` for `Im z > 0`. -/
theorem posSemidef_neg_imPart_selfEnergy {H : FockOp M} (hH : H.IsHermitian) {Ψ : Fock M}
    {E₀ : ℝ} (hΨ : toFockCLM H Ψ = (E₀ : ℂ) • Ψ) (hn : ‖Ψ‖ = 1)
    {h : Matrix (Fin M) (Fin M) ℂ} (hh : h.IsHermitian) {z : ℂ} (hz : 0 < z.im) :
    (-imPart (selfEnergy h (greenMat H Ψ) z)).PosSemidef := by
  rw [neg_imPart_selfEnergy hh, greenMat_eq_lehmann hH hΨ hz]
  exact posSemidef_imPart_inv_lehmann (lehmannWeight_posSemidef hH Ψ) (sum_lehmannWeight hH hn) hz

/-- **S2 (ensembles)**: the self-energy of an ensemble of eigenstates is Herglotz. -/
theorem posSemidef_neg_imPart_selfEnergy_ens {ι : Type*} [Fintype ι] {H : FockOp M}
    (hH : H.IsHermitian) {w : ι → ℝ} (hw : ∀ k, 0 ≤ w k) (hw1 : ∑ k, w k = 1)
    {Ψ : ι → Fock M} {E : ι → ℝ} (hΨ : ∀ k, toFockCLM H (Ψ k) = (E k : ℂ) • Ψ k)
    (hn : ∀ k, ‖Ψ k‖ = 1) {h : Matrix (Fin M) (Fin M) ℂ} (hh : h.IsHermitian) {z : ℂ}
    (hz : 0 < z.im) : (-imPart (selfEnergy h (greenEns H w Ψ) z)).PosSemidef := by
  rw [neg_imPart_selfEnergy hh, greenEns_eq_lehmann hH hΨ hz]
  exact posSemidef_imPart_inv_lehmann (ens_weight_posSemidef hH hw Ψ) (sum_ens_weight hH hw1 hn) hz

/-! ### The free Green's function -/

lemma isUnit_greenFree {h : Matrix (Fin M) (Fin M) ℂ} (hh : h.IsHermitian) {z : ℂ}
    (hz : 0 < z.im) : IsUnit (greenFree h z) := by
  set Ω : Fock M := WithLp.toLp 2 vac
  have hΩ : ‖Ω‖ = 1 := by simp [Ω, vac]
  have hΩe : toFockCLM (oneBody h) Ω = ((0 : ℝ) : ℂ) • Ω := by
    rw [toEuclideanCLM_toLp, oneBody_mulVec_vac]; simp [Ω]
  rw [← greenMat_oneBody hh hΩ hz]
  exact isUnit_greenMat (oneBody_isHermitian hh) hΩe hΩ hz

lemma inv_greenFree {h : Matrix (Fin M) (Fin M) ℂ} (hh : h.IsHermitian) {z : ℂ}
    (hz : 0 < z.im) : (greenFree h z)⁻¹ = z • 1 - h := by
  have hu := isUnit_greenFree hh hz
  rw [greenFree] at hu ⊢
  rw [isUnit_iff_isUnit_det, isUnit_nonsing_inv_det_iff] at hu
  exact nonsing_inv_nonsing_inv _ hu

/-- The free Green's function determines `h`. -/
lemma greenFree_injective {h h' : Matrix (Fin M) (Fin M) ℂ} (hh : h.IsHermitian)
    (hh' : h'.IsHermitian) {z : ℂ} (hz : 0 < z.im) (heq : greenFree h z = greenFree h' z) :
    h = h' := by
  have := congrArg Inv.inv heq
  rw [inv_greenFree hh hz, inv_greenFree hh' hz] at this
  exact sub_right_injective this

/-- `M` rank-one projectors `y_a y_a†` adding up to the identity of `ℂ^M` come from an
orthonormal basis. -/
lemma orthonormal_of_sum_vecMulVec {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι ≃ Fin M)
    {y : ι → Fin M → ℂ} (h : ∑ a, vecMulVec (y a) (star (y a)) = 1) (a b : ι) :
    star (y a) ⬝ᵥ y b = if a = b then 1 else 0 := by
  let Y : Matrix (Fin M) ι ℂ := of fun i k => y k i
  have hY : Y * Yᴴ = 1 := by
    rw [← h]
    ext i j
    rw [Matrix.mul_apply, Matrix.sum_apply]
    rfl
  have hY' : (Yᴴ * Y) a b = (1 : Matrix ι ι ℂ) a b := by
    rw [(mul_eq_one_comm_of_equiv e.symm).mp hY]
  rw [Matrix.mul_apply, Matrix.one_apply] at hY'
  rw [← hY']
  rfl

/-- A Lehmann sum whose rank-one weights add up to the identity and come from `M` vectors is a
free Green's function. -/
lemma lehmann_eq_greenFree {ι : Type*} [Fintype ι] (hcard : Fintype.card ι = M)
    {y : ι → Fin M → ℂ} (h : ∑ a, vecMulVec (y a) (star (y a)) = 1) (ω : ι → ℝ) :
    (∑ a, (ω a : ℂ) • vecMulVec (y a) (star (y a))).IsHermitian ∧ ∀ z : ℂ, 0 < z.im →
      ∑ a, (z - ω a)⁻¹ • vecMulVec (y a) (star (y a)) =
        greenFree (∑ a, (ω a : ℂ) • vecMulVec (y a) (star (y a))) z := by
  classical
  have hon := orthonormal_of_sum_vecMulVec (Fintype.equivFinOfCardEq hcard) h
  have hPP : ∀ a b, vecMulVec (y a) (star (y a)) * vecMulVec (y b) (star (y b)) =
      if a = b then vecMulVec (y a) (star (y a)) else 0 := by
    intro a b
    rw [vecMulVec_mul_vecMulVec, hon a b]
    split_ifs with hab
    · subst hab; rw [one_smul]
    · rw [zero_smul]; ext i j; simp [vecMulVec]
  refine ⟨?_, fun z hz => ?_⟩
  · rw [IsHermitian, conjTranspose_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [conjTranspose_smul, conjTranspose_vecMulVec, star_star, Complex.star_def,
      Complex.conj_ofReal]
  have hne : ∀ a, z - ω a ≠ 0 := by
    intro a h0; have := congrArg Complex.im h0; simp at this; linarith
  set P := fun a => vecMulVec (y a) (star (y a))
  have hHP : ∀ a, (z • (1 : Matrix (Fin M) (Fin M) ℂ) - ∑ b, (ω b : ℂ) • P b) * P a =
      (z - ω a) • P a := by
    intro a
    rw [sub_mul, Finset.sum_mul, smul_mul_assoc, Matrix.one_mul, sub_smul]
    congr 1
    rw [Finset.sum_eq_single a]
    · rw [smul_mul_assoc, hPP, ite_eq_left rfl]
    · intro b _ hb; rw [smul_mul_assoc, hPP, ite_eq_right hb, smul_zero]
    · simp
  refine (Matrix.inv_eq_right_inv ?_).symm
  rw [Finset.mul_sum]
  calc _ = ∑ a, P a := Finset.sum_congr rfl fun a _ => by
          rw [mul_smul_comm, hHP, smul_smul, inv_mul_cancel₀ (hne a), one_smul]
    _ = 1 := h

end QM.Green
