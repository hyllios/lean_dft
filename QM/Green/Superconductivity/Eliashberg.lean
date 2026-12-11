/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.Green.TwoMode.Nambu
import QM.Finite.Matsubara
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Isotropic Eliashberg equations for a finite fermionic Matsubara grid

The real even-frequency gap is stored at positive frequencies. Negative frequencies
contribute with opposite signs in the mass equation and equal signs in the pairing
equation. The interaction is a single Einstein phonon with zero Coulomb pseudopotential.

## Main results

* `normal_solution` identifies the normal fixed point and its mass renormalization.
* `mass_hasFDerivAt_zero` and `gap_hasFDerivAt_zero` compute the two derivatives.
* `linearized_pairing_iff` characterizes a nonzero linearized gap by eigenvalue one.
-/

noncomputable section

namespace QM.Green.Eliashberg

open Matrix QM.Finite
variable {m : ℕ}

/-- Real even-gap amplitudes indexed by the positive Matsubara frequencies. -/
abbrev Grid (m : ℕ) := Fin m → ℝ

/-- Positive half of the symmetric fermionic grid at inverse temperature β. -/
def frequency (β : ℝ) (i : Fin m) : ℝ := fermionFreq β (i.val : ℤ)

private lemma frequency_pos {β : ℝ} (hβ : 0 < β) (i : Fin m) : 0 < frequency β i := by
  unfold frequency fermionFreq
  positivity

/-- Einstein-mode interaction at transferred frequency ν. -/
def kernel (Ω lam ν : ℝ) : ℝ := lam * Ω ^ 2 / (Ω ^ 2 + ν ^ 2)

/-- Fold the negative-frequency partner into the normal or anomalous channel. -/
def folded (β Ω lam : ℝ) (s : ℝ) (i j : Fin m) : ℝ :=
  kernel Ω lam (frequency β i - frequency β j) + s * kernel Ω lam (frequency β i + frequency β j)

private lemma normal_fold_nonneg {β Ω lam : ℝ} (hβ : 0 < β) (hΩ : 0 < Ω) (hlam : 0 ≤ lam)
    (i j : Fin m) : 0 ≤ folded β Ω lam (-1) i j := by
  have hi := frequency_pos hβ i
  have hj := frequency_pos hβ j
  simp only [folded, neg_one_mul, ← sub_eq_add_neg, sub_nonneg, kernel]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  nlinarith [mul_pos hi hj]

/-- Inverse quasiparticle energy for the isotropic band integral. -/
def invEnergy (ω x : ℝ) : ℝ := (Real.sqrt (ω ^ 2 + x ^ 2))⁻¹

/-- Mass renormalization as a function of the even gap. -/
def mass (β Ω lam : ℝ) (Δ : Grid m) (i : Fin m) : ℝ :=
  1 + ∑ j, (Real.pi / β / frequency β i * folded β Ω lam (-1) i j * frequency β j) *
    invEnergy (frequency β j) (Δ j)

/-- Off-diagonal (anomalous) self-energy Φ in the Nambu convention. -/
def anomalous (β Ω lam : ℝ) (Δ : Grid m) (i : Fin m) : ℝ :=
  ∑ j, (Real.pi / β * folded β Ω lam 1 i j) * (Δ j * invEnergy (frequency β j) (Δ j))

/-- Gap update after solving the mass equation. -/
def gap (β Ω lam : ℝ) (Δ : Grid m) (i : Fin m) : ℝ :=
  anomalous β Ω lam Δ i * (mass β Ω lam Δ i)⁻¹

/-- The two halves of the cutoff grid carry labels `j` and `-j-1`. -/
def signedIndex : Fin m ⊕ Fin m → ℤ :=
  Sum.elim (fun j => (j.val : ℤ)) (fun j => -(j.val : ℤ) - 1)

/-- Folding the signed Matsubara sum gives the difference kernel for the mass
and the sum kernel for the even anomalous self-energy. -/
theorem signed_grid_equations (β Ω lam : ℝ) (Δ : Grid m) (i : Fin m) :
    let w := fun p : Fin m ⊕ Fin m => fermionFreq β (signedIndex p)
    let d := Sum.elim Δ Δ
    let weight := fun p => kernel Ω lam (frequency β i - w p) * invEnergy (w p) (d p)
    mass β Ω lam Δ i = 1 + Real.pi / β / frequency β i * ∑ p, weight p * w p ∧
    anomalous β Ω lam Δ i = Real.pi / β * ∑ p, weight p * d p := by
  dsimp only
  simp only [mass, anomalous, Fintype.sum_sum_type, signedIndex, Sum.elim_inl,
    Sum.elim_inr, fermionFreq_neg_sub_one, sub_neg_eq_add, invEnergy, neg_sq]
  constructor
  · congr 1
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    unfold folded frequency
    ring
  · rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    unfold folded frequency
    ring

theorem one_le_mass {β Ω lam : ℝ} (hβ : 0 < β) (hΩ : 0 < Ω) (hlam : 0 ≤ lam)
    (Δ : Grid m) (i : Fin m) : 1 ≤ mass β Ω lam Δ i := by
  apply le_add_of_nonneg_right
  apply Finset.sum_nonneg
  intro j _
  have hfold := normal_fold_nonneg hβ hΩ hlam i j
  have hi := frequency_pos hβ i
  have hj := frequency_pos hβ j
  unfold invEnergy
  positivity

/-- Clearing the positive mass in the normalized update recovers the coupled
Eliashberg gap equation at each frequency. -/
theorem gap_fixed_iff {β Ω lam : ℝ} (hβ : 0 < β) (hΩ : 0 < Ω) (hlam : 0 ≤ lam)
    (Δ : Grid m) : gap β Ω lam Δ = Δ ↔
      ∀ i, mass β Ω lam Δ i * Δ i = anomalous β Ω lam Δ i := by
  rw [funext_iff]
  apply forall_congr' fun i => ?_
  have hn := (zero_lt_one.trans_le (one_le_mass hβ hΩ hlam Δ i)).ne'
  change anomalous β Ω lam Δ i * (mass β Ω lam Δ i)⁻¹ = Δ i ↔ _
  rw [← div_eq_mul_inv, div_eq_iff hn, mul_comm (Δ i), eq_comm]

theorem normal_solution {β : ℝ} (hβ : 0 < β) (Ω lam : ℝ) :
    gap (m := m) β Ω lam 0 = 0 ∧ anomalous (m := m) β Ω lam 0 = 0 ∧
    ∀ i : Fin m, mass β Ω lam 0 i = 1 + ∑ j : Fin m, Real.pi / β / frequency β i *
      folded β Ω lam (-1) i j := by
  refine ⟨by ext; simp [gap, anomalous], by ext; simp [anomalous], ?_⟩
  intro i
  unfold mass
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  simp [invEnergy, Real.sqrt_sq (frequency_pos hβ j).le, mul_assoc, (frequency_pos hβ j).ne']

/-- Matrix of the normalized linear gap update at the normal solution. -/
def pairingMatrix (β Ω lam : ℝ) : Matrix (Fin m) (Fin m) ℝ := fun i j =>
  (mass (m := m) β Ω lam 0 i)⁻¹ * (Real.pi / β * folded β Ω lam 1 i j) * (frequency β j)⁻¹

set_option backward.isDefEq.respectTransparency false in
private lemma invEnergy_deriv {ω : ℝ} (hw : 0 < ω) : HasDerivAt (invEnergy ω) 0 0 := by
  have h : HasDerivAt (fun x : ℝ => ω ^ 2 + x ^ 2) 0 0 := by
    simpa using (hasDerivAt_pow 2 (0 : ℝ)).const_add (ω ^ 2)
  unfold invEnergy
  have hs : HasDerivAt (fun x : ℝ => Real.sqrt (ω ^ 2 + x ^ 2)) 0 0 := by
    simpa only [zero_div] using h.sqrt (by positivity)
  simpa only [neg_zero, zero_div] using hs.fun_inv (by positivity)

private lemma invEnergy_grid {β : ℝ} (hβ : 0 < β) (j : Fin m) :
    HasFDerivAt (𝕜 := ℝ) (fun x : Grid m => invEnergy (frequency β j) (x j)) 0 0 := by
  simpa [Function.comp_def] using
    (invEnergy_deriv (frequency_pos hβ j)).comp_hasFDerivAt_of_eq (f := fun x : Grid m => x j) 0
      (hasFDerivAt_apply j (0 : Grid m)) rfl

theorem mass_hasFDerivAt_zero {β : ℝ} (hβ : 0 < β) (Ω lam : ℝ) :
    HasFDerivAt (𝕜 := ℝ) (mass (m := m) β Ω lam) 0 0 := by
  apply hasFDerivAt_pi''
  intro i
  simpa [mass] using (HasFDerivAt.fun_sum (u := Finset.univ) fun j _ =>
    (invEnergy_grid hβ j).const_mul
      (Real.pi / β / frequency β i * folded β Ω lam (-1) i j * frequency β j)).const_add 1

private lemma anomalous_deriv {β : ℝ} (hβ : 0 < β) (Ω lam : ℝ) (i : Fin m) :
    HasFDerivAt (𝕜 := ℝ) (fun x : Grid m => anomalous β Ω lam x i)
      (∑ j : Fin m, ((Real.pi / β * folded β Ω lam 1 i j) * (frequency β j)⁻¹) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) j) 0 := by
  have term (j : Fin m) := ((hasFDerivAt_apply (𝕜 := ℝ) j (0 : Grid m)).mul
    (invEnergy_grid hβ j)).const_mul (Real.pi / β * folded β Ω lam 1 i j)
  apply (HasFDerivAt.fun_sum (u := Finset.univ) (fun j _ => term j)).congr_fderiv
  ext x
  simp [invEnergy, Real.sqrt_sq (frequency_pos hβ _).le, mul_assoc]

theorem gap_hasFDerivAt_zero {β Ω lam : ℝ} (hβ : 0 < β) (hΩ : 0 < Ω) (hlam : 0 ≤ lam) :
    HasFDerivAt (𝕜 := ℝ) (gap (m := m) β Ω lam)
      (pairingMatrix (m := m) β Ω lam).mulVecLin.toContinuousLinearMap 0 := by
  apply hasFDerivAt_pi''
  intro i
  have hm : HasFDerivAt (𝕜 := ℝ) (fun d : Grid m => mass β Ω lam d i) 0 0 := by
    simpa using (hasFDerivAt_pi'.mp (mass_hasFDerivAt_zero (m := m) hβ Ω lam)) i
  have hn : mass β Ω lam (0 : Grid m) i ≠ 0 :=
    (zero_lt_one.trans_le (one_le_mass hβ hΩ hlam _ _)).ne'
  have hi : HasFDerivAt (𝕜 := ℝ) (fun d : Grid m => (mass β Ω lam d i)⁻¹) 0 0 := by
    simpa only [Function.comp_def, smul_zero] using (hasDerivAt_inv hn).comp_hasFDerivAt
      (f := fun d : Grid m => mass β Ω lam d i) 0 hm
  apply ((anomalous_deriv hβ Ω lam i).mul hi).congr_fderiv
  ext x
  simp [anomalous, pairingMatrix, Matrix.mulVec, dotProduct,
    Finset.mul_sum, mul_assoc]

/-- The linearization of the nonlinear gap equation has a nonzero solution exactly
when the explicit pairing matrix has eigenvalue one. -/
theorem linearized_pairing_iff {β Ω lam : ℝ} (hβ : 0 < β) (hΩ : 0 < Ω) (hlam : 0 ≤ lam) :
    (∃ d : Grid m, d ≠ 0 ∧ fderiv ℝ (gap β Ω lam) 0 d = d) ↔
      Module.End.HasEigenvalue (pairingMatrix (m := m) β Ω lam).mulVecLin 1 := by
  rw [(gap_hasFDerivAt_zero hβ hΩ hlam).fderiv]
  constructor
  · rintro ⟨d, hd, he⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr (by simpa using he), hd⟩
  · intro h
    obtain ⟨d, he, hd⟩ := h.exists_hasEigenvector
    exact ⟨d, hd, by simpa using Module.End.mem_eigenspace_iff.mp he⟩

/-- On one frequency pair, with β = π and Ω = 2, the eigenvalue reaches
one precisely at coupling one. This checks both the folding factors and the mass. -/
theorem one_frequency_threshold {lam : ℝ} (hlam : 0 ≤ lam) :
    Module.End.HasEigenvalue (pairingMatrix (m := 1) Real.pi 2 lam).mulVecLin 1 ↔ lam = 1 := by
  let L := pairingMatrix (m := 1) Real.pi 2 lam
  have w : frequency Real.pi (0 : Fin 1) = 1 := by
    simp [frequency, fermionFreq, Real.pi_ne_zero]
  have z : mass Real.pi 2 lam 0 (0 : Fin 1) = 1 + lam / 2 := by
    rw [(normal_solution (m := 1) Real.pi_pos 2 lam).2.2]
    simp [folded, kernel, w, Real.pi_ne_zero]
    ring
  have entry : L 0 0 = (1 + lam / 2)⁻¹ * (3 * lam / 2) := by
    have plus : folded Real.pi 2 lam 1 (0 : Fin 1) 0 = 3 * lam / 2 := by
      simp [folded, kernel, w]
      ring
    simp [L, pairingMatrix, z, plus, w, Real.pi_ne_zero]
  have criterion : Module.End.HasEigenvalue L.mulVecLin 1 ↔ L 0 0 = 1 := by
    constructor
    · intro he
      obtain ⟨v, hv, hn⟩ := he.exists_hasEigenvector
      have nz : v 0 ≠ 0 := fun h => hn (funext fun j => by simpa [Subsingleton.elim j 0] using h)
      have eq := congrFun (Module.End.mem_eigenspace_iff.mp hv) 0
      simpa [Matrix.mulVec, dotProduct, nz] using eq
    · intro he
      apply Module.End.hasEigenvalue_of_hasEigenvector (x := fun _ => 1)
      refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, fun h => ?_⟩
      · funext i; fin_cases i
        simpa [Matrix.mulVec, dotProduct] using he
      · simpa using congrFun h 0
  rw [criterion, entry]
  have nz : 1 + lam / 2 ≠ 0 := by positivity
  field_simp
  constructor <;> intro h <;> linarith

open QM.ManyBody MeasureTheory

private lemma band_integral (b : ℝ) {a : ℝ} (ha : 0 < a) :
    (∫ ξ : ℝ, -b / (ξ ^ 2 + a ^ 2)) = -Real.pi * b / a := by
  have eq (ξ : ℝ) : -b / (ξ ^ 2 + a ^ 2) =
      (-b / a ^ 2) * (1 + (a⁻¹ * ξ) ^ 2)⁻¹ := by
    field_simp
    ring
  simp_rw [eq]
  rw [integral_const_mul, integral_univ_inv_one_add_mul_sq, abs_of_pos (inv_pos.mpr ha)]
  field_simp

/-- The flat-band integrals of the diagonal imaginary part and off-diagonal real
part of the Nambu Green function yield the two nonlinear Matsubara weights.
A positive common renormalization of frequency and gap cancels. -/
theorem nambu_band_weights {ω Z : ℝ} (hω : 0 < ω) (hZ : 0 < Z) (Δ : ℝ)
    {Ψ : Fock 2} (hΨ : ‖Ψ‖ = 1) :
    let G := fun ξ : ℝ => nambuGreen (pairedHamiltonian ξ (Z * Δ : ℝ)) Ψ
      (Complex.I * (Z * ω : ℝ))
    (∫ ξ, ((G ξ) 0 0).im) = -Real.pi * ω / Real.sqrt (ω ^ 2 + Δ ^ 2) ∧
    (∫ ξ, ((G ξ) 0 1).re) = -Real.pi * Δ / Real.sqrt (ω ^ 2 + Δ ^ 2) := by
  intro G
  let a := Z * Real.sqrt (ω ^ 2 + Δ ^ 2)
  have ha : 0 < a := by dsimp [a]; positivity
  have ha2 : a ^ 2 = (Z * ω) ^ 2 + (Z * Δ) ^ 2 := by
    dsimp [a]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  have entries (ξ : ℝ) :
      ((G ξ) 0 0).im = -(Z * ω) / (ξ ^ 2 + a ^ 2) ∧
      ((G ξ) 0 1).re = -(Z * Δ) / (ξ ^ 2 + a ^ 2) := by
    dsimp [G]
    rw [nambuGreen_entries _ _ hΨ (by simp [mul_pos hZ hω])]
    have den : (Complex.I * ((Z * ω : ℝ) : ℂ)) ^ 2 - (ξ : ℂ) ^ 2 -
        ((Z * Δ : ℝ) : ℂ) * star ((Z * Δ : ℝ) : ℂ) = ((-(ξ ^ 2 + a ^ 2) : ℝ) : ℂ) := by
      rw [mul_pow, Complex.I_sq, ha2]
      simp only [Complex.star_def, Complex.conj_ofReal]
      push_cast
      ring
    rw [den, ← Complex.ofReal_inv]
    let r := (-(ξ ^ 2 + a ^ 2))⁻¹
    change ((r : ℂ) * (Complex.I * ((Z * ω : ℝ) : ℂ) + ξ)).im = _ ∧
      ((r : ℂ) * ((Z * Δ : ℝ) : ℂ)).re = _
    simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_im, Complex.I_im, Complex.I_re, zero_mul, one_mul, add_zero, zero_add, sub_zero]
    dsimp [r]; rw [inv_neg]; constructor <;> ring
  constructor
  · simp_rw [fun ξ => (entries ξ).1]
    rw [band_integral _ ha]; dsimp [a]; field_simp
  · simp_rw [fun ξ => (entries ξ).2]
    rw [band_integral _ ha]; dsimp [a]; field_simp

end QM.Green.Eliashberg
