/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.Green.SelfEnergy

/-!
# Green's functions from explicit eigen-decompositions

To compute the Green's function of an explicit model one does not need a full eigenbasis of `H`:
it is enough to expand `c_j† Ψ` and `c_i Ψ` in orthonormal eigenvectors of `H`. If
`c_j† Ψ = Σ_k α_jk φ_k` and `c_i Ψ = Σ_l β_il χ_l` (with `H φ_k = E_k φ_k`, `H χ_l = F_l χ_l`), then
`G_ij(z) = Σ_k conj(α_ik) α_jk / (z - (E_k - E)) + Σ_l β_il conj(β_jl) / (z - (E - F_l))`.

## Main results

* `greenRet_of_decomp`: the retarded Green's function as a finite sum of oscillations.
* `greenMat_of_decomp`: the Lehmann form of `G(z)` from the decompositions.
* `le_re_inner_of_decomp`: a variational lower bound from an eigen-decomposition.
-/

namespace QM.Green

open Matrix Complex QM.ManyBody

section Decomp

variable {M : ℕ} {H : FockOp M} (hH : H.IsHermitian) {Ψ : Fock M} {E₀ : ℝ}
  (hΨ : toFockCLM H Ψ = (E₀ : ℂ) • Ψ)
  {ι κ : Type*} [Fintype ι] [Fintype κ]
  {φ : ι → Fock M} {Ep : ι → ℝ} (hφo : Orthonormal ℂ φ)
  (hφ : ∀ k, toFockCLM H (φ k) = (Ep k : ℂ) • φ k) {α : Fin M → ι → ℂ}
  (hα : ∀ j, creOp j Ψ = ∑ k, α j k • φ k)
  {χ : κ → Fock M} {Eh : κ → ℝ} (hχo : Orthonormal ℂ χ)
  (hχ : ∀ l, toFockCLM H (χ l) = (Eh l : ℂ) • χ l) {β : Fin M → κ → ℂ}
  (hβ : ∀ i, annOp i Ψ = ∑ l, β i l • χ l)
include hH hΨ hφo hφ hα hχo hχ hβ

/-- The retarded Green's function as a sum of oscillations, from explicit decompositions. -/
theorem greenRet_of_decomp (i j : Fin M) {t : ℝ} (ht : 0 < t) :
    greenRet H Ψ i j t = -I * ((∑ k, star (α i k) * α j k *
        Complex.exp (-I * ((Ep k - E₀ : ℝ) : ℂ) * t)) +
      ∑ l, β i l * star (β j l) * Complex.exp (-I * ((E₀ - Eh l : ℝ) : ℂ) * t)) := by
  have hT1 : inner ℂ Ψ (evol H (-t) (annOp i (evol H t (creOp j Ψ)))) =
      ∑ k, star (α i k) * α j k * Complex.exp (-I * ((Ep k - E₀ : ℝ) : ℂ) * t) := by
    rw [inner_evol_of_eigen hH hΨ, inner_annOp, hα i, hα j, map_sum]
    simp only [map_smul, evol_apply_of_eigen (hφ _), smul_smul]
    rw [hφo.inner_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.star_def,
      show ∀ X Y A B : ℂ, Complex.exp A * (X * (Y * Complex.exp B)) = X * Y * Complex.exp (A + B)
        from fun X Y A B => by rw [Complex.exp_add]; ring]
    congr 2
    push_cast; ring
  have hT2 : inner ℂ Ψ (creOp j (evol H (-t) (annOp i (evol H t Ψ)))) =
      ∑ l, β i l * star (β j l) * Complex.exp (-I * ((E₀ - Eh l : ℝ) : ℂ) * t) := by
    rw [inner_creOp, evol_apply_of_eigen hΨ, map_smul, hβ i, hβ j, Finset.smul_sum, map_sum]
    simp only [map_smul, evol_apply_of_eigen (hχ _), smul_smul]
    rw [hχo.inner_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Complex.star_def,
      show ∀ X Y A B : ℂ, X * (Complex.exp A * Y * Complex.exp B) = Y * X * Complex.exp (A + B)
        from fun X Y A B => by rw [Complex.exp_add]; ring]
    congr 2
    push_cast; ring
  rw [greenRet, ite_eq_left ht, ← hT1, ← hT2, ← inner_add_right]
  simp only [heis, _root_.add_apply, mul_apply_eq_comp]

/-- **Green's function from explicit decompositions**: for `Im z > 0`,
`G(z) = Σ_k (z - (E_k - E))⁻¹ ᾱ_k α_kᵀ + Σ_l (z - (E - F_l))⁻¹ β_l β_l†`. -/
theorem greenMat_of_decomp {z : ℂ} (hz : 0 < z.im) :
    greenMat H Ψ z =
      (∑ k, (z - ((Ep k - E₀ : ℝ) : ℂ))⁻¹ •
        vecMulVec (fun i => star (α i k)) (fun j => α j k)) +
        ∑ l, (z - ((E₀ - Eh l : ℝ) : ℂ))⁻¹ •
          vecMulVec (fun i => β i l) (fun j => star (β j l)) := by
  ext i j
  set w : ι ⊕ κ → ℂ := fun p => match p with
    | .inl k => star (α i k) * α j k
    | .inr l => β i l * star (β j l)
  set ω : ι ⊕ κ → ℝ := fun p => match p with
    | .inl k => Ep k - E₀
    | .inr l => E₀ - Eh l
  have hG : ∀ t : ℝ, 0 < t → greenRet H Ψ i j t =
      -I * ∑ p, w p * Complex.exp (-I * (ω p : ℂ) * t) := by
    intro t ht
    rw [greenRet_of_decomp hH hΨ hφo hφ hα hχo hχ hβ i j ht, Fintype.sum_sum_type]
  rw [greenMat, of_apply, greenZ_eq_sum_of_greenRet w ω hG hz, Fintype.sum_sum_type,
    Matrix.add_apply, Matrix.sum_apply, Matrix.sum_apply]
  simp only [Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, div_eq_inv_mul, w, ω]

end Decomp

/-- **Variational lower bound from a decomposition**: if `Φ = Σ_k ⟨v_k, Φ⟩ v_k` with orthonormal
eigenvectors `v_k` of `H` whose energies are `≥ m`, and `‖Φ‖ = 1`, then `⟨Φ, H Φ⟩ ≥ m`. -/
theorem le_re_inner_of_decomp {M : ℕ} {H : FockOp M} {ι : Type*} [Fintype ι] {v : ι → Fock M}
    (hv : Orthonormal ℂ v) {E : ι → ℝ} (hE : ∀ k, toFockCLM H (v k) = (E k : ℂ) • v k) {m : ℝ}
    (hm : ∀ k, m ≤ E k) {Φ : Fock M} (hΦ : Φ = ∑ k, inner ℂ (v k) Φ • v k) (hn : ‖Φ‖ = 1) :
    m ≤ (inner ℂ Φ (toFockCLM H Φ)).re := by
  set c : ι → ℂ := fun k => inner ℂ (v k) Φ with hc
  have hΦ' : Φ = ∑ k, c k • v k := hΦ
  have hH : toFockCLM H Φ = ∑ k, (c k * E k) • v k := by
    conv_lhs => rw [hΦ']
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [map_smul, hE, smul_smul]
  have h1 : inner ℂ Φ (toFockCLM H Φ) = ∑ k, star (c k) * (c k * E k) := by
    rw [hH]; conv_lhs => rw [hΦ']
    rw [hv.inner_sum]; rfl
  have h2 : inner ℂ Φ Φ = ∑ k, star (c k) * c k := by
    conv_lhs => rw [hΦ']
    rw [hv.inner_sum]; rfl
  have hn2 : ∑ k, Complex.normSq (c k) = 1 := by
    have : (inner ℂ Φ Φ).re = 1 := by rw [inner_self_eq_norm_sq_to_K, hn]; simp
    rw [h2, Complex.re_sum] at this
    simpa [Complex.star_def, Complex.mul_re, Complex.normSq_apply, mul_comm] using this
  rw [h1, Complex.re_sum]
  have hk : ∀ k, (star (c k) * (c k * E k)).re = Complex.normSq (c k) * E k := by
    intro k
    rw [← mul_assoc, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_mul,
      Complex.ofReal_re]
  simp only [hk]
  calc m = ∑ k, Complex.normSq (c k) * m := by rw [← Finset.sum_mul, hn2, one_mul]
    _ ≤ ∑ k, Complex.normSq (c k) * E k :=
      Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hm k) (Complex.normSq_nonneg _)

end QM.Green
