/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.Green.Spectral
import QM.ManyBody.QuasiFree
import QM.ManyBody.OneBody

/-!
# The free Green's function

For a one-body Hamiltonian `H = Σ_ij h_ij c_i† c_j` the annihilators evolve linearly,
`c_i(t) = Σ_l (e^{-iht})_il c_l`, so the anticommutator `{c_i(t), c_j†} = (e^{-iht})_ij` is a
multiple of the identity. The retarded Green's function is therefore the same in *every* normalized
state: `G(z) = (z - h)⁻¹`.

## Main definitions

* `greenFree h z = (z - h)⁻¹`: the free Green's function.

## Main results

* `ann_mul_oneBody`: `c_a H = Σ_j h_aj c_j + H c_a`.
* `heis_annV_of_eigen`: `c(χ)(t) = e^{-iλt} c(χ)` for an eigenvector `χ` of `h`.
* `heis_ann_anticomm`: `{c_i(t), c_j†} = Σ_k (u_k)_i (u_k)_j^* e^{-iλ_k t}`, a multiple of `1`.
* `greenFree_eq_sum`: `(z - h)⁻¹ = Σ_k u_k u_k† / (z - λ_k)`.
* `greenMat_oneBody` (**free Green's function**): `G(z) = (z - h)⁻¹` for every normalized state.
-/

namespace QM.Green

open Matrix Complex QM.ManyBody MeasureTheory

variable {M : ℕ}

/-- The free Green's function `G₀(z) = (z - h)⁻¹`. -/
noncomputable def greenFree (h : Matrix (Fin M) (Fin M) ℂ) (z : ℂ) : Matrix (Fin M) (Fin M) ℂ :=
  (z • 1 - h)⁻¹

/-! ### Commuting annihilators past a one-body operator -/

/-- `c_a (c_i† c_j) = δ_ai c_j + (c_i† c_j) c_a`. -/
lemma ann_mul_cre_mul_ann (a i j : Fin M) :
    ann a * (cre i * ann j) = (if a = i then ann j else 0) + cre i * ann j * ann a := by
  have h1 : ann a * cre i = (if a = i then (1 : FockOp M) else 0) - cre i * ann a := by
    rw [← ann_mul_cre_add a i]; abel
  have h2 : ann a * ann j = -(ann j * ann a) := by
    rw [eq_neg_iff_add_eq_zero, ann_mul_ann_add]
  rw [← mul_assoc, h1, sub_mul, mul_assoc (cre i), h2]
  split_ifs <;> simp [mul_assoc]

/-- `c_a H = Σ_j h_aj c_j + H c_a` for `H = Σ_ij h_ij c_i† c_j`. -/
lemma ann_mul_oneBody (h : Matrix (Fin M) (Fin M) ℂ) (a : Fin M) :
    ann a * oneBody h = (∑ j, h a j • ann j) + oneBody h * ann a := by
  simp only [oneBody, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
    ann_mul_cre_mul_ann, smul_add, Finset.sum_add_distrib, smul_ite, smul_zero]
  congr 1
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp

lemma annV_smul (c : ℂ) (χ : Fin M → ℂ) : annV (c • χ) = star c • annV χ := by
  simp only [annV_eq, Pi.smul_apply, smul_eq_mul, star_mul', Finset.smul_sum, smul_smul]

lemma annV_sum {ι : Type*} (S : Finset ι) (χ : ι → Fin M → ℂ) :
    annV (∑ k ∈ S, χ k) = ∑ k ∈ S, annV (χ k) := by
  simp only [annV_eq, Finset.sum_apply, star_sum, Finset.sum_smul]
  exact Finset.sum_comm

/-- `c(χ) H = c(h† χ) + H c(χ)`. -/
lemma annV_mul_oneBody (h : Matrix (Fin M) (Fin M) ℂ) (χ : Fin M → ℂ) :
    annV χ * oneBody h = annV (hᴴ *ᵥ χ) + oneBody h * annV χ := by
  rw [annV_eq, Finset.sum_mul]
  simp only [smul_mul_assoc, ann_mul_oneBody, smul_add, Finset.sum_add_distrib]
  congr 1
  · simp only [annV_eq, Finset.smul_sum, smul_smul, mulVec, dotProduct, conjTranspose_apply,
      star_sum, star_mul', star_star, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => ?_
    rw [mul_comm]
  · rw [Finset.mul_sum]
    simp only [mul_smul_comm]

/-- For an eigenvector `h χ = λ χ` of a Hermitian `h`: `H c(χ) = c(χ) (H - λ)`. -/
lemma oneBody_mul_annV_of_eigen {h : Matrix (Fin M) (Fin M) ℂ} (hh : h.IsHermitian)
    {χ : Fin M → ℂ} {μ : ℝ} (hχ : h *ᵥ χ = (μ : ℂ) • χ) :
    oneBody h * annV χ = annV χ * oneBody h - (μ : ℂ) • annV χ := by
  rw [annV_mul_oneBody, hh.eq, hχ, annV_smul, Complex.star_def, Complex.conj_ofReal]
  abel

/-- `(Σ h_ij c_i† c_j)† = Σ (h†)_ij c_i† c_j`. -/
lemma conjTranspose_oneBody (h : Matrix (Fin M) (Fin M) ℂ) : (oneBody h)ᴴ = oneBody hᴴ := by
  simp only [oneBody, conjTranspose_sum, conjTranspose_smul, conjTranspose_mul, ann,
    conjTranspose_conjTranspose, conjTranspose_apply]
  rw [Finset.sum_comm]

lemma oneBody_isHermitian {h : Matrix (Fin M) (Fin M) ℂ} (hh : h.IsHermitian) :
    (oneBody h).IsHermitian := by
  rw [IsHermitian, conjTranspose_oneBody, hh.eq]

/-- **Annihilators of eigen-orbitals evolve by a phase**: if `h χ = μ χ` then
`e^{iHt} c(χ) e^{-iHt} = e^{-iμt} c(χ)` for `H = Σ h_ij c_i† c_j`. -/
theorem heis_annV_of_eigen {h : Matrix (Fin M) (Fin M) ℂ} (hh : h.IsHermitian) {χ : Fin M → ℂ}
    {μ : ℝ} (hχ : h *ᵥ χ = (μ : ℂ) • χ) (t : ℝ) :
    heis (oneBody h) t (toFockCLM (annV χ)) =
      Complex.exp (-I * μ * t) • toFockCLM (annV χ) := by
  have hH := oneBody_isHermitian hh
  have hcomm : toFockCLM (oneBody h) * toFockCLM (annV χ) =
      toFockCLM (annV χ) * toFockCLM (oneBody h) - (μ : ℂ) • toFockCLM (annV χ) := by
    rw [← map_mul, oneBody_mul_annV_of_eigen hh hχ, map_sub, map_mul, map_smul]
  apply ContinuousLinearMap.coe_injective
  refine (hH.eigenvectorBasis.toBasis).ext fun n => ?_
  simp only [OrthonormalBasis.coe_toBasis, ContinuousLinearMap.coe_coe]
  set φ := hH.eigenvectorBasis n
  set E := hH.eigenvalues n
  have hφ : toFockCLM (oneBody h) φ = (E : ℂ) • φ := toFockCLM_eigenvectorBasis hH n
  have hAφ : toFockCLM (oneBody h) (toFockCLM (annV χ) φ) =
      ((E - μ : ℝ) : ℂ) • toFockCLM (annV χ) φ := by
    have := congrArg (fun T : Fock M →L[ℂ] Fock M => T φ) hcomm
    simp only [mul_apply_eq_comp, _root_.sub_apply, _root_.smul_apply] at this
    rw [this, hφ, map_smul, ← sub_smul]
    push_cast; rfl
  rw [heis, mul_apply_eq_comp, mul_apply_eq_comp, _root_.smul_apply,
    evol_apply_of_eigen hφ, map_smul, map_smul, evol_apply_of_eigen hAφ, smul_smul]
  congr 1
  rw [← Complex.exp_add]
  congr 1
  push_cast; ring

lemma heis_add (H : FockOp M) (t : ℝ) (A B : Fock M →L[ℂ] Fock M) :
    heis H t (A + B) = heis H t A + heis H t B := by
  simp only [heis, mul_add, add_mul]

lemma heis_smul (H : FockOp M) (t : ℝ) (c : ℂ) (A : Fock M →L[ℂ] Fock M) :
    heis H t (c • A) = c • heis H t A := by
  ext v
  simp only [heis, mul_apply_eq_comp, _root_.smul_apply, map_smul]

lemma heis_sum (H : FockOp M) (t : ℝ) {ι : Type*} (S : Finset ι) (A : ι → Fock M →L[ℂ] Fock M) :
    heis H t (∑ k ∈ S, A k) = ∑ k ∈ S, heis H t (A k) := by
  simp only [heis, Finset.mul_sum, Finset.sum_mul]

/-- Expansion of a site annihilator in the eigen-orbitals `u_k` of `h`:
`c_i = Σ_k (u_k)_i c(u_k)`. -/
lemma ann_eq_sum_annV {h : Matrix (Fin M) (Fin M) ℂ} (hh : h.IsHermitian) (i : Fin M) :
    ann i = ∑ k, (hh.eigenvectorBasis k i) • annV (⇑(hh.eigenvectorBasis k)) := by
  have hrep := hh.eigenvectorBasis.sum_repr' (EuclideanSpace.single i (1 : ℂ))
  have hsingle : (Pi.single i 1 : Fin M → ℂ) =
      ∑ k, star (hh.eigenvectorBasis k i) • ⇑(hh.eigenvectorBasis k) := by
    have := congrArg (fun v : EuclideanSpace ℂ (Fin M) => (v : Fin M → ℂ)) hrep
    simp only [EuclideanSpace.inner_single_right, one_mul, WithLp.ofLp_sum, WithLp.ofLp_smul,
      PiLp.ofLp_single] at this
    rw [← this]
    rfl
  rw [ann_eq_annV, hsingle, annV_sum]
  simp only [annV_smul, star_star]

lemma creV_single (j : Fin M) : creV (Pi.single j 1) = cre j := by
  rw [creV, Finset.sum_eq_single j]
  · simp
  · intro b _ hb; simp [Pi.single_eq_of_ne hb]
  · simp

/-- **The anticommutator of a free evolution**: for `H = Σ h_ij c_i† c_j`,
`{c_i(t), c_j†} = Σ_k (u_k)_i (u_k)_j^* e^{-iλ_k t}`, a multiple of the identity. -/
theorem heis_ann_anticomm {h : Matrix (Fin M) (Fin M) ℂ} (hh : h.IsHermitian) (i j : Fin M)
    (t : ℝ) :
    heis (oneBody h) t (annOp i) * creOp j + creOp j * heis (oneBody h) t (annOp i) =
      (∑ k, hh.eigenvectorBasis k i * star (hh.eigenvectorBasis k j) *
        Complex.exp (-I * (hh.eigenvalues k : ℂ) * t)) • (1 : Fock M →L[ℂ] Fock M) := by
  have hev : ∀ k, h *ᵥ ⇑(hh.eigenvectorBasis k) = ((hh.eigenvalues k : ℝ) : ℂ) •
      ⇑(hh.eigenvectorBasis k) := fun k => by
    rw [hh.mulVec_eigenvectorBasis k, ← Complex.coe_smul]
  rw [annOp, ann_eq_sum_annV hh i, map_sum, heis_sum]
  simp only [map_smul, heis_smul]
  simp_rw [heis_annV_of_eigen hh (hev _), smul_smul, ← map_smul, ← map_sum]
  rw [creOp, ← map_mul, ← map_mul, ← map_add, ← map_one toFockCLM, ← map_smul]
  congr 1
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_smul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_mul_assoc, mul_smul_comm, ← smul_add, ← creV_single, annV_mul_creV_add, smul_smul]
  congr 1
  simp only [dotProduct, Pi.star_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-- **Spectral form of the free Green's function**: `(z - h)⁻¹ = Σ_k u_k u_k† / (z - λ_k)`. -/
theorem greenFree_eq_sum {h : Matrix (Fin M) (Fin M) ℂ} (hh : h.IsHermitian) {z : ℂ}
    (hz : 0 < z.im) (i j : Fin M) :
    greenFree h z i j = ∑ k, hh.eigenvectorBasis k i * star (hh.eigenvectorBasis k j) /
      (z - hh.eigenvalues k) := by
  set U : Matrix (Fin M) (Fin M) ℂ := (hh.eigenvectorUnitary : Matrix (Fin M) (Fin M) ℂ) with hUdef
  have hU1 : U * star U = 1 := Unitary.coe_mul_star_self _
  have hU2 : star U * U = 1 := Unitary.coe_star_mul_self _
  have hne : ∀ k, z - (hh.eigenvalues k : ℂ) ≠ 0 := by
    intro k h0; have := congrArg Complex.im h0; simp at this; linarith
  have hspec : h = U * diagonal (fun k => (hh.eigenvalues k : ℂ)) * star U := by
    conv_lhs => rw [hh.spectral_theorem]
    rfl
  have hzh : z • (1 : Matrix (Fin M) (Fin M) ℂ) - h =
      U * diagonal (fun k => z - (hh.eigenvalues k : ℂ)) * star U := by
    have h1 : z • (1 : Matrix (Fin M) (Fin M) ℂ) = U * diagonal (fun _ => z) * star U := by
      rw [← smul_one_eq_diagonal, mul_smul_comm, mul_one, smul_mul_assoc, hU1]
    rw [h1]
    conv_lhs => rw [hspec]
    rw [← sub_mul, ← mul_sub, diagonal_sub]
  have hinv : (z • (1 : Matrix (Fin M) (Fin M) ℂ) - h) *
      (U * diagonal (fun k => (z - (hh.eigenvalues k : ℂ))⁻¹) * star U) = 1 := by
    rw [hzh]
    calc U * diagonal (fun k => z - (hh.eigenvalues k : ℂ)) * star U *
          (U * diagonal (fun k => (z - (hh.eigenvalues k : ℂ))⁻¹) * star U)
        = U * (diagonal (fun k => z - (hh.eigenvalues k : ℂ)) * (star U * U) *
          diagonal (fun k => (z - (hh.eigenvalues k : ℂ))⁻¹)) * star U := by
          simp only [mul_assoc]
      _ = 1 := by
          rw [hU2, mul_one, diagonal_mul_diagonal]
          simp only [mul_inv_cancel₀ (hne _)]
          rw [show (diagonal fun _ => (1 : ℂ) : Matrix (Fin M) (Fin M) ℂ) = 1 from diagonal_one,
            mul_one, hU1]
  rw [greenFree, Matrix.inv_eq_right_inv hinv, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_apply, Finset.sum_eq_single k (fun b _ hb => by simp [hb])
    (by simp)]
  simp [hUdef, star_apply, div_eq_mul_inv]
  ring

/-- The retarded Green's function of a one-body Hamiltonian in time, in any normalized state. -/
theorem greenRet_oneBody {h : Matrix (Fin M) (Fin M) ℂ} (hh : h.IsHermitian) {Ψ : Fock M}
    (hΨ : ‖Ψ‖ = 1) (i j : Fin M) {t : ℝ} (ht : 0 < t) :
    greenRet (oneBody h) Ψ i j t = -I * ∑ k, hh.eigenvectorBasis k i *
      star (hh.eigenvectorBasis k j) * Complex.exp (-I * (hh.eigenvalues k : ℂ) * t) := by
  rw [greenRet, ite_eq_left ht, heis_ann_anticomm hh i j t, _root_.smul_apply,
    _root_.one_apply_eq_self, inner_smul_right, inner_self_eq_norm_sq_to_K, hΨ]
  simp

/-- **The free Green's function (O1)**: for `H = Σ h_ij c_i† c_j` with `h` Hermitian, the
retarded Green's function in *every* normalized state is `G(z) = (z - h)⁻¹`. -/
theorem greenMat_oneBody {h : Matrix (Fin M) (Fin M) ℂ} (hh : h.IsHermitian) {Ψ : Fock M}
    (hΨ : ‖Ψ‖ = 1) {z : ℂ} (hz : 0 < z.im) : greenMat (oneBody h) Ψ z = greenFree h z := by
  ext i j
  rw [greenFree_eq_sum hh hz, greenMat, of_apply]
  refine greenZ_eq_sum_of_greenRet _ (fun k => hh.eigenvalues k) (fun t ht => ?_) hz
  rw [greenRet_oneBody hh hΨ i j ht]

lemma oneBody_mulVec_vac (h : Matrix (Fin M) (Fin M) ℂ) :
    oneBody h *ᵥ (vac : Finset (Fin M) → ℂ) = 0 := by
  simp [oneBody, sum_mulVec, smul_mulVec, ← mulVec_mulVec, ann_mulVec_vac]

end QM.Green
