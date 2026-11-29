/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.Green.Representability

/-!
# One mode: every representable Green's function is free

With a single fermionic mode (one spin-orbital; the "one-point model" of the Green's-function
literature) the Pauli principle `n² = n` leaves no room for an interaction: every two-body operator
vanishes, and every Hermitian number-conserving Hamiltonian is `ε n + c`. A constant shift does not
change the Green's function, so every N-representable Green's function, pure or ensemble, is the
free one `(z - ε)⁻¹`, and every V-representable one is the free Green's function of its own `h`.

## Main results

* `greenMat_add_const`: `H` and `H + c` have the same Green's function.
* `cre_mul_self`: `c_i† c_i† = 0`.
* `twoBody_eq_zero_of_one_mode` (**O2**): with one mode, every two-body operator vanishes.
* `eq_oneBody_add_const_of_one_mode` (**O2**): with one mode, every Hermitian number-conserving `H`
  is `ε n + c`.
* `isNRepGreen_one_mode`, `isNRepGreenPure_one_mode` (**O3**): every N-representable Green's
  function of one mode is `(z - ε)⁻¹` for some real `ε`.
* `isVRepGreen_one_mode` (**O3**): every V-representable Green's function of one mode is the free
  Green's function `(z - h)⁻¹` of the one-body part `h` that represents it.
-/

namespace QM.Green

open Matrix Complex QM.ManyBody

variable {M : ℕ}

/-! ### A constant shift of `H` -/

/-- `e^{-i(H + c)t} = e^{-ict} e^{-iHt}`. -/
lemma evol_add_const {H : FockOp M} (hH : H.IsHermitian) (c : ℝ) (t : ℝ) :
    evol (H + (c : ℂ) • 1) t = Complex.exp (-(t : ℂ) * I * c) • evol H t := by
  apply ContinuousLinearMap.coe_injective
  refine (hH.eigenvectorBasis.toBasis).ext fun n => ?_
  simp only [OrthonormalBasis.coe_toBasis, ContinuousLinearMap.coe_coe, _root_.smul_apply]
  have hφ := toFockCLM_eigenvectorBasis hH n
  have hφc : toFockCLM (H + (c : ℂ) • 1) (hH.eigenvectorBasis n) =
      ((hH.eigenvalues n + c : ℝ) : ℂ) • hH.eigenvectorBasis n := by
    rw [map_add, map_smul, map_one, _root_.add_apply, _root_.smul_apply,
      _root_.one_apply_eq_self, hφ, ← add_smul]
    push_cast; rfl
  rw [evol_apply_of_eigen hφc, evol_apply_of_eigen hφ, smul_smul, ← Complex.exp_add]
  congr 2
  push_cast; ring

/-- `e^{i(H + c)t} A e^{-i(H + c)t} = e^{iHt} A e^{-iHt}`. -/
lemma heis_add_const {H : FockOp M} (hH : H.IsHermitian) (c t : ℝ) (A : Fock M →L[ℂ] Fock M) :
    heis (H + (c : ℂ) • 1) t A = heis H t A := by
  ext v
  simp only [heis, mul_apply_eq_comp, evol_add_const hH, _root_.smul_apply, map_smul, smul_smul]
  rw [← Complex.exp_add]
  have : -(t : ℂ) * I * c + -((-t : ℝ) : ℂ) * I * c = 0 := by push_cast; ring
  rw [this, Complex.exp_zero, one_smul]

/-- `H` and `H + c` have the same Green's function. -/
theorem greenMat_add_const {H : FockOp M} (hH : H.IsHermitian) (c : ℝ) (Ψ : Fock M) (z : ℂ) :
    greenMat (H + (c : ℂ) • 1) Ψ z = greenMat H Ψ z := by
  have h : ∀ i j t, greenRet (H + (c : ℂ) • 1) Ψ i j t = greenRet H Ψ i j t := by
    intro i j t
    simp only [greenRet, heis_add_const hH]
  ext i j
  simp only [greenMat, of_apply, greenZ, h]

/-! ### One mode -/

lemma cre_mul_self (i : Fin M) : cre i * cre i = (0 : FockOp M) := by
  have h := cre_mul_cre_add i i
  rw [← two_smul ℂ] at h
  exact (smul_eq_zero.mp h).resolve_left two_ne_zero

/-- **O2 (no interaction in one mode)**: with a single mode every two-body operator vanishes. -/
theorem twoBody_eq_zero_of_one_mode (V : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ) :
    twoBody V = (0 : FockOp 1) := by
  simp [twoBody, cre_mul_self]

lemma finset_fin_one (s : Finset (Fin 1)) : s = ∅ ∨ s = {0} := by
  rcases Finset.eq_empty_or_nonempty s with h | ⟨x, hx⟩
  · exact Or.inl h
  · right
    ext y
    simp only [Finset.mem_singleton, Fin.fin_one_eq_zero y]
    simpa [Fin.fin_one_eq_zero x] using hx

lemma univ_finset_fin_one : (Finset.univ : Finset (Finset (Fin 1))) = {∅, {0}} := by decide

lemma oneBody_one_mode_apply (ε : ℂ) (s t : Finset (Fin 1)) :
    oneBody (of fun _ _ => ε) s t = if s = t ∧ s = {0} then ε else 0 := by
  rcases finset_fin_one s with rfl | rfl <;> rcases finset_fin_one t with rfl | rfl <;>
    simp [oneBody, Matrix.mul_apply, cre, ann_apply, jwSign, below, univ_finset_fin_one,
      Finset.sum_pair (show (∅ : Finset (Fin 1)) ≠ {0} by decide)]

lemma coe_re_of_isHermitian {H : FockOp M} (hH : H.IsHermitian) (s : Finset (Fin M)) :
    (((H s s).re : ℝ) : ℂ) = H s s := by
  have h := hH.apply s s
  rw [Complex.star_def] at h
  exact Complex.conj_eq_iff_re.mp h

/-- **O2 (one mode)**: every Hermitian number-conserving `H` on one mode is `ε n + c`. -/
theorem eq_oneBody_add_const_of_one_mode {H : FockOp 1} (hH : H.IsHermitian)
    (hc : IsNumConserving H) :
    ∃ ε c : ℝ, H = oneBody (of fun _ _ => (ε : ℂ)) + (c : ℂ) • 1 := by
  refine ⟨(H {0} {0}).re - (H ∅ ∅).re, (H ∅ ∅).re, ?_⟩
  ext s t
  rw [Matrix.add_apply, Matrix.smul_apply, oneBody_one_mode_apply, Matrix.one_apply]
  rcases finset_fin_one s with rfl | rfl <;> rcases finset_fin_one t with rfl | rfl
  · simp [coe_re_of_isHermitian hH]
  · simp [apply_eq_zero_of_card_ne hc (show (∅ : Finset (Fin 1)).card ≠ ({0} : Finset (Fin 1)).card
      by decide)]
  · simp [apply_eq_zero_of_card_ne hc (show ({0} : Finset (Fin 1)).card ≠ (∅ : Finset (Fin 1)).card
      by decide)]
  · simp [coe_re_of_isHermitian hH]

lemma isHermitian_const_one_mode (ε : ℝ) :
    (of fun _ _ => (ε : ℂ) : Matrix (Fin 1) (Fin 1) ℂ).IsHermitian := by
  ext i j; simp [conjTranspose_apply]

/-- **O3 (N-representable, one mode)**: every N-representable Green's function of a single mode is
free, `G(z) = (z - ε)⁻¹` for some real `ε`. -/
theorem isNRepGreen_one_mode {N : ℕ} {G : ℂ → Matrix (Fin 1) (Fin 1) ℂ}
    (hG : IsNRepGreen N G) :
    ∃ ε : ℝ, ∀ z, 0 < z.im → G z = greenFree (of fun _ _ => (ε : ℂ)) z := by
  obtain ⟨H, hH, hc, n, w, Ψ, E, hens, -, hGz⟩ := hG
  obtain ⟨ε, c, rfl⟩ := eq_oneBody_add_const_of_one_mode hH hc
  have hh := isHermitian_const_one_mode ε
  refine ⟨ε, fun z hz => ?_⟩
  rw [hGz z hz, greenEns]
  simp_rw [greenMat_add_const (oneBody_isHermitian hh), greenMat_oneBody hh (hens.2.2 _).1 hz]
  rw [← Finset.sum_smul, ← Complex.ofReal_sum, hens.2.1, Complex.ofReal_one, one_smul]

/-- **O3 (pure states, one mode)**. -/
theorem isNRepGreenPure_one_mode {N : ℕ} {G : ℂ → Matrix (Fin 1) (Fin 1) ℂ}
    (hG : IsNRepGreenPure N G) :
    ∃ ε : ℝ, ∀ z, 0 < z.im → G z = greenFree (of fun _ _ => (ε : ℂ)) z := by
  obtain ⟨H, hH, hc, Ψ, E, hN, -, hGz⟩ := hG
  obtain ⟨ε, c, rfl⟩ := eq_oneBody_add_const_of_one_mode hH hc
  have hh := isHermitian_const_one_mode ε
  exact ⟨ε, fun z hz => by
    rw [hGz z hz, greenMat_add_const (oneBody_isHermitian hh), greenMat_oneBody hh hN.1 hz]⟩

/-- **O3 (V-representable, one mode)**: a V-representable Green's function of a single mode is the
free Green's function of the one-body part that represents it; the interaction drops out. -/
theorem isVRepGreen_one_mode {V : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ} {N : ℕ}
    {G : ℂ → Matrix (Fin 1) (Fin 1) ℂ} (hG : IsVRepGreen V N G) :
    ∃ h : Matrix (Fin 1) (Fin 1) ℂ, h.IsHermitian ∧ ∀ z, 0 < z.im → G z = greenFree h z := by
  obtain ⟨h, hh, n, w, Ψ, E, hens, -, hGz⟩ := hG
  refine ⟨h, hh, fun z hz => ?_⟩
  rw [hGz z hz, greenEns, ham, twoBody_eq_zero_of_one_mode, add_zero]
  simp_rw [greenMat_oneBody hh (hens.2.2 _).1 hz]
  rw [← Finset.sum_smul, ← Complex.ofReal_sum, hens.2.1, Complex.ofReal_one, one_smul]

end QM.Green
