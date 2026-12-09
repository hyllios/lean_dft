/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import ForMathlib.Analysis.Matrix.Spectrum
import QM.ManyBody.Lattice.FluxPhase

/-!
# The flux phase of a single square plaquette

The smallest instance of the ladder flux-phase theorem: one square (the ladder with two rungs),
all four hopping moduli equal to `1`, two electrons (half filling).

* With flux `π` (`plaquettePi`), `T² = 2`. The levels are `±√2`, each twice, so `E = -2√2`.
* With flux `0` (`plaquetteZero`), `T³ = 4 T`. The levels are `2, 0, 0, -2`, so `E = -2`.
* `plaquette_flux_phase`: every choice of phases on the four unit-modulus bonds has energy
  `≥ -2√2`; `plaquettePi` attains the bound and zero flux misses it.

The eigenvalues are read off from the polynomial identities: an eigenvalue `λ` of a Hermitian `T`
with `T² = c` satisfies `λ² = c`, and one of `T` with `T³ = 4T` satisfies `λ³ = 4λ`.

## Main results

* `QM.ManyBody.fermiSeaEnergy_plaquettePi`: `E = -2√2`.
* `QM.ManyBody.fermiSeaEnergy_plaquetteZero`: `E = -2`.
* `QM.ManyBody.plaquette_flux_phase`: `-2√2 ≤ E` for all phases.
-/

namespace QM.ManyBody

open Matrix Complex

section Eigen

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T : Matrix ι ι ℂ}

private lemma eigen_mulVec (hT : T.IsHermitian) (k : ι) :
    T *ᵥ ⇑(hT.eigenvectorBasis k) = (hT.eigenvalues k : ℂ) • ⇑(hT.eigenvectorBasis k) := by
  rw [hT.mulVec_eigenvectorBasis, RCLike.real_smul_eq_coe_smul (K := ℂ)]
  rfl

/-- If `M v = μ v` and `M v = ν v` for an eigenvector `v`, then `μ = ν`. -/
private lemma eq_of_smul_eigen (hT : T.IsHermitian) (k : ι) {μ ν : ℂ}
    (h : μ • ⇑(hT.eigenvectorBasis k) = ν • ⇑(hT.eigenvectorBasis k)) : μ = ν := by
  have := congrArg (fun w => star ⇑(hT.eigenvectorBasis k) ⬝ᵥ w) h
  simpa [dotProduct_smul, hT.star_dotProduct_eigenvectorBasis] using this

/-- If `T² = c`, every eigenvalue satisfies `λ² = c`. -/
theorem eigenvalues_sq_of_mul_self (hT : T.IsHermitian) {c : ℝ}
    (h : T * T = (c : ℂ) • (1 : Matrix ι ι ℂ)) (k : ι) : hT.eigenvalues k ^ 2 = c := by
  have h1 : (T * T) *ᵥ ⇑(hT.eigenvectorBasis k) =
      ((hT.eigenvalues k : ℂ) ^ 2) • ⇑(hT.eigenvectorBasis k) := by
    rw [← mulVec_mulVec, eigen_mulVec, mulVec_smul, eigen_mulVec, smul_smul, sq]
  rw [h, smul_mulVec, one_mulVec] at h1
  exact_mod_cast (eq_of_smul_eigen hT k h1).symm

/-- If `T³ = 4 T`, every eigenvalue satisfies `λ³ = 4 λ`. -/
theorem eigenvalues_cube_of_mul_self (hT : T.IsHermitian)
    (h : T * T * T = (4 : ℂ) • T) (k : ι) : hT.eigenvalues k ^ 3 = 4 * hT.eigenvalues k := by
  have h1 : (T * T * T) *ᵥ ⇑(hT.eigenvectorBasis k) =
      ((hT.eigenvalues k : ℂ) ^ 3) • ⇑(hT.eigenvectorBasis k) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, eigen_mulVec, mulVec_smul, eigen_mulVec, smul_smul,
      mulVec_smul, eigen_mulVec, smul_smul]
    ring_nf
  rw [h, smul_mulVec, eigen_mulVec, smul_smul] at h1
  exact_mod_cast (eq_of_smul_eigen hT k h1).symm

/-- `Σ_k λ_k² = Re Tr T²`. -/
theorem sum_eigenvalues_sq (hT : T.IsHermitian) :
    ∑ k, hT.eigenvalues k ^ 2 = (T * T).trace.re := by
  rw [hT.trace_mul_eq_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [eigen_mulVec, dotProduct_smul, hT.star_dotProduct_eigenvectorBasis, smul_eq_mul, mul_one]
  simp [sq]

end Eigen

/-- The square plaquette with flux `π`: hoppings `1` on one leg and the rungs, `-1` on the other
leg. -/
noncomputable def plaquettePi : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  piFluxLadder (fun _ => 1) (fun _ => 1)

/-- The square plaquette with flux `0`: all four hoppings equal to `1`. -/
def plaquetteZero : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  ladderHop (fun _ => 1) (fun _ => 1) (fun _ => 1)

private lemma plaquettePi_eq : plaquettePi =
    fromBlocks !![0, 1; 1, 0] 1 1 !![0, -1; -1, 0] := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [plaquettePi, piFluxLadder, ladderHop, legHop]

private lemma plaquetteZero_eq : plaquetteZero =
    fromBlocks !![0, 1; 1, 0] 1 1 !![0, 1; 1, 0] := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [plaquetteZero, ladderHop, legHop]

theorem plaquettePi_isHermitian : plaquettePi.IsHermitian := by
  rw [plaquettePi_eq]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;> simp

theorem plaquetteZero_isHermitian : plaquetteZero.IsHermitian := by
  rw [plaquetteZero_eq]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;> simp

private lemma plaquettePi_sq : plaquettePi * plaquettePi = ((2 : ℝ) : ℂ) • 1 := by
  rw [plaquettePi_eq, fromBlocks_multiply]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp <;> norm_num

private lemma plaquetteZero_cube :
    plaquetteZero * plaquetteZero * plaquetteZero = (4 : ℂ) • plaquetteZero := by
  rw [plaquetteZero_eq, fromBlocks_multiply, fromBlocks_multiply]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

private lemma trace_plaquettePi : plaquettePi.trace = 0 := by
  rw [plaquettePi_eq]
  simp [trace, Fintype.sum_sum_type, Fin.sum_univ_two]

private lemma trace_plaquetteZero : plaquetteZero.trace = 0 := by
  rw [plaquetteZero_eq]
  simp [trace, Fintype.sum_sum_type, Fin.sum_univ_two]

private lemma trace_plaquetteZero_sq : (plaquetteZero * plaquetteZero).trace = 8 := by
  rw [plaquetteZero_eq, fromBlocks_multiply]
  simp [trace, Fintype.sum_sum_type, Fin.sum_univ_two]
  norm_num

/-- **The π-flux plaquette**: the half-filled energy is `-2√2`. -/
theorem fermiSeaEnergy_plaquettePi : fermiSeaEnergy plaquettePi = -2 * √2 := by
  have hT := plaquettePi_isHermitian
  rw [fermiSeaEnergy_eq hT, hT.trace_cfc_abs, trace_plaquettePi, Complex.zero_re]
  have habs : ∀ k, |hT.eigenvalues k| = √2 := fun k => by
    rw [← Real.sqrt_sq_eq_abs, eigenvalues_sq_of_mul_self hT plaquettePi_sq k]
  simp only [habs, Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  ring

/-- **The zero-flux plaquette**: the half-filled energy is `-2`. -/
theorem fermiSeaEnergy_plaquetteZero : fermiSeaEnergy plaquetteZero = -2 := by
  have hT := plaquetteZero_isHermitian
  rw [fermiSeaEnergy_eq_sum hT]
  -- every level is `0` or `±2`, so `min (λ, 0) = (λ - λ²/2)/2`
  have hmin : ∀ k, min (hT.eigenvalues k) 0 =
      (hT.eigenvalues k - hT.eigenvalues k ^ 2 / 2) / 2 := by
    intro k
    have h3 := eigenvalues_cube_of_mul_self hT plaquetteZero_cube k
    have : hT.eigenvalues k * (hT.eigenvalues k - 2) * (hT.eigenvalues k + 2) = 0 := by
      linear_combination h3
    rcases mul_eq_zero.mp this with h | h
    · rcases mul_eq_zero.mp h with h | h
      · rw [h]; norm_num
      · rw [show hT.eigenvalues k = 2 by linarith]; norm_num
    · rw [show hT.eigenvalues k = -2 by linarith]; norm_num
  simp only [hmin]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_div, sum_eigenvalues_sq hT,
    trace_plaquetteZero_sq]
  have hsum : ∑ k, hT.eigenvalues k = 0 := by
    have h := hT.trace_eq_sum_eigenvalues
    rw [trace_plaquetteZero] at h
    simpa using (congrArg Complex.re h).symm
  rw [hsum]
  norm_num

/-- **The flux phase of the square plaquette.** For every choice of phases on the four bonds of a
square with unit hopping moduli (one plaquette of the two-leg ladder), the half-filled energy is at
least `-2√2`, the energy of the π-flux plaquette. -/
theorem plaquette_flux_phase (tL tR : ℕ → ℂ) (r : Fin 2 → ℂ) (hL : ‖tL 0‖ = 1)
    (hR : ‖tR 0‖ = 1) (hr : ∀ j, ‖r j‖ = 1) :
    -2 * √2 ≤ fermiSeaEnergy (ladderHop tL tR r) := by
  have h := ladder_flux_phase tL tR r fun j hj => by
    obtain rfl : j = 0 := by omega
    rw [hL, hR]
  have hpi : piFluxLadder tL r = plaquettePi := by
    rw [plaquettePi, piFluxLadder, piFluxLadder, ladderHop, ladderHop]
    have h1 : legHop 2 (fun j => (‖tL j‖ : ℂ)) = legHop 2 (fun j => (‖(1 : ℂ)‖ : ℂ)) :=
      legHop_congr fun j hj => by obtain rfl : j = 0 := by omega
                                  rw [hL, norm_one]
    have h2 : legHop 2 (fun j => -(‖tL j‖ : ℂ)) = legHop 2 (fun j => -(‖(1 : ℂ)‖ : ℂ)) :=
      legHop_congr fun j hj => by obtain rfl : j = 0 := by omega
                                  rw [hL, norm_one]
    have h3 : (fun j => (‖r j‖ : ℂ)) = fun j : Fin 2 => (‖(1 : ℂ)‖ : ℂ) := by
      funext j; rw [hr j, norm_one]
    rw [h1, h2, h3]
  rw [hpi, fermiSeaEnergy_plaquettePi] at h
  exact h

/-- Zero flux is not optimal: the π-flux plaquette has strictly lower energy. -/
theorem fermiSeaEnergy_plaquettePi_lt_zero :
    fermiSeaEnergy plaquettePi < fermiSeaEnergy plaquetteZero := by
  rw [fermiSeaEnergy_plaquettePi, fermiSeaEnergy_plaquetteZero]
  have : (1 : ℝ) < √2 := by
    rw [show (1 : ℝ) = √1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

end QM.ManyBody
