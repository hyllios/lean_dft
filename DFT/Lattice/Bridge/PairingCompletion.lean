/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.BogoliubovVacuum

/-!
# Projector completion for two paired sites

The mode order is A up, A down, B up, B down. Only the two onsite
traces and the full anomalous matrix are fixed.

## Main results

* `projector_iff` characterizes all normal completions when the pair
  amplitudes are nonzero and have distinct magnitudes.
* `vacuum_condition` gives the resulting test on the prescribed densities.
-/

namespace DFT.Lattice.Bridge.Pairing

open Matrix QM.ManyBody
noncomputable section

private abbrev Mat := Matrix (Fin 4) (Fin 4) ℂ

/-- Onsite pair amplitudes in down-up order, with all intersite entries zero. -/
def onsite (a b : ℂ) : Mat :=
  !![0, -a, 0, 0; a, 0, 0, 0; 0, 0, 0, -b; 0, 0, b, 0]

/-- A scalar normal block on each site. -/
def siteScalar (x y : ℂ) : Mat := diagonal ![x, x, y, y]

variable {a b : ℂ} {γ : Mat} {nA nB : ℝ}

private lemma pair_square (a b : ℂ) :
    (onsite a b)ᴴ * onsite a b = siteScalar (↑(‖a‖ ^ 2)) (↑(‖b‖ ^ 2)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [onsite, siteScalar, Matrix.mul_apply, Fin.sum_univ_four, diagonal,
      Complex.sq_norm, Complex.normSq_eq_conj_mul_self]

private lemma pair_square' (a b : ℂ) :
    onsite a b * (onsite a b)ᴴ = siteScalar (↑(‖a‖ ^ 2)) (↑(‖b‖ ^ 2)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [onsite, siteScalar, Matrix.mul_apply, Fin.sum_univ_four, diagonal,
      Complex.sq_norm, Complex.mul_conj]

private lemma block_conditions
    (h : nambuMatrix γ (onsite a b) * nambuMatrix γ (onsite a b) =
      nambuMatrix γ (onsite a b)) :
    γ * γ + siteScalar (↑(‖a‖ ^ 2)) (↑(‖b‖ ^ 2)) = γ ∧
    onsite a b * γ = γᵀ * onsite a b := by
  rw [nambuMatrix, fromBlocks_multiply, fromBlocks_inj] at h
  refine ⟨by rw [← pair_square]; exact h.1, ?_⟩
  have he := h.2.2.1
  rw [Matrix.sub_mul, Matrix.one_mul] at he
  exact add_right_cancel (b := onsite a b - γᵀ * onsite a b) (he.trans (by abel))

private lemma site_blocks {x y : ℂ} (h : γ * γ + siteScalar x y = γ)
    (i j : Fin 4) (hd : ![x, x, y, y] i ≠ ![x, x, y, y] j) : γ i j = 0 := by
  have hc : γ * siteScalar x y = siteScalar x y * γ := by
    rw [eq_sub_of_add_eq' h, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  have hij := congrArg (fun A => A i j) hc
  change (γ * diagonal ![x, x, y, y]) i j = (diagonal ![x, x, y, y] * γ) i j at hij
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm] at hij
  exact (mul_eq_zero.mp (show (![x, x, y, y] i - ![x, x, y, y] j) * γ i j = 0 by
    rw [sub_mul, hij, sub_self])).resolve_left (sub_ne_zero.mpr hd)

private lemma spin_blocks (ha : a ≠ 0) (hb : b ≠ 0)
    (ht : onsite a b * γ = γᵀ * onsite a b) :
    γ 0 0 = γ 1 1 ∧ γ 0 1 = 0 ∧ γ 2 2 = γ 3 3 ∧ γ 2 3 = 0 := by
  have eq (i j) := congrArg (fun A => A i j) ht
  have h₁ := eq 0 1
  have h₂ := eq 1 1
  have h₃ := eq 2 3
  have h₄ := eq 3 3
  simp [onsite, Matrix.mul_apply, Fin.sum_univ_four] at h₁ h₂ h₃ h₄
  refine ⟨mul_left_cancel₀ ha ?_, mul_left_cancel₀ ha ?_,
    mul_left_cancel₀ hb ?_, mul_left_cancel₀ hb ?_⟩
  · linear_combination -h₁
  · linear_combination h₂ / 2
  · linear_combination -h₃
  · linear_combination h₄ / 2

private lemma scalar_forced (ha : a ≠ 0) (hb : b ≠ 0) (hne : ‖a‖ ≠ ‖b‖)
    (hγ : γ.IsHermitian) (hA : γ 0 0 + γ 1 1 = ↑nA) (hB : γ 2 2 + γ 3 3 = ↑nB)
    (hs : γ * γ + siteScalar (↑(‖a‖ ^ 2)) (↑(‖b‖ ^ 2)) = γ)
    (ht : onsite a b * γ = γᵀ * onsite a b) :
    γ = siteScalar (↑(nA / 2)) (↑(nB / 2)) := by
  have hd : (↑(‖a‖ ^ 2) : ℂ) ≠ ↑(‖b‖ ^ 2) := by
    intro he
    exact hne ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (Complex.ofReal_injective he))
  obtain ⟨he, hu, hf, hv⟩ := spin_blocks ha hb ht
  have ha' : γ 1 1 = ↑(nA / 2) := by rw [he] at hA; push_cast; linear_combination hA / 2
  have hb' : γ 3 3 = ↑(nB / 2) := by rw [hf] at hB; push_cast; linear_combination hB / 2
  have hu' : γ 1 0 = 0 := by rw [← hγ.apply, hu, star_zero]
  have hv' : γ 3 2 = 0 := by rw [← hγ.apply, hv, star_zero]
  ext i j
  fin_cases i <;> fin_cases j <;> first
    | exact site_blocks hs _ _ hd
    | exact site_blocks hs _ _ hd.symm
    | simp [siteScalar, diagonal, he, hf, hu, hv, hu', hv', ha', hb']

private lemma scalar_square {p q : ℝ} :
    siteScalar (↑p) (↑q) * siteScalar (↑p) (↑q) +
      siteScalar (↑(‖a‖ ^ 2)) (↑(‖b‖ ^ 2)) = siteScalar (↑p) (↑q) ↔
      p * (1 - p) = ‖a‖ ^ 2 ∧ q * (1 - q) = ‖b‖ ^ 2 := by
  unfold siteScalar
  rw [diagonal_mul_diagonal, diagonal_add, diagonal_injective.eq_iff]
  constructor
  · intro h
    have hp : (↑p : ℂ) * ↑p + ↑(‖a‖ ^ 2) = ↑p := congrFun h 0
    have hq : (↑q : ℂ) * ↑q + ↑(‖b‖ ^ 2) = ↑q := congrFun h 2
    norm_cast at hp hq
    constructor <;> linarith
  · rintro ⟨hp, hq⟩
    have hp' : (↑p : ℂ) * ↑p + ↑(‖a‖ ^ 2) = ↑p := by norm_cast; linarith
    have hq' : (↑q : ℂ) * ↑q + ↑(‖b‖ ^ 2) = ↑q := by norm_cast; linarith
    funext i
    fin_cases i
    · exact hp'
    · exact hp'
    · exact hq'
    · exact hq'

private lemma scalar_commute (a b x y : ℂ) :
    onsite a b * siteScalar x y = siteScalar x y * onsite a b ∧
    (onsite a b)ᴴ * siteScalar x y = siteScalar x y * (onsite a b)ᴴ := by
  constructor <;> ext i j <;> unfold siteScalar <;>
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul] <;> fin_cases i <;> fin_cases j <;>
    simp [onsite, mul_comm]

private lemma scalar_projector {p q : ℝ} (ha : p * (1 - p) = ‖a‖ ^ 2)
    (hb : q * (1 - q) = ‖b‖ ^ 2) :
    let G := nambuMatrix (siteScalar (↑p) (↑q)) (onsite a b)
    G * G = G := by
  have hs := scalar_square.mpr (And.intro ha hb)
  obtain ⟨h₁, h₂⟩ := scalar_commute a b (↑p) (↑q)
  have ht : (siteScalar (↑p) (↑q))ᵀ = siteScalar (↑p) (↑q) := diagonal_transpose _
  dsimp only [nambuMatrix]
  rw [fromBlocks_multiply, fromBlocks_inj, pair_square, pair_square', ht]
  refine ⟨hs, ?_, ?_, ?_⟩
  · rw [Matrix.mul_sub, Matrix.mul_one, h₂]
    abel
  · rw [Matrix.sub_mul, Matrix.one_mul, h₁]
    abel
  · rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, eq_sub_of_add_eq' hs]
    abel

/-- Exact projector test with no prior restriction on the intersite or spin coherences. -/
theorem projector_iff (ha : a ≠ 0) (hb : b ≠ 0) (hne : ‖a‖ ≠ ‖b‖)
    (hγ : γ.IsHermitian) (hA : γ 0 0 + γ 1 1 = ↑nA) (hB : γ 2 2 + γ 3 3 = ↑nB) :
    nambuMatrix γ (onsite a b) * nambuMatrix γ (onsite a b) = nambuMatrix γ (onsite a b) ↔
      γ = siteScalar (↑(nA / 2)) (↑(nB / 2)) ∧
      nA / 2 * (1 - nA / 2) = ‖a‖ ^ 2 ∧ nB / 2 * (1 - nB / 2) = ‖b‖ ^ 2 := by
  constructor
  · intro h
    obtain ⟨hs, ht⟩ := block_conditions h
    have hg := scalar_forced ha hb hne hγ hA hB hs ht
    rw [hg] at hs
    exact ⟨hg, scalar_square.mp hs⟩
  · rintro ⟨rfl, hp, hq⟩
    exact scalar_projector hp hq

/-- A defect on either site excludes every vacuum with the prescribed SCDFT data. -/
theorem vacuum_condition {Ψ : Fock 4} {U : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℂ}
    (hv : IsBogoliubovVacuum Ψ U)
    (ha : a ≠ 0) (hb : b ≠ 0) (hne : ‖a‖ ≠ ‖b‖)
    (hα : pairingMatrix (fockDensity Ψ) = onsite a b)
    (hA : rdm1 Ψ 0 0 + rdm1 Ψ 1 1 = ↑nA) (hB : rdm1 Ψ 2 2 + rdm1 Ψ 3 3 = ↑nB) :
    nA / 2 * (1 - nA / 2) = ‖a‖ ^ 2 ∧ nB / 2 * (1 - nB / 2) = ‖b‖ ^ 2 := by
  have hp := hv.projector
  rw [generalizedRDM_blocks hv.unit, hα] at hp
  exact ((projector_iff ha hb hne (rdm1_isHermitian Ψ) hA hB).mp hp).2

end

end DFT.Lattice.Bridge.Pairing
