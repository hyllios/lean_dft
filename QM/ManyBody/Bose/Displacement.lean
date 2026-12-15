/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Bose.Coherent
import QM.ManyBody.BoseMode

/-!
# Displaced number eigenvectors in the original coordinates

## Main results

* `lower_displaced` and `raise_displaced` prove the ladder actions on
  displaced basis states as identities of square-summable sequences.
* `ham_displaced` verifies the eigenvalue equation in the original basis.
-/

namespace QM.ManyBody.BoseMode

open scoped InnerProductSpace ComplexConjugate
noncomputable section

def basisVec (n : ℕ) : Ladder := lp.single 2 n 1

/-- The nth number state after a unitary displacement. -/
def displaced (φ : ℂ) (n : ℕ) := displace φ (basisVec n)

private lemma inner_basis (m : ℕ) (v : Ladder) : ⟪basisVec m, v⟫_ℂ = v m := by
  simp [basisVec, lp.inner_single_left, RCLike.inner_apply]

private lemma flip (U : Ladder ≃ₗᵢ[ℂ] Ladder) (m n : ℕ) :
    conj (U.symm (basisVec m) n) = U (basisVec n) m := by
  have hi := U.symm.inner_map_eq_flip (basisVec m) (basisVec n)
  rw [LinearIsometryEquiv.symm_symm, inner_basis, basisVec, basisVec, lp.inner_single_right] at hi
  simpa [RCLike.inner_apply, basisVec] using hi

private lemma row (U : Ladder ≃ₗᵢ[ℂ] Ladder) (m : ℕ) (z : ℂ) :
    HasSum (fun n => (U (basisVec n) m / rootFact n) * z ^ n) (U (coherent z) m) := by
  have h := coherent_series (U.symm (basisVec m)) z
  rw [U.symm.inner_map_eq_flip, LinearIsometryEquiv.symm_symm, inner_basis] at h
  simp_rw [flip] at h
  exact h

private lemma root_succ (n : ℕ) :
    rootFact (n + 1) = (Real.sqrt (↑n + 1) : ℂ) * rootFact n := by
  simp [rootFact, Nat.factorial_succ, Real.sqrt_mul (by positivity : 0 ≤ (n : ℝ) + 1)]

private lemma sqrt_ne (n : ℕ) : (Real.sqrt (↑n + 1) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos_of_pos (by positivity)).ne'

private lemma shift_row (U : Ladder ≃ₗᵢ[ℂ] Ladder) (m : ℕ) (z : ℂ) :
    HasSum (fun n : ℕ => ((Real.sqrt n : ℂ) * U (basisVec (n - 1)) m / rootFact n) * z ^ n)
      (z * U (coherent z) m) := by
  apply (hasSum_nat_add_iff' 1).mp
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, Real.sqrt_zero,
    Complex.ofReal_zero, zero_mul, zero_div, sub_zero, Nat.add_sub_cancel]
  refine ((row U m z).mul_left z).congr_fun fun n => ?_
  rw [root_succ, Nat.cast_add, Nat.cast_one, mul_div_mul_left _ _ (sqrt_ne n), pow_succ]
  ring

private lemma annihilate {φ : ℂ} (U : Ladder ≃ₗᵢ[ℂ] Ladder)
    (hu : ∀ z, ∃ c : ℂ, U (coherent z) = c • coherent (z + φ)) (n m : ℕ) :
    (Real.sqrt (↑m + 1) : ℂ) * U (basisVec n) (m + 1) =
      φ * U (basisVec n) m + (Real.sqrt n : ℂ) * U (basisVec (n - 1)) m := by
  let f (z : ℂ) := (Real.sqrt (↑m + 1) : ℂ) * U (coherent z) (m + 1)
  have he (z : ℂ) : f z = φ * U (coherent z) m + z * U (coherent z) m := by
    obtain ⟨c, hc⟩ := hu z
    unfold f
    rw [hc, lp.coeFn_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      coherent_apply, coherent_apply, root_succ, pow_succ]
    have hn := sqrt_ne m
    field_simp
    ring
  let a (j : ℕ) := ((Real.sqrt (↑m + 1) : ℂ) * U (basisVec j) (m + 1)) / rootFact j
  let b (j : ℕ) := (φ * U (basisVec j) m +
    (Real.sqrt j : ℂ) * U (basisVec (j - 1)) m) / rootFact j
  have ha (z : ℂ) : HasSum (fun j => a j * z ^ j) (f z) := by
    refine ((row U (m + 1) z).mul_left _).congr_fun fun j => ?_
    unfold a
    ring
  have hb (z : ℂ) : HasSum (fun j => b j * z ^ j) (f z) := by
    rw [he]
    refine (((row U m z).mul_left φ).add (shift_row U m z)).congr_fun fun j => ?_
    unfold b
    ring
  exact (div_left_inj₀ (rootFact_ne n)).mp (congrFun (coefficients ha hb) n)

private lemma inverse_shift (φ z : ℂ) :
    ∃ c : ℂ, (displace φ).symm (coherent z) = c • coherent (z + -φ) := by
  refine ⟨(factor φ (z - φ))⁻¹, ?_⟩
  apply (displace φ).injective
  have hn : factor φ (z - φ) ≠ 0 := Complex.exp_ne_zero _
  rw [LinearIsometryEquiv.apply_symm_apply, map_smul, ← sub_eq_add_neg, displace_coherent,
    sub_add_cancel, inv_smul_smul₀ hn]

/-- The coefficient sequence obtained by annihilation belongs to the number space. -/
theorem lower_displaced (φ : ℂ) (n : ℕ) :
    lower 0 (displaced φ n) =
      ⇑(φ • displaced φ n + (Real.sqrt n : ℂ) • displaced φ (n - 1)) := by
  funext m
  rw [lower, zero_mul, zero_add, lp.coeFn_add, lp.coeFn_smul, lp.coeFn_smul]
  exact annihilate (φ := φ) (displace φ) (fun z => ⟨_, displace_coherent φ z⟩) n m

/-- Creation is obtained by applying the annihilation identity to the inverse unitary. -/
theorem raise_displaced (φ : ℂ) (n : ℕ) :
    raise 0 (displaced φ n) =
      ⇑(conj φ • displaced φ n + (Real.sqrt (↑n + 1) : ℂ) • displaced φ (n + 1)) := by
  funext m
  have h := congrArg (conj : ℂ → ℂ) (annihilate (displace φ).symm (inverse_shift φ) m n)
  simp only [map_mul, map_add, map_neg, Complex.conj_ofReal, flip] at h
  simp only [raise, map_zero, zero_mul, zero_add, displaced, lp.coeFn_add, lp.coeFn_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination -h

private lemma raise_lower (φ : ℂ) (n m : ℕ) :
    number 0 (displaced φ n) m =
      φ * raise 0 (displaced φ n) m +
        (Real.sqrt n : ℂ) * raise 0 (displaced φ (n - 1)) m := by
  simp only [number, lower_displaced, raise, map_zero, zero_mul, zero_add, lp.coeFn_add,
    lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The eigenvalue equation of the driven oscillator in the original coordinates. -/
theorem ham_displaced (ε : ℝ) (φ : ℂ) (n : ℕ) :
    ham ε (ε * φ) 0 (displaced φ n) = ⇑((level ε φ n : ℂ) • displaced φ n) := by
  funext m
  rw [ham, raise_lower, raise_displaced φ (n - 1), lower_displaced, level]
  simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    map_mul, Complex.conj_ofReal, Complex.ofReal_mul, Complex.ofReal_sub,
    Complex.ofReal_natCast, Complex.ofReal_pow]
  have hc : φ * conj φ = (‖φ‖ : ℂ) ^ 2 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  cases n with
  | zero =>
    simp only [Nat.cast_zero, Real.sqrt_zero, Complex.ofReal_zero]
    rw [← hc]
    ring
  | succ n =>
    simp only [Nat.succ_sub_one, Nat.cast_succ]
    have hs : (Real.sqrt (↑n + 1) : ℂ) ^ 2 = (n : ℂ) + 1 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
      push_cast
      rfl
    rw [← hc]
    linear_combination (ε : ℂ) * displaced φ (n + 1) m * hs

end
end QM.ManyBody.BoseMode
