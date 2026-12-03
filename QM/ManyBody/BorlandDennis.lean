/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.ManyBody.ModeRotation

/-!
# Pure-state realization of Borland–Dennis occupations

## Main results

* `exists_rdm1_of_borlandDennis` realizes admissible ordered occupation numbers by a pure
  three-fermion state on six modes. Its four configurations differ pairwise in two occupied
  orbitals, so their relative phases do not enter the one-body density matrix.
-/

namespace QM.ManyBody

open Matrix

/-- The determinants 123, 145, 246 and 356 in zero-based orbital indices. -/
def borlandDennisConfig : Fin 4 → Finset (Fin 6) :=
  ![{0, 1, 2}, {0, 3, 4}, {1, 3, 5}, {2, 4, 5}]

private noncomputable abbrev ket (k : Fin 4) : Fock 6 :=
  EuclideanSpace.single (borlandDennisConfig k) 1

private lemma oneBody_transition (k l : Fin 4) (i j : Fin 6) :
    inner ℂ (ket k) (creOp i (annOp j (ket l))) =
      if k = l then (rdm1 (ket k)) i j else 0 := by
  split_ifs with h
  · subst l; rfl
  have hsep : ∀ k l : Fin 4, k ≠ l → ∀ i j : Fin 6,
      insert j ((borlandDennisConfig k).erase i) ≠ borlandDennisConfig l := by decide
  change inner ℂ (ket k)
    (WithLp.toLp 2 (cre i *ᵥ (ann j *ᵥ Pi.single (borlandDennisConfig l) 1))) = 0
  rw [EuclideanSpace.inner_single_left, map_one, one_mul, PiLp.toLp_apply, cre_mulVec]
  split_ifs
  · rw [ann_mulVec]
    split_ifs <;> simp [Pi.single_eq_of_ne (hsep k l h i j)]
  · rfl

/-- Sufficiency of the Borland–Dennis constraints, including zero and degenerate occupations. -/
theorem exists_rdm1_of_borlandDennis (occ : Fin 6 → ℝ) (hord : Antitone occ)
    (h₀ : 0 ≤ occ 5) (_h₁ : occ 0 ≤ 1) (h16 : occ 0 + occ 5 = 1)
    (h25 : occ 1 + occ 4 = 1) (h34 : occ 2 + occ 3 = 1) (hBD : occ 3 ≤ occ 4 + occ 5) :
    ∃ Ψ : Fock 6, IsNState 3 Ψ ∧ rdm1 Ψ = diagonal (fun i => (occ i : ℂ)) ∧
      ∀ s ∉ Set.range borlandDennisConfig, Ψ s = 0 := by
  let u := occ 3
  let v := occ 4
  let w := occ 5
  let p : Fin 4 → ℝ := ![1 - (u + v + w) / 2, (u + v - w) / 2,
    (u + w - v) / 2, (v + w - u) / 2]
  have huv : v ≤ u := hord (by decide : (3 : Fin 6) ≤ 4)
  have hvw : w ≤ v := hord (by decide : (4 : Fin 6) ≤ 5)
  have hu : u ≤ occ 2 := hord (by decide : (2 : Fin 6) ≤ 3)
  have hp (k) : 0 ≤ p k := by
    fin_cases k <;> simp [p, u, v, w] at * <;> linarith
  have hsum : ∑ k, p k = 1 := by simp [p, Fin.sum_univ_succ]; ring
  let a (k : Fin 4) : ℂ := ↑(Real.sqrt (p k))
  have ha (k) : a k * (starRingEnd ℂ) (a k) = (p k : ℂ) := by
    simp [a, ← Complex.ofReal_mul, Real.mul_self_sqrt (hp k)]
  let Ψ := ∑ k, a k • ket k
  have horth : Orthonormal ℂ ket :=
    EuclideanSpace.orthonormal_single.comp _ (by decide : Function.Injective borlandDennisConfig)
  have hcard : ∀ k, (borlandDennisConfig k).card = 3 := by decide
  refine ⟨Ψ, ⟨?_, ?_⟩, ?_, ?_⟩
  · have hnorm : inner ℂ Ψ Ψ = 1 := by
      simp only [Ψ, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
        orthonormal_iff_ite.mp horth, Finset.mul_sum]
      simp [mul_ite, ha, ← Complex.ofReal_sum, hsum]
    have hrs : ‖Ψ‖ ^ 2 = 1 := by rw [@norm_sq_eq_re_inner ℂ, hnorm]; rfl
    nlinarith [norm_nonneg Ψ]
  · simp only [Ψ, map_sum, map_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have he := (isNState_single (borlandDennisConfig k)).2
    rw [hcard] at he
    rw [he, smul_comm]
  · have hentry (i j : Fin 6) : rdm1 Ψ i j =
        ∑ k, (p k : ℂ) *
          (diagonal (fun t => if t ∈ borlandDennisConfig k then (1 : ℂ) else 0)) i j := by
      change inner ℂ Ψ (creOp i (annOp j Ψ)) = _
      simp only [Ψ, map_sum, map_smul, sum_inner, inner_sum, inner_smul_left,
        inner_smul_right, oneBody_transition, Finset.mul_sum]
      simp [mul_ite, ← mul_assoc, ha, ket, rdm1_single]
    ext i j
    rw [hentry]
    by_cases hij : i = j
    · subst j
      have hocc : ∑ k, p k * (if i ∈ borlandDennisConfig k then (1 : ℝ) else 0) = occ i := by
        fin_cases i <;> norm_num [Fin.sum_univ_succ, p, u, v, w, borlandDennisConfig] <;> linarith
      simpa only [diagonal_apply_eq, Complex.ofReal_sum, Complex.ofReal_mul, apply_ite,
        Complex.ofReal_one, Complex.ofReal_zero] using congrArg Complex.ofReal hocc
    · simp [hij]
  · intro s hs
    have hn (k : Fin 4) : s ≠ borlandDennisConfig k := fun he => hs ⟨k, he.symm⟩
    change Ψ.ofLp s = 0
    rw [show Ψ.ofLp = _ from WithLp.ofLp_sum _ _ _ _, Finset.sum_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    change a k * (Pi.single (borlandDennisConfig k) 1 : Finset (Fin 6) → ℂ) s = 0
    rw [Pi.single_eq_of_ne (hn k), mul_zero]

end QM.ManyBody
