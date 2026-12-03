/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.ManyBody.ModeRotation

/-!
# Pure-state realization on separated configurations

## Main results

* `exists_rdm1_of_separated_configs` realizes arbitrary probability weights on a
  family of determinants which differ pairwise by at least two orbital substitutions.
-/

namespace QM.ManyBody

open Matrix

variable {d N : ℕ} {ι : Type*} [Fintype ι]

/-- Every convex combination of occupation vectors from a separated family of
N-particle configurations is the diagonal density of a single normalized pure state. -/
theorem exists_rdm1_of_separated_configs (c : ι → Finset (Fin d)) (hcard : ∀ k, (c k).card = N)
    (hsep : ∀ k l, k ≠ l → 2 ≤ ((c k) \ (c l)).card)
    (p : ι → ℝ) (hp : ∀ k, 0 ≤ p k) (hsum : ∑ k, p k = 1) :
    ∃ Ψ : Fock d, IsNState N Ψ ∧
      rdm1 Ψ = diagonal (fun i => ((∑ k, p k * (if i ∈ c k then 1 else 0) : ℝ) : ℂ)) ∧
      ∀ s ∉ Set.range c, Ψ s = 0 := by
  classical
  let ket (k : ι) : Fock d := EuclideanSpace.single (c k) 1
  have hchange (k l : ι) (hkl : k ≠ l) (i j : Fin d) : insert j ((c k).erase i) ≠ c l := by
    intro he
    have hc : (c k) \ (c l) ⊆ {i} := by
      intro z hz
      obtain ⟨hzk, hzl⟩ := Finset.mem_sdiff.mp hz
      by_contra hn
      have hzi : z ≠ i := fun h => hn (by simp [h])
      exact hzl (he ▸ Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hzi, hzk⟩))
    have := (hsep k l hkl).trans (Finset.card_le_card hc)
    simp at this
  have htrans (k l : ι) (i j : Fin d) :
      inner ℂ (ket k) (creOp i (annOp j (ket l))) =
      if k = l then (rdm1 (ket k)) i j else 0 := by
    split_ifs with h
    · subst l; rfl
    change inner ℂ (ket k) (WithLp.toLp 2 (cre i *ᵥ (ann j *ᵥ Pi.single (c l) 1))) = 0
    rw [EuclideanSpace.inner_single_left, map_one, one_mul, PiLp.toLp_apply, cre_mulVec]
    split_ifs
    · rw [ann_mulVec]
      split_ifs <;> simp [Pi.single_eq_of_ne (hchange k l h i j)]
    · rfl
  let a (k : ι) : ℂ := ↑(Real.sqrt (p k))
  have ha (k) : a k * (starRingEnd ℂ) (a k) = (p k : ℂ) := by
    simp [a, ← Complex.ofReal_mul, Real.mul_self_sqrt (hp k)]
  let Ψ := ∑ k, a k • ket k
  have hinj : Function.Injective c := by
    intro k l he
    by_contra hn
    simpa [he] using hsep k l hn
  have horth : Orthonormal ℂ ket := EuclideanSpace.orthonormal_single.comp _ hinj
  refine ⟨Ψ, ⟨?_, ?_⟩, ?_, ?_⟩
  · have hnorm : inner ℂ Ψ Ψ = 1 := by
      simp only [Ψ, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
        orthonormal_iff_ite.mp horth, Finset.mul_sum]
      simp [mul_ite, ha, ← Complex.ofReal_sum, hsum]
    have hrs : ‖Ψ‖ ^ 2 = 1 := by rw [@norm_sq_eq_re_inner ℂ, hnorm]; rfl
    nlinarith [norm_nonneg Ψ]
  · simp only [Ψ, map_sum, map_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have he := (isNState_single (c k)).2
    rw [hcard] at he
    rw [he, smul_comm]
  · have hentry (i j : Fin d) : rdm1 Ψ i j =
        ∑ k, (p k : ℂ) *
          (diagonal (fun t => if t ∈ c k then (1 : ℂ) else 0)) i j := by
      change inner ℂ Ψ (creOp i (annOp j Ψ)) = _
      simp only [Ψ, map_sum, map_smul, sum_inner, inner_sum, inner_smul_left,
        inner_smul_right, htrans, Finset.mul_sum]
      simp [mul_ite, ← mul_assoc, ha, ket, rdm1_single]
    ext i j
    rw [hentry]
    by_cases hij : i = j
    · subst j
      simp only [diagonal_apply_eq, Complex.ofReal_sum, Complex.ofReal_mul, apply_ite,
        Complex.ofReal_one, Complex.ofReal_zero]
    · simp [hij]
  · intro s hs
    have hn (k : ι) : s ≠ c k := fun he => hs ⟨k, he.symm⟩
    change Ψ.ofLp s = 0
    rw [show Ψ.ofLp = _ from WithLp.ofLp_sum _ _ _ _, Finset.sum_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    change a k * (Pi.single (c k) 1 : Finset (Fin d) → ℂ) s = 0
    rw [Pi.single_eq_of_ne (hn k), mul_zero]

end QM.ManyBody
