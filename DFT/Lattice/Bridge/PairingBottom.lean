/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.PairingGap
import QM.Finite.Ensemble.SpectralCooling

/-!
# From an ordered level spacing to an operator gap

## Main results

* `simple_of_spacing` constructs the simple bottom vector and the
  orthogonal-complement gap inequality from the ordered spectrum.
-/

namespace DFT.Lattice.Bridge.PairedSites

open Matrix QM.Finite QM.Finite.SpectralCooling
open scoped ComplexOrder
noncomputable section

variable {d : Type*} [Fintype d] [DecidableEq d]
  {H : Matrix d d ℂ}

omit [DecidableEq d] in
private lemma diagonal_positive {T : Matrix d d ℂ}
    (b : OrthonormalBasis d ℂ (EuclideanSpace ℂ d)) {c : d → ℝ}
    (he : ∀ i, T *ᵥ (b i).ofLp = c i • (b i).ofLp)
    (hp : ∀ i, 0 ≤ c i) : T.PosSemidef := by
  rw [Matrix.eq_sum_of_mulVec_eq (X := T) b (c := fun i => (c i : ℂ))
    (fun i => by rw [he, Complex.coe_smul])]
  apply posSemidef_sum
  intro i _
  exact (posSemidef_vecMulVec_self_star _).smul
    (by simpa [Complex.nonneg_iff] using hp i : (0 : ℂ) ≤ (c i : ℂ))

private lemma simple_aux (ha : H.IsHermitian) (j : d) {g : ℝ} (hg : 0 < g)
    (hs : ∀ k, k ≠ j → ha.eigenvalues j + g ≤ ha.eigenvalues k) :
    let u := ha.eigenvectorBasis j
    let e := ha.eigenvalues j
    SimpleBottom H e u ∧ (H - e • (1 : Matrix d d ℂ) - g • (1 - proj u)).PosSemidef := by
  intro u e
  let b := ha.eigenvectorBasis
  let P := (1 : Matrix d d ℂ) - proj u
  let L := H - e • (1 : Matrix d d ℂ)
  let r (i : d) : ℝ := if j = i then 0 else 1
  have hp (i : d) : P *ᵥ (b i).ofLp = r i • (b i).ofLp := by
    change (1 - vecMulVec (b j).ofLp (star (b j).ofLp)) *ᵥ _ = _
    rw [sub_mulVec, one_mulVec, IsHermitian.vecMulVec_star_mulVec,
      orthonormal_iff_ite.mp b.orthonormal]
    by_cases h : j = i
    · subst i; simp [r]
    simp [r, h]
  have hP : P.PosSemidef := diagonal_positive b hp (fun i => by unfold r; split <;> norm_num)
  have hl (i : d) : L *ᵥ (b i).ofLp = (ha.eigenvalues i - e) • (b i).ofLp := by
    rw [sub_smul, show L = H - e • 1 from rfl, sub_mulVec, smul_mulVec, one_mulVec]
    exact congrArg (· - e • (b i).ofLp) (ha.mulVec_eigenvectorBasis i)
  have hgap : (L - g • P).PosSemidef := by
    apply diagonal_positive b (c := fun i => ha.eigenvalues i - e - g * r i)
    · intro i
      rw [sub_mulVec, hl, smul_mulVec, hp, smul_smul, sub_smul (_ - e)]
    intro i
    by_cases hi : j = i
    · subst i; simp [e, r]
    simp only [r, ite_eq_right hi, mul_one, e]
    linarith only [hs i (Ne.symm hi)]
  have hs' : L.PosSemidef := by
    simpa using hgap.add (hP.smul hg.le)
  refine ⟨⟨b.orthonormal.norm_eq_one j, ha.mulVec_eigenvectorBasis j, hs', ?_⟩, hgap⟩
  intro x hx
  have hz : L *ᵥ x = 0 := by
    unfold L
    rw [sub_mulVec, smul_mulVec, one_mulVec, hx, sub_self]
  have he := hgap.dotProduct_mulVec_nonneg x
  rw [sub_mulVec, hz, zero_sub, dotProduct_neg] at he
  have he' : (g • P) *ᵥ x = 0 := by
    apply (hP.smul hg.le).dotProduct_mulVec_zero_iff.mp
    exact le_antisymm (by simpa using he) ((hP.smul hg.le).dotProduct_mulVec_nonneg _)
  rw [smul_mulVec, smul_eq_zero] at he'
  have hv := he'.resolve_left hg.ne'
  rw [show P = 1 - vecMulVec u.ofLp (star u.ofLp) from rfl,
    sub_mulVec, one_mulVec, vecMulVec_mulVec, sub_eq_zero] at hv
  refine ⟨star u.ofLp ⬝ᵥ x, hv.trans ?_⟩
  ext i
  exact mul_comm _ _

variable [Nonempty d]

/-- A positive first spacing implies the sharp operator inequality off the ground ray. -/
theorem simple_of_spacing (ha : H.IsHermitian) (j : Fin (Fintype.card d))
    (hj : j.val = 1) (hg : 0 < energy ha j - energy ha 0) :
    ∃ u, SimpleBottom H (energy ha 0) u ∧
      (H - energy ha 0 • (1 : Matrix d d ℂ) -
        (energy ha j - energy ha 0) • (1 - proj u)).PosSemidef := by
  let e : Fin (Fintype.card d) ≃ d := Fintype.equivOfCardEq (Fintype.card_fin _)
  let k := e (Fin.rev 0)
  have he (i : d) : ha.eigenvalues i = energy ha (e.symm i).rev := by
    rw [energy, Fin.rev_rev]
    rfl
  have hk : ha.eigenvalues k = energy ha 0 := by
    rw [he, show k = _ from rfl, e.symm_apply_apply, Fin.rev_rev]
  rw [← hk] at hg ⊢
  refine ⟨_, simple_aux ha k hg ?_⟩
  intro i hi
  rw [add_sub_cancel, he i]
  apply ha.eigenvalues₀_antitone
  apply Fin.rev_le_rev.mpr
  have hn : (e.symm i).rev ≠ 0 := by
    intro hz
    apply hi
    have := congrArg Fin.rev hz
    rw [Fin.rev_rev] at this
    exact e.symm_apply_eq.mp this
  change j.val ≤ (e.symm i).rev.val
  rw [hj]
  exact Nat.one_le_iff_ne_zero.mpr (fun h => hn (Fin.ext h))

end
end DFT.Lattice.Bridge.PairedSites
