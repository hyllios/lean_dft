/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.Green.LocalGreen
import QM.Green.GroundEdge.PairPositivity

/-!
# Selected ground states with identical Green's functions

## Main results

* `selectedGround_not_injective` realizes the three-mode counterexample with repulsion
  `n₀ n₂`, one particle, and site energies `(0,0,1)` or `(0,0,2)`.
-/

namespace QM.Green

open Matrix QM.ManyBody Complex
open scoped ComplexOrder

noncomputable section

namespace SelectedGround

private def levels (a : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  diagonal fun i => if i = 2 then (a : ℂ) else 0

/-- Only the ordered pair (0,2) is needed; its coefficient cancels the ½ in `twoBody`. -/
private def interaction : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ :=
  diagonal fun p => if p = (0, 2) then 2 else 0

private lemma levels_psd {a : ℝ} (ha : 0 ≤ a) : (levels a).PosSemidef := by
  apply posSemidef_diagonal_iff.mpr
  intro i
  split_ifs <;> simp [ha]

private lemma interaction_psd : interaction.PosSemidef := by
  apply posSemidef_diagonal_iff.mpr
  intro p
  split_ifs <;> norm_num

private lemma twoBody_eq : twoBody interaction = num 0 * num 2 := by
  have hc : num (2 : Fin 3) * ann 0 = ann 0 * num 2 := by
    simpa using num_mul_ann (2 : Fin 3) 0
  have hh : num (0 : Fin 3) * num 2 = cre 0 * cre 2 * ann 2 * ann 0 := by
    rw [num, mul_assoc, ← hc]
    simp only [num, mul_assoc]
  rw [hh]
  norm_num [twoBody, interaction, diagonal_apply, Fin.sum_univ_succ, smul_smul]

private lemma oneBody_eq (a : ℝ) : oneBody (levels a) = (a : ℂ) • num 2 := by
  simp [oneBody, levels, diagonal_apply, num]

private def energy (a : ℝ) (s : Finset (Fin 3)) : ℝ :=
  if 2 ∈ s then a + (if 0 ∈ s then 1 else 0) else 0

private lemma ham_diag (a : ℝ) :
    ham (levels a) interaction = diagonal fun s => (energy a s : ℂ) := by
  apply Matrix.ext_of_mulVec_single
  intro s
  rw [ham, oneBody_eq, twoBody_eq, add_mulVec, smul_mulVec, ← mulVec_mulVec,
    num_mulVec_single, mulVec_smul, num_mulVec_single]
  funext t
  by_cases he : t = s
  · subst t; by_cases h : 2 ∈ s <;> by_cases k : 0 ∈ s <;> simp [energy, h, k, mulVec_diagonal]
  · by_cases h : 2 ∈ s <;> by_cases k : 0 ∈ s <;> simp [h, k, he, mulVec_diagonal]

private lemma positive_pairs : PositiveOnPairs interaction := by
  apply positiveOnPairs_of_psd
  have hd := ham_diag 0
  rw [ham, oneBody_eq, Complex.ofReal_zero, zero_smul, zero_add] at hd
  rw [hd, posSemidef_diagonal_iff]
  intro s
  simp only [Complex.zero_le_real]
  unfold energy
  split_ifs <;> norm_num

private abbrev ket (s : Finset (Fin 3)) : Fock 3 := EuclideanSpace.single s 1

private lemma eigen (a : ℝ) (s : Finset (Fin 3)) :
    toFockCLM (ham (levels a) interaction) (ket s) = (energy a s : ℂ) • ket s := by
  change toFockCLM _ (WithLp.toLp 2 (Pi.single s 1)) = _
  rw [ham_diag, toEuclideanCLM_toLp]
  apply WithLp.ofLp_injective
  funext t
  by_cases he : t = s <;> simp [ket, mulVec_diagonal, he, EuclideanSpace.single]

private lemma diagonalGreen {M : ℕ} {H : FockOp M} (hH : H.IsHermitian) {Ψ : Fock M}
    (hn : ‖Ψ‖ = 1) (h0 : toFockCLM H Ψ = (0 : ℂ) • Ψ) (w : Fin M → ℝ)
    (hp : ∀ i, toFockCLM H (creOp i Ψ) = (w i : ℂ) • creOp i Ψ)
    (hm : ∀ i, toFockCLM H (annOp i Ψ) = ((-w i : ℝ) : ℂ) • annOp i Ψ)
    {z : ℂ} (hz : 0 < z.im) :
    greenMat H Ψ z = diagonal fun i => (z - w i)⁻¹ := by
  ext i j
  have hcar := congrArg (fun T : Fock M →L[ℂ] Fock M => inner ℂ Ψ (T Ψ)) (annOp_mul_creOp_add i j)
  simp only [_root_.add_apply, mul_apply_eq_comp, inner_add_right] at hcar
  have hg (t : ℝ) (ht : 0 < t) : greenRet H Ψ i j t =
      -I * ∑ _ : Unit, (if i = j then (1 : ℂ) else 0) * Complex.exp (-I * (w i : ℂ) * t) := by
    rw [greenRet, ite_eq_left ht, Fintype.sum_unique, _root_.add_apply, inner_add_right]
    change -I * (inner ℂ Ψ (evol H (-t) (annOp i (evol H t (creOp j Ψ)))) +
      inner ℂ Ψ (creOp j (evol H (-t) (annOp i (evol H t Ψ))))) = _
    have hzero : toFockCLM H Ψ = ((0 : ℝ) : ℂ) • Ψ := h0
    rw [inner_evol_of_eigen hH hzero, inner_annOp, inner_evol_of_eigen hH (hp i),
      evol_apply_of_eigen hzero]
    simp only [ofReal_zero, mul_zero, Complex.exp_zero, one_mul, one_smul]
    rw [evol_apply_of_eigen (hm i), map_smul, inner_smul_right, ← inner_annOp]
    push_cast
    rw [show -(t : ℂ) * I * (w i : ℂ) = -I * w i * t by ring,
      show -(-(t : ℂ)) * I * -(w i : ℂ) = -I * w i * t by ring, ← mul_add, hcar]
    split_ifs <;> simp [inner_self_eq_norm_sq_to_K, hn]
  have h := greenZ_eq_sum_of_greenRet (fun _ : Unit => if i = j then (1 : ℂ) else 0)
    (fun _ => w i) hg hz
  change greenZ H Ψ i j z = _
  simpa [diagonal_apply, div_eq_mul_inv, ite_mul] using h

private lemma cre_ket (i : Fin 3) (s : Finset (Fin 3)) :
    creOp i (ket s) = if i ∉ s then jwSign i s • ket (insert i s) else 0 := by
  change toFockCLM _ (WithLp.toLp 2 (Pi.single s 1)) = _
  rw [toEuclideanCLM_toLp, cre_mulVec_single]
  split_ifs <;> rfl

private lemma ann_ket (i : Fin 3) (s : Finset (Fin 3)) :
    annOp i (ket s) = if i ∈ s then jwSign i (s.erase i) • ket (s.erase i) else 0 := by
  change toFockCLM _ (WithLp.toLp 2 (Pi.single s 1)) = _
  rw [toEuclideanCLM_toLp, ann_mulVec_single]
  split_ifs <;> rfl

private def pole (i : Fin 3) : ℝ := if i = 2 then 2 else 0

private lemma selected (a : ℝ) (i : Fin 3) (ha : 0 ≤ a) (hi : i ≠ 2)
    (hcost : a + (if i = 0 then 1 else 0) = 2) :
    IsNGround (ham (levels a) interaction) 1 (ket {i}) 0 ∧
    ∀ z : ℂ, 0 < z.im → greenMat (ham (levels a) interaction) (ket {i}) z =
      diagonal fun j => (z - pole j)⁻¹ := by
  have hn : IsNState 1 (ket {i}) := by simpa using isNState_single ({i} : Finset (Fin 3))
  have h0 := eigen a {i}
  have henergy : energy a {i} = 0 := by simp [energy, hi.symm]
  rw [henergy] at h0
  have hpos : (ham (levels a) interaction).PosSemidef := by
    rw [ham_diag, posSemidef_diagonal_iff]
    intro s
    simp only [Complex.zero_le_real]
    unfold energy
    split_ifs <;> linarith
  refine ⟨⟨hn, by simpa using h0, fun Φ _ => ?_⟩, fun z hz => ?_⟩
  · change 0 ≤ (inner ℂ (WithLp.toLp 2 Φ.ofLp)
      (toFockCLM _ (WithLp.toLp 2 Φ.ofLp))).re
    rw [toEuclideanCLM_toLp, EuclideanSpace.inner_toLp_toLp]
    simpa [dotProduct_comm] using hpos.re_dotProduct_nonneg Φ.ofLp
  · apply diagonalGreen hpos.isHermitian hn.1 (by simpa using h0) pole _ _ hz
    · intro j
      rw [cre_ket]
      split_ifs with hj
      · simp
      · rw [map_smul, eigen, smul_comm]
        congr 2
        by_cases h : j = 2
        · subst j; simpa [energy, pole, eq_comm] using hcost
        · simp [energy, pole, h, Ne.symm h, hi.symm]
    · intro j
      rw [ann_ket]
      split_ifs with hj
      · obtain rfl := Finset.mem_singleton.mp hj
        simp [map_smul, eigen, energy, pole, hi]
      · simp

end SelectedGround

open SelectedGround in
/-- **Theorem 5.** At fixed positive semidefinite interaction, two distinct Hermitian
one-body Hamiltonians have selected one-particle ground states with identical retarded
Green matrices throughout the upper half-plane and different one-body densities. -/
theorem selectedGround_not_injective :
    ∃ (V : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ)
      (h h' : Matrix (Fin 3) (Fin 3) ℂ) (Ψ Ψ' : Fock 3),
      V.PosSemidef ∧ PositiveOnPairs V ∧ h.IsHermitian ∧ h'.IsHermitian ∧ h ≠ h' ∧
      IsNGround (ham h V) 1 Ψ 0 ∧ IsNGround (ham h' V) 1 Ψ' 0 ∧ rdm1 Ψ ≠ rdm1 Ψ' ∧
      ∀ z : ℂ, 0 < z.im →
        greenMat (ham h V) Ψ z = greenMat (ham h' V) Ψ' z ∧
        greenMat (ham h V) Ψ z = diagonal (fun j => (z - (if j = 2 then 2 else 0))⁻¹) := by
  obtain ⟨hg, hG⟩ := selected 1 0 (by norm_num) (by decide) (by norm_num)
  obtain ⟨hg', hG'⟩ := selected 2 1 (by norm_num) (by decide) (by norm_num)
  refine ⟨interaction, levels 1, levels 2, ket {0}, ket {1}, interaction_psd, positive_pairs,
    (levels_psd (by norm_num)).isHermitian, (levels_psd (by norm_num)).isHermitian,
    ?_, hg, hg', ?_, fun z hz => ⟨(hG z hz).trans (hG' z hz).symm, ?_⟩⟩
  · intro h
    have := congrFun (congrFun h 2) 2
    norm_num [levels] at this
  · rw [ket, ket, rdm1_single, rdm1_single]
    intro h
    have := congrFun (congrFun h 0) 0
    norm_num at this
  · rw [hG z hz]
    congr 1
    funext j
    by_cases hj : j = 2 <;> simp [pole, hj]

end
end QM.Green
