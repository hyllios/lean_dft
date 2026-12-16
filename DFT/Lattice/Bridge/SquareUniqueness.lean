/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import DFT.Lattice.Bridge.SquareHopping

/-!
# Breaking the equalities between opposite bonds of the two-fermion square

## Main results

* `weighted_square_hk` gives uniqueness for all fields when both opposite pairs differ.
* `paired_ground_iff` describes the surviving interval for a paired change of hopping.
-/

namespace DFT.Lattice.Bridge.Square
open Matrix QM.Finite QM.ManyBody DFT.Lattice.HK DFT.Lattice.Fermions
noncomputable section

variable {t : Fin 4 → Fin 4 → ℝ} {W : Conf 4 2 → ℝ} {v : Fin 4 → ℝ} {ψ : Conf 4 2 → ℝ}

/-- The two configurations on the diagonals cannot both have zero amplitude. -/
private lemma some_diagonal (ht : ∀ i j, t i j = t j i)
    (ha : t 0 1 ≠ 0) (hb : t 1 2 ≠ 0) (hc : t 2 3 ≠ 0) (hd : t 3 0 ≠ 0)
    (h : IsGroundState (hamN (H0Fw sqG t W) occF v) ψ) :
    ψ (cfg 1) ≠ 0 ∨ ψ (cfg 4) ≠ 0 := by
  by_contra! hz
  obtain ⟨k,hk⟩ : ∃ k, ψ k ≠ 0 := Function.ne_iff.mp h.1
  obtain ⟨i,rfl⟩ := cfg_bijective.2 k
  have hs := hamN_isSymm (H0Fw_isSymm sqG ht W) occF v
  have he := congrFun (isGroundState_eigen hs h) (cfg i)
  have heq : hamN (H0Fw sqG t W) occF v (cfg i) (cfg i) =
      qf (hamN (H0Fw sqG t W) occF v) ψ / (ψ ⬝ᵥ ψ) := by
    apply mul_right_cancel₀ hk
    rw [hamN_H0Fw_row, Pi.smul_apply, smul_eq_mul] at he
    rw [hamN_H0Fw_entry, ite_eq_left rfl]
    rw [← he]
    fin_cases i <;> simp [hz.1,hz.2] at hk
    all_goals simp [hopSq, Fin.sum_univ_succ, hz.1, hz.2]
  have hi : 1 ≠ i := by rintro rfl; exact hk hz.1
  have z := offdiag_zero_of_diag_ground hs h heq (cfg_bijective.1.ne hi)
  rw [hamN_H0Fw_entry, ite_eq_right hi, add_zero] at z
  fin_cases i <;> simp [hopSq, ht 2 1, ht 0 3, ha, hb, hc, hd, hz.1, hz.2] at hk z

theorem weighted_support (ht : ∀ i j, t i j = t j i)
    (ha : t 0 1 ≠ 0) (hb : t 1 2 ≠ 0) (hc : t 2 3 ≠ 0) (hd : t 3 0 ≠ 0)
    (hac : t 0 1 ^ 2 ≠ t 2 3 ^ 2) (hbd : t 1 2 ^ 2 ≠ t 3 0 ^ 2)
    (h : IsGroundState (hamN (H0Fw sqG t W) occF v) ψ)
    (w : Fin 4 → ℝ) (κ : ℝ) (hw : ∀ i, ψ i ≠ 0 → ∑ j, w j * occF j i = κ) :
    ∃ k, ∀ j, w j = k := by
  have hx := some_diagonal ht ha hb hc hd h
  have he := isGroundState_eigen (hamN_isSymm (H0Fw_isSymm sqG ht W) _ _) h
  have h05 : ψ (cfg 0) ≠ 0 ∨ ψ (cfg 5) ≠ 0 := by
    by_contra! hz
    exact hbd (square_zero_pattern_hopping ht W v he hz.1 hz.2 hx)
  have h23 : ψ (cfg 2) ≠ 0 ∨ ψ (cfg 3) ≠ 0 := by
    by_contra! hz
    exact hac (square_zero_pattern_hopping' ht W v he hz.1 hz.2 hx)
  have val (i : Fin 6) (hi : ψ (cfg i) ≠ 0) : ∑ j, w j * occ4 j i = κ := by
    simp only [occ4_eq_occF]
    exact hw _ hi
  have p := val 0
  have q := val 1
  have r := val 2
  have s := val 3
  have t4 := val 4
  have u := val 5
  simp [occ4, Fin.sum_univ_succ] at p q r s t4 u
  refine ⟨w 0, ?_⟩
  by_cases both : ψ (cfg 1) ≠ 0 ∧ ψ (cfg 4) ≠ 0
  · specialize q both.1
    specialize t4 both.2
    rcases h05 with hp | hu <;> rcases h23 with hr | hs <;>
      first | specialize p hp | specialize u hu
    all_goals first | specialize r hr | specialize s hs
    all_goals intro j; fin_cases j <;> simp <;> linarith
  have active (i : Fin 6) (hi : i ≠ 1) (hj : i ≠ 4) : ψ (cfg i) ≠ 0 := by
    intro hz
    have row := congrFun he (cfg i)
    rw [hamN_H0Fw_row, Pi.smul_apply, smul_eq_mul, hz, mul_zero, mul_zero, add_zero] at row
    rcases hx with h1 | h4
    · have h4 : ψ (cfg 4) = 0 := by_contra fun k => both ⟨h1,k⟩
      fin_cases i <;> simp [hopSq, Fin.sum_univ_succ, ht 3 2, ht 1 0, ha,hb,hc,hd,h1,h4] at hi hj row
    · have h1 : ψ (cfg 1) = 0 := by_contra fun k => both ⟨k,h4⟩
      fin_cases i <;> simp [hopSq, Fin.sum_univ_succ, ht 0 3, ht 2 1, ha,hb,hc,hd,h1,h4] at hi hj row
  specialize p (active 0 (by decide) (by decide))
  specialize u (active 5 (by decide) (by decide))
  specialize r (active 2 (by decide) (by decide))
  specialize s (active 3 (by decide) (by decide))
  rcases hx with h1 | h4
  · specialize q h1
    intro j; fin_cases j <;> simp <;> linarith
  · specialize t4 h4
    intro j; fin_cases j <;> simp <;> linarith

theorem weighted_square_hk (ht : ∀ i j, t i j = t j i)
    (ha : t 0 1 ≠ 0) (hb : t 1 2 ≠ 0) (hc : t 2 3 ≠ 0) (hd : t 3 0 ≠ 0)
    (hac : t 0 1 ^ 2 ≠ t 2 3 ^ 2) (hbd : t 1 2 ^ 2 ≠ t 3 0 ^ 2)
    {v' : Fin 4 → ℝ} {φ : Conf 4 2 → ℝ}
    (h : IsGroundState (hamN (H0Fw sqG t W) occF v) ψ)
    (h' : IsGroundState (hamN (H0Fw sqG t W) occF v') φ)
    (hn : ψ ⬝ᵥ ψ = 1) (hn' : φ ⬝ᵥ φ = 1) (he : dens occF ψ = dens occF φ) :
    ∃ k, ∀ i, v i - v' i = k :=
  strong_hk (H0Fw_isSymm sqG ht W) h h' hn hn' he
    (weighted_support ht ha hb hc hd hac hbd h)

/-- The two vertical bonds have hopping t. -/
def bonds (t : ℝ) : Fin 4 → Fin 4 → ℝ :=
  ![![0,1,0,t], ![1,0,t,0], ![0,t,0,1], ![t,0,1,0]]

/-- Change the hoppings on 23 and 41 together, keeping the offset of the original square. -/
def paired (t r : ℝ) :=
  hamN (hopSq (bonds t) + diagonal (fun _ => 4)) occ4 ![3/4+r,-3/4+r,-3/4-r,3/4-r]

theorem paired_form (t r : ℝ) (x : Fin 6 → ℝ) :
    qf (paired t r) x - 3/2 * (x ⬝ᵥ x) =
      (2*x 2 - (x 1+x 4)/2)^2 + (x 3 - (x 1+x 4))^2 +
      5/4 * (x 0+x 5 + 4*r/5*(x 0-x 5))^2 +
      5/4 * (x 1-x 4 - 4*t/5*(x 0-x 5))^2 +
      4/5 * (25/16 - r^2 - t^2) * (x 0-x 5)^2 := by
  simp [paired, hamN, qf, mulVec, dotProduct, hopSq, bonds, occ4, Fin.sum_univ_succ]
  ring

theorem paired_ground_iff (t r : ℝ) :
    IsGroundState (paired t r) ![0,2,1,4,2,0] ↔ r^2 + t^2 ≤ 25/16 := by
  have hn : (![0,2,1,4,2,0] : Fin 6 → ℝ) ⬝ᵥ ![0,2,1,4,2,0] = 25 := by
    norm_num [dotProduct, Fin.sum_univ_succ]
  have hw := paired_form t r ![0,2,1,4,2,0]
  rw [hn] at hw
  norm_num at hw
  rw [sub_eq_zero] at hw
  constructor
  · intro h
    let x : Fin 6 → ℝ := ![(1-4*r/5)/2, 2*t/5, 0, 0, -2*t/5, -(1+4*r/5)/2]
    have hi := h.2 x
    rw [hn, hw] at hi
    have hu : 0 ≤ qf (paired t r) x - 3/2 * (x ⬝ᵥ x) := by linarith
    rw [paired_form] at hu
    norm_num [x] at hu
    linarith
  · intro h
    refine ⟨by intro hz; simpa using congrFun hz 2, fun x => ?_⟩
    rw [hn, hw]
    have hu : 0 ≤ qf (paired t r) x - 3/2 * (x ⬝ᵥ x) := by
      rw [paired_form]
      have hpos : 0 ≤ 25/16 - r^2 - t^2 := by linarith
      positivity
    linarith

end
end DFT.Lattice.Bridge.Square
