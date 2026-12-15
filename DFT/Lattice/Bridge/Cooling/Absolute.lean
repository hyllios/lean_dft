/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Cooling.Generator
import QM.ManyBody.Pairing.PenaltyModes
import QM.ManyBody.Pairing.GeneratorContinuity

/-!
# Absolute excitation energies of the cooled reference

## Main results

* `absolute` determines all sixteen limiting excitation energies at fixed nonzero hopping.
-/

namespace DFT.Lattice.Bridge.PairedSites.Cooling
open Matrix QM.ManyBody Nambu QM.Finite Filter Topology
open scoped Matrix.Norms.L2Operator ComplexOrder
noncomputable section

variable {r q t : ℝ}

def omegaGap (t r q : ℝ) := 52 * (t / slope r q)

private lemma action (h : Root r q) {x : Modes → ℂ} {p : ℝ}
    (hx : candidate q *ᵥ x = (p : ℂ) • x) :
    limitGen t r q *ᵥ x = ((omegaGap t r q * side p : ℝ) : ℂ) • x := by
  have hd : defect (candidate q) *ᵥ x = ((p : ℂ) - (p : ℂ) * p) • x := by
    rw [defect, sub_mulVec, ← mulVec_mulVec, hx, mulVec_smul, hx, smul_smul, sub_smul]
  rw [limitGen, smul_mulVec, sub_mulVec, sub_mulVec, ← mulVec_mulVec,
    ← mulVec_mulVec x (candidate q), hx, mulVec_smul]
  rcases eq_or_ne p 0 with hp | hp
  · have hw : weight r *ᵥ x = (52 : ℂ) • x := by
      rw [weight_formula h, sub_mulVec, smul_mulVec, smul_mulVec, one_mulVec, hd]
      simp [hp]
    rw [hw, mulVec_smul, hx]
    simp [hp, side, omegaGap, smul_smul, mul_comm]
  rcases eq_or_ne p 1 with hp' | hp'
  · have hw : weight r *ᵥ x = (52 : ℂ) • x := by
      rw [weight_formula h, sub_mulVec, smul_mulVec, smul_mulVec, one_mulVec, hd]
      simp [hp']
    rw [hw, mulVec_smul, hx]
    simp [hp', side, omegaGap, smul_smul, mul_comm]
  have hw : weight r *ᵥ x = 0 := by
    have he := congrArg (fun A => A *ᵥ x) (orthogonal h)
    change (weight r * defect (candidate q)) *ᵥ x = (0 : Doubled) *ᵥ x at he
    rw [← mulVec_mulVec, hd, mulVec_smul, zero_mulVec] at he
    have hn : (p : ℂ) - (p : ℂ) * p ≠ 0 := by
      rw [← mul_one_sub]
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hp)
        (sub_ne_zero.mpr (by exact_mod_cast Ne.symm hp'))
    exact (smul_eq_zero.mp he).resolve_left hn
  simp [hw, hp, hp', side]

def natural (q : ℝ) : Doubled := (candidate_hermitian q).eigenvectorUnitary

def number (q : ℝ) := penalty (natural q) (group q 0)

lemma number_pos (q : ℝ) : (number q).PosSemidef := penalty_pos _ _

lemma number_quadratic (q : ℝ) : QuadraticFermion (number q) :=
  QuadraticFermion.sum (group q 0) (mode_quadratic (natural q))

lemma generator_eq (h : Root r q) :
    generator (omegaGap t r q • number q) = limitGen t r q := by
  let f := fun p => omegaGap t r q * side p
  have hu : natural q ∈ unitaryGroup Modes ℂ := (candidate_hermitian q).eigenvectorUnitary.property
  have hd : Diagonalizes (candidate q) (natural q) (occupations q) :=
    eigenbasis (candidate_hermitian q)
  have he : Diagonalizes (limitGen t r q) (natural q) (f ∘ occupations q) := by
    intro i k
    exact congrFun (action (t := t) h (x := fun l => natural q l i) (funext (hd i))) k
  exact (diagonal_eq (candidate_hermitian q) f
    (penalty_diagonalizes hu (candidate_compatible q) hd (omegaGap t r q))).trans
      (diagonal_eq (candidate_hermitian q) f he).symm

private def levelsList : List ℝ := List.replicate 4 2 ++ List.replicate 8 1 ++ List.replicate 4 0

private lemma number_spectrum (h : Root r q) :
    Finset.univ.val.map (number_pos q).isHermitian.eigenvalues = (levelsList : Multiset ℝ) := by
  have hu : natural q ∈ unitaryGroup Modes ℂ := (candidate_hermitian q).eigenvectorUnitary.property
  have hd : Diagonalizes (candidate q) (natural q) (occupations q) :=
    eigenbasis (candidate_hermitian q)
  have hz : ∀ i ∈ group q 0, ∀ j ∈ group q 0, overlap (natural q) i j = 0 := by
    intro i hi j hj
    by_contra hn
    linarith [partners (candidate_compatible q) hd i j hn, (Finset.mem_filter.mp hi).2,
      (Finset.mem_filter.mp hj).2]
  apply Multiset.eq_of_power_sums
  intro n
  rw [Multiset.map_map]
  change ∑ i, (number_pos q).isHermitian.eigenvalues i ^ n = _
  cases n with
  | zero => norm_num [levelsList, Fintype.card_finset]
  | succ n =>
    have he := two_penalty hu (group q 0) (multiplicities h).1 hz n
    change 4 * (number q ^ (n + 1)).trace = _ at he
    rw [trace_powers (number_pos q).isHermitian] at he
    apply Complex.ofReal_injective
    simp [levelsList, -Complex.ofReal_sum]
    linear_combination he / 4

def band (k : ℕ) : ℝ := if k < 4 then 0 else if k < 12 then 1 else 2

lemma number_ordered (h : Root r q) (i : Idx) :
    SpectralCooling.energy (number_pos q).isHermitian i = band i.val := by
  let f := fun j : Idx => band j.rev.val
  have hf : List.ofFn f = levelsList := by
    have he (n : ℕ) (hn : n = 16) :
        List.ofFn (fun j : Fin n => band j.rev.val) = levelsList := by
      subst n
      simp only [List.ofFn_succ, List.ofFn_zero]
      rfl
    exact he _ (by simp [Config, Fintype.card_finset])
  have hh := (number_pos q).isHermitian
  have he : hh.eigenvalues₀ = f := by
    rw [← List.ofFn_inj, hf, ← hh.sort_roots_charpoly_eq_eigenvalues₀,
      hh.roots_charpoly_eq_eigenvalues, Multiset.map_map]
    have hc : ((RCLike.re : ℂ → ℝ) ∘ RCLike.ofReal ∘ hh.eigenvalues) = hh.eigenvalues := by
      ext
      simp
    rw [hc, number_spectrum h, Multiset.coe_sort]
    apply List.mergeSort_of_pairwise
    norm_num [levelsList, List.pairwise_replicate]
  change hh.eigenvalues₀ i.rev = _
  rw [he]
  simp only [f, Fin.rev_rev]

lemma omega_pos (h : Root r q) (ht : 0 < t * r) : 0 < omegaGap t r q := by
  apply mul_pos (by norm_num : (0 : ℝ) < 52)
  rcases (mul_pos_iff.mp (slope_pos h ht)) with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact div_pos ha hb
  · exact div_pos_of_neg_of_neg ha hb

/-- All absolute excitation limits, with eigenvalues numbered from zero. -/
theorem absolute (h : Root r q) (ht : 0 < t * r) (w : ℝ → Source → ℝ)
    (hw : ∀ β : ℝ, 0 < β → Matches (gibbs ((fixedScope t).ham (w β)) β)) (i : Idx) :
    let E := fun β => SpectralCooling.energy ((fixedScope t).isHermitian_ham (w β))
    Tendsto (fun β => E β i - E β 0) atTop (𝓝 (omegaGap t r q * band i.val)) := by
  intro E
  let H := omegaGap t r q • number q
  have hh : H.IsHermitian := (number_pos q).isHermitian.smul (by simp [IsSelfAdjoint])
  have hq : QuadraticFermion H := (number_quadratic q).smul_real _
  have he := generator_limit h ht w hw
  rw [← generator_eq h] at he
  have hy := generator_gaps (fun β => (fixedScope t).isHermitian_ham (w β)) hh
    (fun β => reference_quadratic (hopping_hermitian t) (hop_quadratic.smul_real t) (w β))
    hq he i 0
  have he' : H = omegaGap t r q • number q + (0 : ℝ) • (1 : FockOp 4) := by
    rw [zero_smul, add_zero]
  have hl (j : Idx) : SpectralCooling.energy hh j = omegaGap t r q * band j.val := by
    rw [energy_affine (number_pos q).isHermitian hh (omega_pos h ht).le he', number_ordered h,
      add_zero]
  rw [hl, hl, show band (0 : Idx).val = 0 from rfl, mul_zero, sub_zero] at hy
  exact hy

end
end DFT.Lattice.Bridge.PairedSites.Cooling
