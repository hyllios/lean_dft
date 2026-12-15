/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Cooling.Optimum
import DFT.Lattice.Bridge.Cooling.Occupations
import DFT.Lattice.Bridge.PairingSpectrum
import QM.ManyBody.Pairing.OccupationSpectrum

/-!
# Four surviving configurations of the paired dimer

## Main results

* `ordered` gives all sixteen limiting weights for nonzero hopping.
* `rank_four` counts the levels with positive limiting weight.
-/

namespace DFT.Lattice.Bridge.PairedSites.Cooling
open Matrix QM.ManyBody Nambu QM.Finite Filter Topology
open scoped Matrix.Norms.L2Operator ComplexOrder
noncomputable section

abbrev Config := Finset (Fin 4)
abbrev Idx := Fin (Fintype.card Config)

variable {r q t : ℝ}

private lemma exchange (t : ℝ) : Exchange (coolingState t).m := by
  have hf (β : ℝ) : ∃ v, 0 < β → Matches (gibbs ((fixedScope t).ham v) β) := by
    by_cases h : 0 < β
    · obtain ⟨v, hv⟩ := thermal_exists _ (hopping_hermitian t) h
      exact ⟨v, fun _ => hv⟩
    exact ⟨0, fun hp => (h hp).elim⟩
  obtain ⟨w, hw⟩ := Classical.axiomOfChoice hf
  apply exchange_limit (cooling_limit t w hw)
  filter_upwards [eventually_gt_atTop 0] with β hb
  exact exchange_gibbs ((fixedScope t).isHermitian_ham _)
    (reference_quadratic (hopping_hermitian t) (hop_quadratic.smul_real t) (w β)) hb

private lemma moment (h : Root r q) (ht : 0 < t * r) (n : ℕ) :
    let a := low r q
    ((coolingState t).m ^ n).trace =
      ↑(((1 - a) ^ n + a ^ n) ^ 2 * (1 + 0 ^ n) ^ 2 : ℝ) := by
  intro a
  let V : Doubled := (candidate_hermitian q).eigenvectorUnitary
  have hu : V ∈ unitaryGroup Modes ℂ := (candidate_hermitian q).eigenvectorUnitary.property
  have hd : Diagonalizes (generalizedRDM (coolingState t).m) V (occupations q) := by
    rw [selected_matrix h ht]
    exact eigenbasis (candidate_hermitian q)
  let s := group q a ∪ group q 0
  have hv : 0 < a := (low_bounds h).1
  have hdj : Disjoint (group q a) (group q 0) := by
    refine Finset.disjoint_left.mpr fun i hi hj => ?_
    exact hv.ne' ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2)
  obtain ⟨h0, _, ha, _⟩ := multiplicities h
  have hc : s.card = 4 := by rw [Finset.card_union_of_disjoint hdj, h0, ha]
  have hp (i) (hi : i ∈ s) : occupations q i < 1 / 2 := by
    rcases Finset.mem_union.mp hi with hi | hi
    · rw [(Finset.mem_filter.mp hi).2]; exact (low_bounds h).2.1
    rw [(Finset.mem_filter.mp hi).2]; norm_num
  have he (c : ℝ) : (∏ i ∈ group q c, ((1 - occupations q i) ^ n + occupations q i ^ n)) =
      ((1 - c) ^ n + c ^ n) ^ (group q c).card := by
    rw [← Finset.prod_const]
    apply Finset.prod_congr rfl
    intro i hi
    rw [(Finset.mem_filter.mp hi).2]
  rw [(exchange t).moments (coolingState t).tr' hu hd hc hp, Finset.prod_union hdj,
    he, he, ha, h0, sub_zero, one_pow]

def weights (a : ℝ) : List ℝ :=
  (1 - a)^2 :: (a * (1 - a)) :: (a * (1 - a)) :: a^2 :: List.replicate 12 0

lemma multiset (h : Root r q) (ht : 0 < t * r) :
    Finset.univ.val.map (coolingState t).M.H.eigenvalues = (weights (low r q) : Multiset ℝ) := by
  apply Multiset.eq_of_power_sums
  intro n
  have hm := moment h ht n
  dsimp only at hm
  rw [trace_powers (ρ := (coolingState t).m) (coolingState t).M.H, Complex.ofReal_inj] at hm
  rw [Multiset.map_map]
  change ∑ i, (coolingState t).M.H.eigenvalues i ^ n = _
  refine hm.trans ?_
  cases n with
  | zero => norm_num [weights, Fintype.card_finset]
  | succ n =>
    simp [weights, sq, mul_pow]
    ring

private lemma w_sorted {a : ℝ} (ha : 0 < a) (hb : a < 1 / 2) :
    List.Pairwise (· ≥ ·) (weights a) := by
  have hl : 0 < 1 - a := by linarith
  have h1 : a ^ 2 ≤ a * (1 - a) := by nlinarith
  have h2 : a * (1 - a) ≤ (1 - a) ^ 2 := by nlinarith
  simp [weights, h1, h2, h1.trans h2, sq_nonneg, mul_nonneg ha.le hl.le]

theorem rank_four {t : ℝ} (ht : t ≠ 0) : (coolingState t).m.rank = 4 := by
  obtain ⟨r, q, h, hr⟩ := exists_root ht
  have he := multiset h hr
  have hx : (coolingState t).m.IsHermitian := (coolingState t).M.H
  have hf := congrArg (fun s : Multiset ℝ => (s.filter (· ≠ 0)).card) he
  obtain ⟨ha, hb, _⟩ := low_bounds h
  have hc : 0 < 1 - low r q := by linarith
  rw [hx.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  simp only [Multiset.filter_map, Multiset.card_map, Function.comp_def] at hf
  change (Multiset.filter (fun i => (coolingState t).M.H.eigenvalues i ≠ 0)
    Finset.univ.val).card = 4
  simpa [weights, ha.ne', hc.ne'] using hf

def law (a : ℝ) (i : ℕ) : ℝ :=
  if i = 0 then (1 - a) ^ 2 else if i ≤ 2 then a * (1 - a) else if i = 3 then a ^ 2 else 0

private lemma law_list (a : ℝ) :
    List.ofFn (fun i : Idx => law a i.val) = weights a := by
  have he (n : ℕ) (hn : n = 16) :
      List.ofFn (fun i : Fin n => law a i.val) = weights a := by
    subst n
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ]
    have hz : (fun i : Fin 12 => law a i.succ.succ.succ.succ.val) = fun _ => 0 := by
      funext i
      simp only [law, Fin.val_succ]
      split_ifs <;> first | contradiction | rfl | omega
    rw [hz, List.ofFn_const]
    rfl
  exact he _ (by simp [Config, Fintype.card_finset])

theorem ordered (h : Root r q) (ht : 0 < t * r) (i : Idx) :
    probability t i = law (low r q) i.val := by
  have hh := (coolingState t).M.H
  have he : hh.eigenvalues₀ = fun i => law (low r q) i.val := by
    rw [← List.ofFn_inj, law_list, ← hh.sort_roots_charpoly_eq_eigenvalues₀,
      hh.roots_charpoly_eq_eigenvalues, Multiset.map_map]
    have hc : ((RCLike.re : ℂ → ℝ) ∘ RCLike.ofReal ∘ hh.eigenvalues) = hh.eigenvalues := by
      ext
      simp
    rw [hc, multiset h ht, Multiset.coe_sort]
    apply List.mergeSort_of_pairwise
    simp only [decide_eq_true_eq]
    exact w_sorted (low_bounds h).1 (low_bounds h).2.1
  exact congrFun he i

/-- The soft excitation energies in thermal units, with the ground level indexed by zero. -/
theorem excitations (h : Root r q) (ht : 0 < t * r) (w : ℝ → Source → ℝ)
    (hw : ∀ β : ℝ, 0 < β → Matches (gibbs ((fixedScope t).ham (w β)) β)) :
    let E := fun β => SpectralCooling.energy ((fixedScope t).isHermitian_ham (w β))
    let g := fun (i : Idx) β => β * (E β i - E β 0)
    let L := Real.log ((1 - low r q) / low r q)
    (∀ i : Idx, 0 < i.val → i.val ≤ 2 → Tendsto (g i) atTop (𝓝 L)) ∧
    (∀ i : Idx, i.val = 3 → Tendsto (g i) atTop (𝓝 (2 * L))) ∧
    (∀ i : Idx, 4 ≤ i.val → Tendsto (g i) atTop atTop) := by
  intro E g L
  have hh (β : ℝ) := (fixedScope t).isHermitian_ham (w β)
  have he := cooling_limit t w hw
  obtain ⟨ha, hb, _⟩ := low_bounds h
  have hc : 0 < 1 - low r q := by linarith
  have hs (i : Idx) (hi : 0 < probability t i) :
      Tendsto (g i) atTop (𝓝 (Real.log (probability t 0 / probability t i))) :=
    SpectralCooling.scaled_limit hh (coolingState t).M.H he i hi
  have hz : probability t 0 = (1 - low r q) ^ 2 := by rw [ordered h ht]; rfl
  refine ⟨fun i h1 h2 => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · have hi : probability t i = low r q * (1 - low r q) := by
      rw [ordered h ht, law, ite_eq_right h1.ne', ite_eq_left h2]
    have hl := hs i (hi.symm ▸ mul_pos ha hc)
    rw [hz, hi, show (1 - low r q)^2 / (low r q * (1 - low r q)) =
      (1 - low r q) / low r q by field_simp] at hl
    exact hl
  · have hi' : probability t i = low r q ^ 2 := by rw [ordered h ht, hi]; rfl
    have hl := hs i (hi'.symm ▸ pow_pos ha 2)
    rw [hz, hi', ← div_pow, Real.log_pow, Nat.cast_ofNat] at hl
    exact hl
  · apply SpectralCooling.scaled_escape hh (coolingState t).M.H he i
    change probability t i = 0
    rw [ordered h ht, law, ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]

end
end DFT.Lattice.Bridge.PairedSites.Cooling
