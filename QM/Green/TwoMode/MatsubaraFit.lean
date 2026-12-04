/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.Green.MatsubaraSamples
import QM.Green.TwoMode.FixedU

/-!
# A five-sample test for a three-pole Hubbard-atom fit

## Main results

* `exists_fermionFreq_diagonal_ne_three_pole_fit` rejects a scalar fit with three
  distinct poles and positive weights using any five distinct positive fermionic
  Matsubara frequencies, for either orbital and every interaction strength.
-/

namespace QM.Green

open Finset Complex QM.Finite

private noncomputable def weightAt {n : ℕ} (p : Fin n → ℝ) (r : Fin n → ℂ) (x : ℝ) : ℂ :=
  ∑ j, if p j = x then r j else 0

private lemma sum_weightAt_div {n : ℕ} {p : Fin n → ℝ} (r : Fin n → ℂ)
    {S : Finset ℝ} (hp : ∀ j, p j ∈ S) (z : ℂ) :
    ∑ x ∈ S, weightAt p r x / (z - x) = ∑ j, r j / (z - p j) := by
  classical
  simp_rw [weightAt, sum_div]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_eq_single (p j)]
  · simp
  · intro x _ hx
    simp [Ne.symm hx]
  · simp [hp j]

-- Use one sample per distinct pole in the union of the two spectra.
private lemma residues_eq_on_support {S : Finset ℝ} (hS : S.card ≤ 5)
    {β : ℝ} (hβ : 0 < β) {m : Fin 5 → ℤ} (hm : Function.Injective m)
    {r s : ℝ → ℂ} (h : ∀ a, ∑ x ∈ S, r x / (I * fermionFreq β (m a) - x) =
      ∑ x ∈ S, s x / (I * fermionFreq β (m a) - x)) :
    ∀ x ∈ S, r x = s x := by
  let e := S.equivFin.symm
  have reindex (f : ℝ → ℂ) : ∑ j, f (e j) = ∑ x ∈ S, f x :=
    (e.sum_comp fun x : S ↦ f x).trans (sum_coe_sort S f)
  have heq := residues_eq_of_fermionFreq_samples hβ
    (Subtype.val_injective.comp e.injective) (hm.comp (Fin.castLE_injective hS))
    (r := fun j ↦ r (e j)) (s := fun j ↦ s (e j)) (fun a ↦ by
      let z := I * fermionFreq β (m (Fin.castLE hS a))
      exact (reindex fun x ↦ r x / (z - x)).trans
        ((h (Fin.castLE hS a)).trans (reindex fun x ↦ s x / (z - x)).symm))
  intro x hx
  simpa [e] using congrFun heq (e.symm ⟨x, hx⟩)

/-- Every one-particle Hubbard ground-state ensemble disagrees with a positive
three-pole fit in either chosen diagonal entry at one of any five distinct
positive fermionic Matsubara frequencies. This applies also to normalized fits. -/
theorem exists_fermionFreq_diagonal_ne_three_pole_fit {U β : ℝ}
    {G : ℂ → Matrix (Fin 2) (Fin 2) ℂ} (hG : IsVRepGreen (hubbardV U) 1 G)
    (i : Fin 2) (hβ : 0 < β) {m : Fin 5 → ℕ} (hm : Function.Injective m)
    {p w : Fin 3 → ℝ} (hp : Function.Injective p) (hw : ∀ j, 0 < w j) :
    ∃ a, G (I * fermionFreq β (m a)) i i ≠
      ∑ j, (w j : ℂ) / (I * fermionFreq β (m a) - p j) := by
  classical
  obtain ⟨u, v, A, B, htwo⟩ := two_pole_of_isVRepGreen hG
  let poles := univ.image p
  have hcard : poles.card = 3 := by simp [poles, card_image_of_injective _ hp]
  let S := poles ∪ {u, v}
  have hpair : ({u, v} : Finset ℝ).card ≤ 2 := card_le_two
  have hS : S.card ≤ 5 := (card_union_le _ _).trans (by omega)
  have hfit (j) : p j ∈ S := mem_union_left _ (mem_image_of_mem _ (mem_univ j))
  have hatom (j : Fin 2) : (![u, v] : Fin 2 → ℝ) j ∈ S := by
    fin_cases j <;> simp [S]
  by_contra! hagree
  have hres := residues_eq_on_support hS hβ (Int.ofNat_injective.comp hm)
    (r := weightAt p (fun j ↦ (w j : ℂ))) (s := weightAt ![u, v] ![A i i, B i i]) (fun a ↦ by
      let z : ℂ := I * fermionFreq β (m a)
      have hfreq : 0 < fermionFreq β (m a) := by
        unfold fermionFreq
        push_cast
        positivity
      have hz : 0 < z.im := by simpa [z] using hfreq
      rw [sum_weightAt_div _ hfit, sum_weightAt_div _ hatom]
      have hab := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M i i) (htwo z hz)
      simpa [z, Fin.sum_univ_two, div_eq_inv_mul, Function.comp_def] using
        (hagree a).symm.trans hab)
  obtain ⟨x, hx, hout⟩ := exists_mem_notMem_of_card_lt_card
    (show ({u, v} : Finset ℝ).card < poles.card by omega)
  obtain ⟨j, _, rfl⟩ := mem_image.mp hx
  have h := hres (p j) (hfit j)
  have hne := not_or.mp (by simpa using hout : ¬ (p j = u ∨ p j = v))
  simp [weightAt, hp.eq_iff, Fin.sum_univ_two, Ne.symm hne.1, Ne.symm hne.2, (hw j).ne'] at h

end QM.Green
