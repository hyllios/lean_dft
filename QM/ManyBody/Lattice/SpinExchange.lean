/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.GroupTheory.GroupAction.SubMulAction.Combination
import Mathlib.GroupTheory.Perm.ClosureSwap
import Mathlib.Tactic

/-!
# Spin exchanges at fixed magnetization

## Main results

* `spinExchange_induction`: nearest-neighbour exchanges on a connected graph reach every
  configuration with the prescribed number of down spins.
* `marshallSign_swap`: a nontrivial exchange across the bipartition reverses the Marshall sign.
-/

namespace QM.ManyBody

open Finset Equiv
open scoped Pointwise

variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}

/-- An Ising basis index records exactly the sites with down spin. -/
abbrev SpinSector (V : Type*) (r : ℕ) := Set.powersetCard V r

lemma spinSector_nonempty (hr : r ≤ Fintype.card V) : Nonempty (SpinSector V r) := by
  obtain ⟨s, _, hs⟩ := Finset.exists_subset_card_eq (s := (univ : Finset V)) (by simpa using hr)
  exact ⟨⟨s, hs⟩⟩

/-- An exchange-invariant property containing one configuration contains the whole sector. -/
theorem spinExchange_induction (G : SimpleGraph V) (hG : G.Connected)
    (P : SpinSector V r → Prop) (s : SpinSector V r) (hs : P s)
    (step : ∀ x y, G.Adj x y → ∀ t, P t → P (swap x y • t)) (t : SpinSector V r) : P t := by
  let M : Submonoid (Perm V) :=
    { carrier := {g | ∀ u, P u → P (g • u)}
      one_mem' := by simp
      mul_mem' := fun {f g} hf hg u hu => by simpa only [mul_smul] using hf _ (hg u hu) }
  have path {x y : V} (p : G.Walk x y) : swap x y ∈ M := by
    induction p with
    | nil => rw [swap_self]; exact M.one_mem
    | cons h _ ih => exact SubmonoidClass.swap_mem_trans M (step _ _ h) ih
  have allSwaps (x y : V) : swap x y ∈ M := path (hG.preconnected x y).some
  let : MulAction.IsPretransitive (Perm V) (SpinSector V r) := Set.powersetCard.isPretransitive
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (Perm V) s t
  have hm : g ∈ M := Perm.swap_induction_on g M.one_mem
    (fun _ x y _ ih => M.mul_mem (allSwaps x y) ih)
  exact hg ▸ hm s hs

/-- Sublattice sign in the down-spin basis. -/
def marshallSign (A : Finset V) (s : SpinSector V r) : ℝ := (-1) ^ (s.val ∩ A).card

lemma marshallSign_sq (A : Finset V) (s : SpinSector V r) : marshallSign A s ^ 2 = 1 := by
  rw [marshallSign, ← pow_mul, Nat.mul_comm _ 2, pow_mul, neg_one_sq, one_pow]

private lemma mem_swap_config (x y i : V) (s : SpinSector V r) :
    i ∈ (swap x y • s : SpinSector V r).val ↔ swap x y i ∈ s.val := by
  simpa only [Set.powersetCard.coe_smul, swap_inv, Perm.smul_def] using
    (mem_inv_smul_finset_iff (a := swap x y) (b := i) (s := s.val))

/-- On an active bond the endpoints have opposite spins. Flipping them changes the
parity of the number of down spins in the first sublattice. -/
theorem marshallSign_swap (A : Finset V) {x y : V} (hx : x ∈ A) (hy : y ∉ A)
    (s : SpinSector V r) (hne : swap x y • s ≠ s) :
    marshallSign A (swap x y • s) = -marshallSign A s := by
  let t := swap x y • s
  have different : ¬ (x ∈ s.val ↔ y ∈ s.val) := by
    intro he
    apply hne
    apply Subtype.ext
    ext i
    rw [mem_swap_config]
    by_cases hix : i = x
    · simpa [hix] using he.symm
    by_cases hiy : i = y
    · simpa [hiy] using he
    rw [swap_apply_of_ne_of_ne hix hiy]
  have eraseEq : (t.val ∩ A).erase x = (s.val ∩ A).erase x := by
    ext i
    by_cases hix : i = x
    · simp [hix]
    by_cases hiy : i = y
    · simp [hiy, hy]
    simp only [mem_erase, mem_inter, t, mem_swap_config, swap_apply_of_ne_of_ne hix hiy]
  have count (u : Finset V) : u.card = (u.erase x).card + (if x ∈ u then 1 else 0) := by
    split_ifs with h
    · exact (card_erase_add_one h).symm
    · simp [h]
  change (-1 : ℝ) ^ (t.val ∩ A).card = -((-1) ^ (s.val ∩ A).card)
  rw [count (t.val ∩ A), count (s.val ∩ A), eraseEq]
  simp only [mem_inter, t, mem_swap_config, swap_apply_left, hx, and_true]
  by_cases hs : x ∈ s.val
  · have hn : y ∉ s.val := fun h => different (iff_of_true hs h)
    simp [hs, hn, pow_succ]
  · have hp : y ∈ s.val := by by_contra hn; exact different (iff_of_false hs hn)
    simp [hs, hp, pow_succ]

end QM.ManyBody
