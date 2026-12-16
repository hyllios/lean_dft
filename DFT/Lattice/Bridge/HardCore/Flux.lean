/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.HardCore.Ring

/-!
# Uniqueness of the compensating flux

In each nontrivial sector a configuration permits a hop
across the cut. This determines the complex coefficient
in a fixed occupation basis.

## Main results

* `matching` characterizes all matching closing coefficients.
* `incompatible` compares successive particle sectors.
* `insensitive` treats the empty and completely filled sectors.
-/

namespace DFT.Lattice.Bridge.HardCore

noncomputable section
open Matrix QM.ManyBody Finset

namespace Chain

variable {L N : ℕ}

lemma allowed (hN : 0 < N) (hn : N < L + 1) :
    ∃ u v : Conf (L + 1) N, boson 0 (Fin.last L) u.val v.val = 1 ∧
      boson 0 (Fin.last L) v.val u.val = 0 := by
  have he : Fin.last L ≠ 0 := by
    intro h
    have hh := congrArg Fin.val h
    simp only [Fin.val_last, Fin.val_zero] at hh
    omega
  have hs : {Fin.last L} ⊆ (univ : Config (L + 1)).erase 0 := by simp [he]
  obtain ⟨v,hv,hv',hc⟩ := exists_subsuperset_card_eq hs
    (by rw [card_singleton]; omega : #{Fin.last L} ≤ N)
    (by simp [card_erase_of_mem, Nat.lt_succ_iff.mp hn])
  have hj : Fin.last L ∈ v := singleton_subset_iff.mp hv
  have h₀ : 0 ∉ v := fun h => notMem_erase 0 _ (hv' h)
  let u := insert 0 (v.erase (Fin.last L))
  have hi : 0 ∉ v.erase (Fin.last L) := fun h => h₀ (mem_of_mem_erase h)
  have hu : u.card = N := by
    rw [show u = insert 0 (v.erase (Fin.last L)) from rfl, card_insert_of_notMem hi,
      card_erase_of_mem hj, hc]
    omega
  have hu' : Fin.last L ∉ u := by simp [u, he]
  refine ⟨⟨u,hu⟩, ⟨v,hc⟩, ?_, ?_⟩
  · have hh := congrFun (column 0 (Fin.last L) v) u
    simpa [hj, hi, u] using hh
  have hh := congrFun (column 0 (Fin.last L) u) v
  simpa [hu'] using hh

variable (t : Fin L → ℂ) (V : Config (L + 1) → ℝ) (z w : ℂ)

theorem matching (hN : 0 < N) (hn : N < L + 1) :
    block N (ring fermion t V z) = block N (ring boson t V w) ↔ parity N * z = w := by
  rw [twist]
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  obtain ⟨u,v,hu,hv⟩ := allowed hN hn
  have he := congrArg (fun A => A u v) h
  change ring boson t V (parity N * z) u.val v.val = ring boson t V w u.val v.val at he
  rwa [ring_entry, ring_entry, hu, hv, mul_one, mul_one, mul_zero, mul_zero,
    add_right_inj, add_left_inj] at he

theorem incompatible (hL : 2 ≤ L) (hz : z ≠ 0) :
    ¬ (block 1 (ring fermion t V z) = block 1 (ring boson t V w) ∧
      block 2 (ring fermion t V z) = block 2 (ring boson t V w)) := by
  rw [matching t V z w (by decide : 0 < 1) (by omega),
    matching t V z w (by decide : 0 < 2) (by omega)]
  norm_num [parity]
  intro h h'
  have he : -z = z := h'.trans h.symm
  apply hz
  linear_combination -(1/2) * he

lemma blocked (hL : 0 < L) (hN : N = 0 ∨ N = L + 1) (u v : Conf (L + 1) N) :
    boson 0 (Fin.last L) u.val v.val = 0 := by
  have hh := congrFun (column 0 (Fin.last L) v.val) u.val
  rcases hN with rfl|rfl
  · have hv := card_eq_zero.mp v.prop
    simpa [hv] using hh
  have hv := v.val.eq_univ_of_card (by rw [v.prop, Fintype.card_fin])
  have he : (0 : Fin (L + 1)) ≠ Fin.last L := by
    intro h
    have hu := congrArg Fin.val h
    simp only [Fin.val_zero, Fin.val_last] at hu
    omega
  simpa [hv, he] using hh

theorem insensitive (hL : 0 < L) (hN : N = 0 ∨ N = L + 1) :
    block N (ring fermion t V z) = block N (ring boson t V w) := by
  rw [twist]
  ext u v
  change ring boson t V _ u.val v.val = ring boson t V w u.val v.val
  rw [ring_entry, ring_entry, blocked hL hN u v, blocked hL hN v u]
  simp

end Chain

end

end DFT.Lattice.Bridge.HardCore
