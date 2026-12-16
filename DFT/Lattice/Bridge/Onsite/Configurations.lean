/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Onsite.LocalData

/-!
# Four-mode configuration sums in local parity order

List the even-even configurations first, then even-odd, odd-even
and odd-odd. Each group consists of a two by two amplitude table.

## Main results

* `all_configs` expands a sum in this order.
-/

namespace DFT.Lattice.Bridge.Onsite

open QM.ManyBody

abbrev Config := Finset (Fin 4)

theorem all_configs {R : Type*} [AddCommMonoid R] (f : Config → R) :
    ∑ s, f s =
      f ∅ + f {2,3} + f {0,1} + f {0,1,2,3} +
      f {2} + f {3} + f {0,1,2} + f {0,1,3} +
      f {0} + f {1} + f {0,2,3} + f {1,2,3} +
      f {0,2} + f {0,3} + f {1,2} + f {1,3} := by
  have he : (Finset.univ : Finset Config) =
      {∅,{2,3},{0,1},{0,1,2,3},{2},{3},{0,1,2},{0,1,3},
       {0},{1},{0,2,3},{1,2,3},{0,2},{0,3},{1,2},{1,3}} := by
    symm
    apply Finset.eq_univ_of_card
    rw [Fintype.card_finset, Fintype.card_fin]
    decide
  rw [he]
  simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton, add_assoc]

end DFT.Lattice.Bridge.Onsite
