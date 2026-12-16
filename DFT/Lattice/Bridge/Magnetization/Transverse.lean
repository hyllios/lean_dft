/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Magnetization.Mixtures
import QM.ManyBody.Fock

/-!
# The two local spin raising operators

Compute the off-diagonal entries directly from fermion operators
in mode order left up, right up, left down, right down.

## Main results

* `spin_left` and `spin_right` determine the relative signs.
-/

namespace DFT.Lattice.Bridge.Magnetization

noncomputable section
open Real SpinBreaking
open scoped ComplexConjugate

variable {t U h g : ℝ} {s : Sector}
open Matrix QM.ManyBody

abbrev Conf := Finset (Fin 4)

def vector (s : Sector) : Conf → ℂ :=
  Pi.single {0,2} s.a + Pi.single {1,3} s.b + Pi.single {0,3} s.c +
    Pi.single {1,2} s.d + Pi.single {0,1} s.p + Pi.single {2,3} s.q

def transverse (s : Sector) (i j : Fin 4) :=
  star (vector s) ⬝ᵥ (cre i * ann j) *ᵥ vector s

lemma pair (s : Sector) (v : Conf → ℂ) :
    star (vector s) ⬝ᵥ v =
      conj s.a * v {0,2} + conj s.b * v {1,3} + conj s.c * v {0,3} +
      conj s.d * v {1,2} + conj s.p * v {0,1} + conj s.q * v {2,3} := by
  have he (u : Conf) (a : ℂ) : star (Pi.single u a : Conf → ℂ) = Pi.single u (conj a) := by
    funext j
    by_cases h : j = u <;> simp [h]
  simp only [vector,star_add,he,add_dotProduct,single_dotProduct]

local macro "spin_rows" : tactic => `(tactic|
  (rw [transverse,pair,← mulVec_mulVec]
   norm_num [ann_mulVec,cre_mulVec,jwSign,below,Finset.filter_insert,Finset.filter_singleton,
     Finset.erase_insert,Finset.erase_insert_of_ne]
   simp +decide [vector,Pi.single_apply]
   <;> ring))

theorem spin_left (s : Sector) :
    transverse s 0 2 = -conj s.p * s.d + conj s.c * s.q := by
  spin_rows

theorem spin_right (s : Sector) :
    transverse s 1 3 = conj s.p * s.c - conj s.d * s.q := by
  spin_rows

end

end DFT.Lattice.Bridge.Magnetization
