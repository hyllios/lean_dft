/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Onsite.Charges

/-!
# Resolving the two complex onsite pairs by parity

The two Jordan-Wigner signs from the first site cancel in
the second site's pair annihilator.

## Main results

* `pair_A` and `pair_B` identify the complex onsite data.
-/

namespace DFT.Lattice.Bridge.Onsite

noncomputable section
open Matrix QM.ManyBody

variable (Ψ : Fock 4)

private lemma entry (i j : Fin 4) :
    pairingMatrix (fockDensity Ψ) i j = star Ψ.ofLp ⬝ᵥ ann i *ᵥ ann j *ᵥ Ψ.ofLp := by
  change (fockDensity Ψ * (ann i * ann j)).trace = _
  rw [trace_mul_comm, fockDensity, mul_vecMulVec, trace_vecMulVec, dotProduct_comm,
    ← mulVec_mulVec]

theorem pair_A :
    pairingMatrix (fockDensity Ψ) 1 0 = (evenEven Ψ).pair + (evenOdd Ψ).pair := by
  rw [entry, dotProduct, all_configs]
  norm_num [evenEven,evenOdd,Table.pair,ann_mulVec,jwSign,below,
    Finset.filter_insert,Finset.filter_singleton,add_assoc]

theorem pair_B :
    pairingMatrix (fockDensity Ψ) 3 2 = (evenEven Ψ).flip.pair + (oddEven Ψ).pair := by
  rw [entry, dotProduct, all_configs]
  norm_num [evenEven,oddEven,Table.pair,Table.flip,ann_mulVec,jwSign,below,
    Finset.filter_insert,Finset.filter_singleton,add_assoc]
  rw [show ({2,3,0,1} : Config) = {0,1,2,3} by decide,
    show ({2,3,0} : Config) = {0,2,3} by decide,
    show ({2,3,1} : Config) = {1,2,3} by decide]

end

end DFT.Lattice.Bridge.Onsite
