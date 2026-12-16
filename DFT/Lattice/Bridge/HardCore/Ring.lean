/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.HardCore.Sign

/-!
# The boundary twist for a spinless ring

All bonds include their Hermitian conjugate. The diagonal
term can depend on the whole configuration.

## Main results

* `chain_eq` identifies the operators in all sectors at once.
* `twist` gives the equality on closing the chain in one sector.
-/

namespace DFT.Lattice.Bridge.HardCore

noncomputable section
open Matrix QM.ManyBody Finset

namespace Chain

variable {L N : ℕ}

abbrev Hops (M : ℕ) := Fin M → Fin M → FockOp M

def bond (A : FockOp L) (z : ℂ) := z • A + (z • A)ᴴ

def line (op : Hops (L + 1)) (t : Fin L → ℂ) (V : Config (L + 1) → ℝ) :=
  diagonal (fun s => (V s : ℂ)) + ∑ i : Fin L, bond (op i.castSucc i.succ) (t i)

def ring (op : Hops (L + 1)) (t : Fin L → ℂ) (V : Config (L + 1) → ℝ) (z : ℂ) :=
  line op t V + bond (op 0 (Fin.last L)) z

def block (N : ℕ) (H : FockOp L) : Matrix (Conf L N) (Conf L N) ℂ :=
  H.submatrix Subtype.val Subtype.val

variable (t : Fin L → ℂ) (V : Config (L + 1) → ℝ) (z : ℂ)

theorem chain_eq : line fermion t V = line boson t V := by
  simp only [line, adjacent]

lemma parity_real (N : ℕ) : star (parity N) = parity N := by simp [parity]

lemma ring_entry (op : Hops (L + 1)) (u v : Config (L + 1)) :
    ring op t V z u v = line op t V u v + (z * op 0 (Fin.last L) u v +
      star (z * op 0 (Fin.last L) v u)) := by
  rfl

theorem twist (N : ℕ) :
    block N (ring fermion t V z) = block N (ring boson t V (parity N * z)) := by
  ext u v
  change ring fermion t V z u.val v.val = ring boson t V (parity N * z) u.val v.val
  rw [ring_entry, ring_entry, chain_eq, closing v, closing u,
    ← mul_assoc, ← mul_assoc, mul_comm z (parity N)]

lemma parity_even (hn : Even N) (hp : 0 < N) : parity N = -1 := by
  obtain ⟨k, hk⟩ := hn
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [parity, show N - 1 = j + j + 1 by omega, pow_succ, pow_add, ← mul_pow]
  simp

lemma parity_odd (hn : Odd N) : parity N = 1 := by
  obtain ⟨k, hk⟩ := hn
  rw [parity, show N - 1 = k + k by omega, pow_add, ← mul_pow]
  simp

end Chain

end

end DFT.Lattice.Bridge.HardCore
