/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Coupling.Simple
import DFT.Lattice.KohnSham.ACFD

/-!
# The exact fixed-density ground state at each coupling

Write the dimer inverse in terms of the interaction itself.
All states on this path give the same site occupations. The
left-site variance is the total double occupation minus x².

## Main results

* `fixed` gives the normalized simple ground state at prescribed charge.
* `variance` and `free_pair` determine the response sum rule.
-/

namespace DFT.Lattice.Bridge.Coupling

noncomputable section
open Matrix Real Filter Topology HubbardDimer DimerLimit
open DFT.Lattice.HK DFT.Lattice.KohnSham DFT.Lattice.Spin DFT.Lattice.TDDFT QM.Finite

variable {t U x r s z v : ℝ}

def wave (t U x : ℝ) := state t U (ratio t U x)
def pair (t U x : ℝ) := double t U (ratio t U x)
def operator (t U x : ℝ) := ham t U (fit t U x)

theorem fixed (ht : 0 < t) (hu : 0 ≤ U) (hx : |x| < 1) :
    let ψ := wave t U x
    IsGroundState (operator t U x) ψ ∧ ψ ⬝ᵥ ψ = 1 ∧ dens occD ψ = charges x ∧
    ∀ φ, IsGroundState (operator t U x) φ → ∃ c : ℝ, φ = c • ψ := by
  obtain ⟨hr,he⟩ := spec ht hu hx
  obtain ⟨hg,hn,hp,_⟩ := ground ht hu hr
  rw [he] at hp
  exact ⟨hg,hn,hp,simple ht hu hr⟩

lemma expectation (ht : 0 < t) (hu : 0 ≤ U) (hx : |x| < 1) :
    qf (hubD t U) (wave t U x) = search t U x ∧
    qf (hubD 0 1) (wave t U x) = pair t U x := by
  obtain ⟨hr,he⟩ := spec ht hu hx
  have hh := (ground ht hu hr).2.2.2
  rw [he] at hh
  refine ⟨?_,(components ht hu hr).2⟩
  rw [wave,evaluate ht hu hr,hh]
  ring

theorem free_pair (ht : 0 < t) (hx : |x| < 1) : pair t 0 x = (1 + x ^ 2) / 2 := by
  obtain ⟨hr,he⟩ := spec ht le_rfl hx
  rw [(free_root ht hr).2] at he
  rw [pair,he,double,(free_root ht hx).1,one_mul]

lemma second_moment (ψ : Vec) :
    pairOccupation occD (vecMulVec ψ ψ) 0 0 = qf (hubD 0 1) ψ +
      2 * dens occD ψ 0 - ψ ⬝ᵥ ψ := by
  simp [pairOccupation,ensDens,qf,dens,occD,hubD,vecMulVec_apply,dotProduct,
    mulVec,Fin.sum_univ_four]
  ring

theorem variance (ht : 0 < t) (hu : 0 ≤ U) (hx : |x| < 1) :
    let ψ := wave t U x
    pairOccupation occD (vecMulVec ψ ψ) 0 0 - dens occD ψ 0 * dens occD ψ 0 =
      pair t U x - x ^ 2 := by
  obtain ⟨_,hn,hp,_⟩ := fixed ht hu hx
  dsimp only
  rw [second_moment,(expectation ht hu hx).2,hp,hn,charges,cons_val_zero]
  ring

end

end DFT.Lattice.Bridge.Coupling
