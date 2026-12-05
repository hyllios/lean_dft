/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.Finite.Topology.DiscreteBerryPhase
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Wannier centres from the projected position operator

Multiplication by the position phase in real space advances momentum by one site of
the cyclic grid. Projecting after each step gives a return matrix on the starting
occupied fibre after one circuit. Its eigenvalue arguments divided by `2π` are the
Wannier centres in cell units, modulo one.

## Main results

* `projectedPositionShift_circuit` identifies the return matrix with the action of
  the iterated projected position operator on occupied states.
* `wannierCentre_phase_sum` identifies the sum of its eigenvalue phases, with
  algebraic multiplicity, with the discrete Berry phase in `Real.Angle`.
-/

namespace QM.Finite

open Matrix

variable {L : ℕ} [NeZero L] {a n : Type*}

/-- In the discrete Fourier transform, the position phase `exp(2πiX/L)` advances
each momentum component by one. -/
theorem dft_positionPhase (ψ : ZMod L → a → ℂ) (k : ZMod L) :
    ZMod.dft (fun x => ZMod.stdAddChar x • ψ x) k = ZMod.dft ψ (k - 1) := by
  simp only [ZMod.dft_apply, smul_smul, ← AddChar.map_add_eq_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [show -(x * k) + x = -(x * (k - 1)) by ring]

variable [Fintype a] [Fintype n] [DecidableEq n]

/-- The compression `P exp(2πiX/L) P` in momentum coordinates. -/
noncomputable def projectedPositionShift (P : ZMod L → Matrix a a ℂ)
    (ψ : ZMod L → a → ℂ) (k : ZMod L) : a → ℂ :=
  P k *ᵥ P (k - 1) *ᵥ ψ (k - 1)

/-- Occupied-coordinate transport for `m` forward steps starting at `k`.
The newest overlap acts on the left. -/
noncomputable def wannierTransport (u : ZMod L → Matrix a n ℂ) (k : ZMod L) :
    ℕ → Matrix n n ℂ
  | 0 => 1
  | m + 1 => ((u (k + m + 1))ᴴ * u (k + m)) * wannierTransport u k m

omit [NeZero L] in
/-- After one circuit the projected position shift acts separately on each occupied fibre. -/
theorem projectedPositionShift_circuit (u : ZMod L → Matrix a n ℂ)
    (hu : ∀ j, (u j)ᴴ * u j = 1) (c : ZMod L → n → ℂ) (k : ZMod L) :
    ((projectedPositionShift (fun j => u j * (u j)ᴴ))^[L] (fun j => u j *ᵥ c j)) k =
      u k *ᵥ wannierTransport u k L *ᵥ c k := by
  have steps (m : ℕ) :
      ((projectedPositionShift (fun j => u j * (u j)ᴴ))^[m] (fun j => u j *ᵥ c j)) (k + m) =
        u (k + m) *ᵥ wannierTransport u k m *ᵥ c k := by
    induction m with
    | zero => simp [wannierTransport]
    | succ m ih =>
      rw [Function.iterate_succ_apply', projectedPositionShift, Nat.cast_succ, ← add_assoc,
        add_sub_cancel_right, ih, wannierTransport]
      simp only [mulVec_mulVec, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (u (k + m))ᴴ, hu, Matrix.one_mul]
  simpa only [ZMod.natCast_self, add_zero] using steps L

omit [NeZero L] in
private theorem det_wannierTransport (u : ZMod L → Matrix a n ℂ) (k : ZMod L) (m : ℕ) :
    (wannierTransport u k m).det =
      star (∏ j ∈ Finset.range m, overlapLink u 1 (k + (j : ZMod L))) := by
  induction m with
  | zero => simp [wannierTransport]
  | succ m ih =>
    rw [wannierTransport, det_mul, ih, Finset.prod_range_succ, star_mul]
    congr 1
    rw [overlapLink, ← det_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]

open scoped Fin.CommRing in
/-- Reversing the overlap orientation conjugates the Berry product. -/
theorem det_wannierTransport_circuit (u : ZMod L → Matrix a n ℂ) (k : ZMod L) :
    (wannierTransport u k L).det = star (berryOverlapProduct u) := by
  rw [det_wannierTransport, berryOverlapProduct, ← Fin.prod_univ_eq_prod_range]
  apply congrArg star
  have equiv_cast (i : Fin L) : (ZMod.finEquiv L) i = (i.val : ZMod L) := by
    rw [← map_natCast (ZMod.finEquiv L), Fin.cast_val_eq_self]
  calc
    _ = ∏ j : ZMod L, overlapLink u 1 (k + j) := by
      simpa only [RingEquiv.toEquiv_eq_coe, RingEquiv.coe_toEquiv, equiv_cast] using
        (ZMod.finEquiv L).toEquiv.prod_comp (fun j => overlapLink u 1 (k + j))
    _ = _ := Equiv.prod_comp (Equiv.addLeft k) (overlapLink u 1)

private theorem arg_multiset_prod (s : Multiset ℂ) (hs : s.prod ≠ 0) :
    (s.map (fun z : ℂ => (z.arg : Real.Angle))).sum = (s.prod.arg : Real.Angle) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    rw [Multiset.prod_cons, mul_ne_zero_iff] at hs
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.prod_cons,
      Complex.arg_mul_coe_angle hs.1 hs.2, ih hs.2]

/-- The sum of the eigenvalue arguments of the occupied return matrix equals the
Berry phase modulo `2π`. Roots of the characteristic polynomial count multiplicities. -/
theorem wannierCentre_phase_sum (u : ZMod L → Matrix a n ℂ) (k : ZMod L)
    (hne : ∀ j, overlapLink u 1 j ≠ 0) :
    ((wannierTransport u k L).charpoly.roots.map (fun z : ℂ => (z.arg : Real.Angle))).sum =
      (discreteBerryPhase u : Real.Angle) := by
  have h : berryOverlapProduct u ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hne j
  rw [arg_multiset_prod, ← det_eq_prod_roots_charpoly, det_wannierTransport_circuit]
  · exact Complex.arg_conj_coe_angle _
  · rw [← det_eq_prod_roots_charpoly, det_wannierTransport_circuit]
    exact star_ne_zero.mpr h

end QM.Finite
