/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Scope.PhotonDimer
import QM.ManyBody.Bose.Displacement

/-!
# Displacement on the full photon form domain

Sum the identities on number vectors against the input amplitudes.
Convergence of the series for the lowered orbital is part of the
form domain hypothesis.

## Main results

* `intertwine` extends the displaced ladder identity to every orbital.
* `translate` acts on the two electronic components.
-/

namespace DFT.Scope.Photon

noncomputable section
open DFT.Scope.PhotonDimer Filter QM.ManyBody.BoseMode
open scoped InnerProductSpace Topology

lemma row_sum (u : Ladder) (z : ℂ) (m : ℕ) :
    HasSum (fun n => u n * displaced z n m) (displace z u m) := by
  have he (v : Ladder) : innerSL ℂ (basisVec m) v = v m := by
    change ⟪basisVec m,v⟫_ℂ = v m
    simp [basisVec,lp.inner_single_left,RCLike.inner_apply]
  have h := (lp.hasSum_single (by norm_num) u).mapL
    (displace z).toContinuousLinearEquiv.toContinuousLinearMap
  have hh := h.mapL (innerSL ℂ (basisVec m))
  simp only [LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    ContinuousLinearEquiv.coe_coe,he] at hh
  refine hh.congr_fun fun n => ?_
  have hs : (lp.single 2 n (u n) : Ladder) = u n • basisVec n := by
    simp [basisVec,← lp.single_smul]
  rw [hs,map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  rfl

theorem intertwine (u : Orbital) (z : ℂ) (m : ℕ) :
    (displace z u.lower + z • displace z u.amp : Ladder) m =
      √(↑m + 1) • displace z u.amp (m+1) := by
  have h := ((row_sum u.amp z (m+1)).mul_left (√(↑m+1) : ℂ)).sub
    ((row_sum u.amp z m).mul_left z)
  have hc := (hasSum_nat_add_iff' 1).mpr h
  simp only [Finset.range_one,Finset.sum_singleton] at hc
  have he (n : ℕ) := congrFun (lower_displaced z n) m
  simp only [lower,zero_mul,zero_add,lp.coeFn_add,lp.coeFn_smul,Pi.smul_apply,
    Pi.add_apply,smul_eq_mul] at he
  have hz := he 0
  simp only [Nat.cast_zero,Real.sqrt_zero,Complex.ofReal_zero,zero_mul,add_zero] at hz
  have hh := hc.congr_fun (g := fun n => u.lower n * displaced z n m) (by
    intro n
    simp only [Orbital.lower_apply,Complex.real_smul]
    have hn := he (n+1)
    rw [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one] at hn
    linear_combination -u.amp (n+1) * hn)
  have hd := hh.unique (row_sum u.lower z m)
  simp only [lp.coeFn_add,lp.coeFn_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Complex.real_smul]
  linear_combination -hd - u.amp 0 * hz

def move (a : ℝ) (u : Orbital) : Orbital where
  amp := displace a u.amp
  lower := displace a u.lower + (a : ℂ) • displace a u.amp
  lower_apply := intertwine u a

def translate (a : ℝ) (s : State) : State := (move a s.1,move a s.2)

end
end DFT.Scope.Photon
