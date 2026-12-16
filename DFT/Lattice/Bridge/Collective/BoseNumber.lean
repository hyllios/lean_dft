/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.BoseLattice.Rotation

/-!
# Sharp number in a single lattice mode

Build a vector and both ladder images in the common form domain
without any occupation cutoff.

## Main results

* `numberVector` places all bosons on one site.
* `number_mean` verifies that the field amplitude vanishes.
-/

namespace DFT.Lattice.Bridge.Collective

open Matrix BoseLattice.Paired
open scoped InnerProductSpace ComplexConjugate
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
lemma bump_cancel (i : ι) (m n : ι → ℕ) : inc i m = inc i n ↔ m = n :=
  add_left_inj _

def ket (m : ι → ℕ) : Space ι := lp.single 2 m 1

omit [DecidableEq ι] in
lemma ket_apply (m n : ι → ℕ) : ket m n = if n = m then 1 else 0 := by
  simp [ket,lp.single_apply,Pi.single_apply]

omit [DecidableEq ι] in
lemma ket_inner (m n : ι → ℕ) :
    ⟪ket m,ket n⟫_ℂ = if m = n then 1 else 0 := by
  rw [ket,lp.inner_single_left,ket_apply]
  simp [RCLike.inner_apply]

def loadSite (c : ι) (N : ℕ) : ι → ℕ := Pi.single c N

omit [Fintype ι] in
lemma inc_load (c : ι) (N : ℕ) :
    inc c (loadSite c N) = loadSite c (N+1) := by
  simp [inc,loadSite,Pi.single_add]

def numberVector (c : ι) (N : ℕ) : State ι where
  x := ket (loadSite c N)
  y i := if i = c then (Real.sqrt N : ℂ) • ket (loadSite c (N-1)) else 0
  z i := (Real.sqrt (loadSite c N i + 1 : ℝ) : ℂ) • ket (inc i (loadSite c N))
  down i m := by
    by_cases h : inc i m = loadSite c N
    · have he := congrFun h i
      rw [inc_self] at he
      have hi : i = c := by
        by_contra hn
        simp [loadSite,hn] at he
      subst i
      simp [loadSite] at he
      cases N with
      | zero => omega
      | succ k =>
        rw [← inc_load,bump_cancel] at h
        rw [ket_apply,ite_eq_left (show inc c m = _ from by rw [← inc_load,h])]
        simp only [eq_self,ite_true,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,ket_apply]
        simp [h,loadSite]
    · rw [ket_apply,ite_eq_right h,mul_zero]
      split_ifs with hi
      · subst i
        cases N with
        | zero => simp
        | succ k =>
          rw [← inc_load,bump_cancel] at h
          simp only [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,ket_apply]
          simp [h]
      · rfl
  up i m := by
    simp only [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,ket_apply,bump_cancel]
    split_ifs with h
    · rw [h]
    · simp
  empty i m h := by
    have hn : m ≠ inc i (loadSite c N) := by
      intro he
      rw [he,inc_self] at h
      omega
    simp only [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,ket_apply,ite_eq_right hn,mul_zero]

lemma number_norm (c : ι) (N : ℕ) : ‖(numberVector c N).x‖ = 1 := by
  simp [numberVector,ket,lp.norm_single (by norm_num : (0 : ENNReal) < 2)]

theorem number_mean (c : ι) (N : ℕ) :
    ⟪(numberVector c N).x,(numberVector c N).y c⟫_ℂ = 0 := by
  cases N with
  | zero => simp [numberVector]
  | succ k =>
    have hn : loadSite c (k+1) ≠ loadSite c k := by
      intro he
      simpa [loadSite] using congrFun he c
    simp only [numberVector,eq_self,ite_true,inner_smul_right,ket_inner]
    simp [hn]

lemma number_count (c : ι) (N : ℕ) :
    ⟪(numberVector c N).y c,(numberVector c N).y c⟫_ℂ = N := by
  simp only [numberVector,eq_self,ite_true,inner_smul_left,inner_smul_right,ket_inner,
    Complex.conj_ofReal,mul_one,← Complex.ofReal_mul,Real.mul_self_sqrt (Nat.cast_nonneg _),
    Complex.ofReal_natCast]

end

end DFT.Lattice.Bridge.Collective
