/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Bose.Domain

/-!
# Common form domain on the Bose occupation lattice

## Main results

* `State.adjoint`, `State.normal` and `State.pair` give the adjoint
  and ordering identities without requiring two successive ladder actions.
-/

namespace DFT.Lattice.Bridge.BoseLattice.Paired

open QM.ManyBody.BoseMode
open scoped InnerProductSpace ComplexConjugate ComplexOrder
noncomputable section

variable {ι : Type*} [DecidableEq ι]

/-- Occupation amplitudes, with no bound on any occupation. -/
abbrev Space (ι : Type*) := ↥(lp (fun _ : ι → ℕ ↦ ℂ) 2)

/-- Add one particle at a site. -/
def inc (i : ι) (m : ι → ℕ) := m + Pi.single i 1

@[simp] lemma inc_self (i : ι) (m : ι → ℕ) : inc i m i = m i + 1 := by simp [inc]

lemma inc_other {i j : ι} (h : j ≠ i) (m : ι → ℕ) : inc i m j = m j := by
  simp [inc, h]

lemma inc_comm (i j : ι) (m : ι → ℕ) : inc i (inc j m) = inc j (inc i m) := by
  simp only [inc, add_right_comm]

lemma predecessor (i : ι) (m : ι → ℕ) (h : m i ≠ 0) : ∃ n, inc i n = m := by
  refine ⟨m - Pi.single i 1, ?_⟩
  funext j
  by_cases hj : j = i
  · subst j
    simp [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr h)]
  · simp [inc, hj]

/-- Wavefunction with its annihilation and creation images on the joint domain. -/
structure State (ι : Type*) [DecidableEq ι] where
  x : Space ι
  y : ι → Space ι
  z : ι → Space ι
  down : ∀ i m, y i m = (Real.sqrt (m i + 1 : ℝ) : ℂ) * x (inc i m)
  up : ∀ i m, z i (inc i m) = (Real.sqrt (m i + 1 : ℝ) : ℂ) * x m
  empty : ∀ i m, m i = 0 → z i m = 0

omit [DecidableEq ι] in
lemma norm_sum (x : Space ι) : HasSum (fun m ↦ ‖x m‖ ^ 2) (‖x‖ ^ 2) := by
  simpa using lp.hasSum_norm (by norm_num : 0 < (2 : ENNReal).toReal) x

private lemma shift {f : (ι → ℕ) → ℂ} {a : ℂ} (i : ι) (h : HasSum f a)
    (hz : ∀ m, m i = 0 → f m = 0) : HasSum (fun m ↦ f (inc i m)) a := by
  have hi : Function.Injective (inc i) := fun _ _ he ↦ add_right_cancel he
  exact (hi.hasSum_iff fun m hm ↦ hz m (by_contra fun hn ↦ hm (predecessor i m hn))).mpr h

namespace State

variable (v : State ι)

theorem adjoint (i : ι) : ⟪v.z i, v.x⟫_ℂ = ⟪v.x, v.y i⟫_ℂ := by
  have h := shift i (lp.hasSum_inner (𝕜 := ℂ) (v.z i) v.x)
    (fun m hm ↦ by simp [v.empty i m hm])
  apply h.unique
  refine (lp.hasSum_inner (𝕜 := ℂ) v.x (v.y i)).congr_fun fun m ↦ ?_
  simp only [v.up, v.down, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

theorem pair (i j : ι) : ⟪v.y i, v.z j⟫_ℂ = ⟪v.y j, v.z i⟫_ℂ := by
  have hs (k l : ι) := shift l (lp.hasSum_inner (𝕜 := ℂ) (v.y k) (v.z l))
    (fun m hm ↦ by simp [v.empty l m hm])
  by_cases h : i = j
  · rw [h]
  apply (hs i j).unique
  refine (hs j i).congr_fun fun m ↦ ?_
  simp only [v.up, v.down, inc_other h, inc_other (Ne.symm h), inc_comm i j, RCLike.inner_apply,
    map_mul, Complex.conj_ofReal]
  ring

lemma number (i : ι) : ⟪v.z i, v.z i⟫_ℂ = ⟪v.y i, v.y i⟫_ℂ + ⟪v.x, v.x⟫_ℂ := by
  have h := shift i (lp.hasSum_inner (𝕜 := ℂ) (v.z i) (v.z i))
    (fun m hm ↦ by simp [v.empty i m hm])
  have k : HasSum (fun m ↦ (m i : ℂ) * ⟪v.x m, v.x m⟫_ℂ) ⟪v.y i, v.y i⟫_ℂ := by
    have hi : Function.Injective (inc i) := fun _ _ he ↦ add_right_cancel he
    apply (hi.hasSum_iff fun m hm ↦ ?_).mp
    · refine (lp.hasSum_inner (𝕜 := ℂ) (v.y i) (v.y i)).congr_fun fun m ↦ ?_
      simp only [Function.comp_apply, inc_self, v.down, RCLike.inner_apply, map_mul,
        Complex.conj_ofReal, Nat.cast_add, Nat.cast_one]
      have he : (Real.sqrt (m i + 1 : ℝ) : ℂ) ^ 2 = m i + 1 := by
        exact_mod_cast Real.sq_sqrt (by positivity : 0 ≤ (m i + 1 : ℝ))
      rw [← he]
      ring
    · have he : m i = 0 := by_contra fun hn ↦ hm (predecessor i m hn)
      simp [he]
  apply h.unique
  refine (k.add (lp.hasSum_inner (𝕜 := ℂ) v.x v.x)).congr_fun fun m ↦ ?_
  simp only [v.up, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  have he : (Real.sqrt (m i + 1 : ℝ) : ℂ) ^ 2 = m i + 1 := by
    exact_mod_cast Real.sq_sqrt (by positivity : 0 ≤ (m i + 1 : ℝ))
  linear_combination (v.x m * conj (v.x m)) * he

theorem normal (i j : ι) :
    ⟪v.z i, v.z j⟫_ℂ = ⟪v.y j, v.y i⟫_ℂ + if i = j then ⟪v.x, v.x⟫_ℂ else 0 := by
  by_cases hij : i = j
  · subst j
    simpa using v.number i
  rw [ite_eq_right hij, add_zero]
  have hi := shift i (lp.hasSum_inner (𝕜 := ℂ) (v.z i) (v.z j))
    (fun m hm ↦ by simp [v.empty i m hm])
  have hj := shift j hi (by
    intro m hm
    simp [v.empty j _ ((inc_other (Ne.symm hij) m).trans hm)])
  apply hj.unique
  refine (lp.hasSum_inner (𝕜 := ℂ) (v.y j) (v.y i)).congr_fun fun m ↦ ?_
  rw [v.up, inc_comm, v.up, v.down, v.down, inc_other hij, inc_other (Ne.symm hij)]
  simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

end State

end
end DFT.Lattice.Bridge.BoseLattice.Paired
