/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.TDDFT.Geometric.Projection

/-!
# Geometric singularities and invisible potentials

## Main results

* `kernel_iff` tests a field on the occupied configurations.
* `regular_iff` reduces invertibility to a real linear system on that support.
* `shared_eigenstate` shifts a difference of potentials into the Gram kernel.
-/

namespace DFT.Lattice.TDDFT.Geometric

open Matrix DFT.Lattice.HK

variable {C V : Type*} [Fintype C] [Fintype V] (n : V → C → ℝ)
  (x : State C) (w : V → ℝ)

lemma gram_zero_iff : gram n x *ᵥ w = 0 ↔ normal n x w = 0 := by
  constructor
  · intro h
    rw [← pair_self_eq_zero, normal_pair, half_normal, h, dotProduct_zero]
  · intro h
    rw [← half_normal, h]
    funext i
    simp [half, pair]

/-- At nonzero configurations of a complex state, the diagonal action must vanish. -/
theorem kernel_iff : gram n x *ᵥ w = 0 ↔
    ∀ c, x.1 c ≠ 0 ∨ x.2 c ≠ 0 → ∑ i, w i * n i c = 0 := by
  rw [gram_zero_iff]
  constructor
  · intro h c hc
    rcases hc with h1 | h2
    · exact (mul_eq_zero.mp (congrFun (congrArg Prod.fst h) c)).resolve_right h1
    · exact (mul_eq_zero.mp (congrFun (congrArg Prod.snd h) c)).resolve_right h2
  · intro h
    apply Prod.ext
    · funext c
      change (∑ i, w i * n i c) * x.1 c = 0
      by_cases hc : x.1 c = 0
      · rw [hc, mul_zero]
      rw [h c (.inl hc), zero_mul]
    · funext c
      change (∑ i, w i * n i c) * x.2 c = 0
      by_cases hc : x.2 c = 0
      · rw [hc, mul_zero]
      rw [h c (.inr hc), zero_mul]

theorem regular_iff [DecidableEq V] : (gram n x).det ≠ 0 ↔
    ∀ w : V → ℝ, (∀ c, x.1 c ≠ 0 ∨ x.2 c ≠ 0 → ∑ i, w i * n i c = 0) → w = 0 := by
  rw [← isUnit_iff_ne_zero, ← isUnit_iff_isUnit_det, ← mulVec_injective_iff_isUnit]
  simp only [← kernel_iff]
  constructor
  · exact fun h w hw => h (hw.trans (mulVec_zero _).symm)
  · intro h a b hab
    exact sub_eq_zero.mp (h (a - b) (by rw [mulVec_sub, hab, sub_self]))

/-- Only the energy difference fixes the constant to subtract. -/
theorem shift {N : ℝ} (hN : ∀ c, ∑ i, n i c = N) (hne : N ≠ 0)
    {e : ℝ} (h : ∀ c, x.1 c ≠ 0 ∨ x.2 c ≠ 0 → ∑ i, w i * n i c = e) :
    gram n x *ᵥ (fun i => w i - e / N) = 0 := by
  rw [kernel_iff]
  intro c hc
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hN, h c hc,
    div_mul_cancel₀ _ hne, sub_self]

/-- A nonconstant difference of fields sharing an eigenstate forces singularity.
The free Hamiltonian can mix real and imaginary parts. -/
theorem shared_eigenstate [DecidableEq V] {N : ℝ} (hN : ∀ c, ∑ i, n i c = N) (hne : N ≠ 0)
    (H : State C → State C) {v v' : V → ℝ} {e e' : ℝ}
    (h : H x + normal n x v = e • x) (h' : H x + normal n x v' = e' • x)
    (hd : ¬ ∃ k, ∀ i, v i - v' i = k) : (gram n x).det = 0 := by
  have he : normal n x (v - v') = (e - e') • x := by
    have hh : normal n x (v - v') = normal n x v - normal n x v' := by
      ext c <;> simp [normal, act, sub_mul, Finset.sum_sub_distrib]
    rw [hh, sub_smul, ← h, ← h']
    abel
  have hk := shift n x (v - v') hN hne (e := e - e') (by
    intro c hc
    rcases hc with h1 | h2
    · exact mul_right_cancel₀ h1 (congrFun (congrArg Prod.fst he) c)
    · exact mul_right_cancel₀ h2 (congrFun (congrArg Prod.snd he) c))
  by_contra hreg
  have hzero := (regular_iff n x).mp hreg _ ((kernel_iff n x _).mp hk)
  exact hd ⟨(e - e') / N, fun i => sub_eq_zero.mp (congrFun hzero i)⟩

end DFT.Lattice.TDDFT.Geometric
