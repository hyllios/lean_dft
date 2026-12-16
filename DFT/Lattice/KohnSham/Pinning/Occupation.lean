/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.KohnSham.Pinning.Ground

/-!
# Site fields implementing a pinning penalty

For normalized vectors the penalty is the sum of the unwanted
occupations and the unwanted holes. This implements the penalty by
ordinary fields, up to a constant energy shift.

## Main results

* `cost` writes the quadratic form as a sum of site errors.
* `mixture` excludes cancellations between members of an ensemble.
-/

namespace DFT.Lattice.KohnSham.Pinning

noncomputable section
open Matrix QM.Finite DFT.Lattice.HK

variable {C : Type*} [Fintype C] [DecidableEq C]
variable {H : Matrix C C ℝ} {w : C → ℝ} {x : C → ℝ} {a E : ℝ}
variable {V I : Type*} {n : V → C → ℝ} {S T : Finset V}

def weight (n : V → C → ℝ) (S T : Finset V) (c : C) :=
  (∑ i ∈ S, n i c) + ∑ i ∈ T, (1 - n i c)

omit [Fintype C] [DecidableEq C] in
lemma weight_nonneg (hn : ∀ i c, n i c ∈ Set.Icc (0 : ℝ) 1) (c : C) :
    0 ≤ weight n S T c :=
  add_nonneg (Finset.sum_nonneg fun i _ => (hn i c).1)
    (Finset.sum_nonneg fun i _ => sub_nonneg.mpr (hn i c).2)

theorem cost (n : V → C → ℝ) (S T : Finset V) (hx : x ⬝ᵥ x = 1) :
    penalty (weight n S T) x = (∑ i ∈ S, dens n x i) + ∑ i ∈ T, (1 - dens n x i) := by
  have he (c : C) : x c * (weight n S T c * x c) = weight n S T c * x c ^ 2 := by ring
  simp only [penalty,qf,dotProduct,mulVec_diagonal,he]
  simp only [weight,add_mul,Finset.sum_mul,
    Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm]; rfl
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp only [sub_mul,one_mul,Finset.sum_sub_distrib,dens]
  rw [show ∑ c, x c ^ 2 = 1 from by simpa [sq,dotProduct] using hx]

theorem mixture [Fintype I] (hw : ∀ c, 0 ≤ w c) {p : I → ℝ} (hp : ∀ i, 0 ≤ p i)
    (y : I → C → ℝ) :
    (∑ i, p i * penalty w (y i)) = 0 ↔ ∀ i, 0 < p i → Allowed w (y i) := by
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (hp i) (penalty_nonneg hw _)]
  constructor
  · intro h i hi
    exact (allowed_iff hw).mpr ((mul_eq_zero.mp (h i (Finset.mem_univ _))).resolve_left hi.ne')
  intro h i _
  rcases (hp i).eq_or_lt with he|hl
  · rw [← he,zero_mul]
  rw [(allowed_iff hw).mp (h i hl),mul_zero]

end
end DFT.Lattice.KohnSham.Pinning
