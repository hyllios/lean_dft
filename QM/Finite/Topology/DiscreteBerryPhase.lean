/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.Finite.Topology.LatticeChern

/-!
# Discrete Berry phase on a periodic chain

The occupied frames at successive points of a cyclic momentum grid determine a
product of overlap determinants, including the link from the last point to the first.
Its negative principal argument gives the discrete Berry phase when all links are nonzero.

## Main results

* `berryOverlapProduct_gauge` proves that a sitewise unitary change preserves the
  complex product itself.
* `discreteBerryPhase_eq_of_projector_eq` gives the same real phase for any
  orthonormal frames of the same occupied projectors, with nonvanishing inherited
  by the second frame.
-/

namespace QM.Finite

open Matrix

variable {L : ℕ} [NeZero L] {a n : Type*} [Fintype a] [Fintype n] [DecidableEq n]

/-- Product of overlap determinants over one circuit of the momentum grid. -/
noncomputable def berryOverlapProduct (u : ZMod L → Matrix a n ℂ) : ℂ :=
  ∏ k, overlapLink u 1 k

/-- The phase convention is minus the principal argument of the cyclic overlap product. -/
noncomputable def discreteBerryPhase (u : ZMod L → Matrix a n ℂ) : ℝ :=
  -(berryOverlapProduct u).arg

/-- Endpoint determinant factors cancel because translation permutes the cyclic grid. -/
theorem berryOverlapProduct_gauge (u : ZMod L → Matrix a n ℂ) (g : ZMod L → unitaryGroup n ℂ) :
    berryOverlapProduct (fun k => u k * (g k).val) = berryOverlapProduct u := by
  have hn : (∏ k, (g k).val.det) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ => (UnitaryGroup.det_isUnit (g k)).ne_zero
  have shift : (∏ k, (g (k + 1)).val.det) = ∏ k, (g k).val.det :=
    Equiv.prod_comp (Equiv.addRight (1 : ZMod L)) (fun k => (g k).val.det)
  simp only [berryOverlapProduct, overlapLink_gauge, Finset.prod_mul_distrib,
    Finset.prod_inv_distrib, shift]
  field_simp

/-- For orthonormal frames of identical occupied projectors, nonzero neighboring
overlaps for the first frame give nonzero overlaps and the same phase for the second. -/
theorem discreteBerryPhase_eq_of_projector_eq (u v : ZMod L → Matrix a n ℂ)
    (hu : ∀ k, (u k)ᴴ * u k = 1) (hv : ∀ k, (v k)ᴴ * v k = 1)
    (hP : ∀ k, u k * (u k)ᴴ = v k * (v k)ᴴ) (hne : ∀ k, overlapLink u 1 k ≠ 0) :
    (∀ k, overlapLink v 1 k ≠ 0) ∧ discreteBerryPhase u = discreteBerryPhase v := by
  obtain ⟨g, rfl⟩ := exists_unitary_frame_change u v hu hv hP
  constructor
  · intro k
    rw [overlapLink_gauge]
    exact mul_ne_zero (mul_ne_zero (inv_ne_zero (UnitaryGroup.det_isUnit (g k)).ne_zero) (hne k))
      (UnitaryGroup.det_isUnit (g (k + 1))).ne_zero
  · simp only [discreteBerryPhase, berryOverlapProduct_gauge]

end QM.Finite
