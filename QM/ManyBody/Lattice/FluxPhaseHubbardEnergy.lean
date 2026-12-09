/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.ManyBody.Lattice.FluxPhaseHubbardBasis

/-!
# Hubbard energy across a spatial mirror

The two halves have both spin species. The matrices in the physical Hamiltonian
are ordinary creation, annihilation and number operators on the full Fock space.
The coefficient transformation gives signed pair hopping and preserves the
centered interaction, also for site-dependent mirror-symmetric interactions.

## Main results

* `spatialHubbard_expectation` gives the physical energy in right-hole coordinates.
-/

namespace QM.ManyBody

open Matrix Finset Complex

variable {N M K : ℕ}

private abbrev Sites (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

/-- Spin orbital at a site of one half. -/
def mirrorOrbital (σ : Bool) (x : Fin N) : Fin (N + N) := if σ then upM x else dnM x

private lemma orbital_inj (σ : Bool) : Function.Injective (mirrorOrbital (N := N) σ) := by
  cases σ
  · exact dnM_injective
  · exact upM_injective

private noncomputable def centered (i : Fin K) : FockOp K := num i - (2⁻¹ : ℂ) • 1

/-- Hopping and centered interaction on an embedded spinful half. -/
noncomputable def embeddedHubbard (e : Fin (N + N) → Fin K) (A : Sites N) (U : Fin N → ℝ) :
    FockOp K :=
  (∑ σ : Bool, ∑ x, ∑ y, A x y • (cre (e (mirrorOrbital σ x)) * ann (e (mirrorOrbital σ y)))) +
    ∑ x, (U x : ℂ) • (centered (e (upM x)) * centered (e (dnM x)))

/-- The physical Hubbard Hamiltonian in spatial mode order. The cut hopping preserves
spin and the on-site couplings on mirror partners agree. -/
noncomputable def spatialHubbard (A C : Sites N) (r : Fin N → ℂ) (U : Fin N → ℝ) :
    FockOp ((N + N) + (N + N)) :=
  embeddedHubbard upM A U + embeddedHubbard dnM C U +
    ∑ σ : Bool, ∑ x, let i := mirrorOrbital σ x
      r x • (cre (upM i) * ann (dnM i)) + star (r x) • (cre (dnM i) * ann (upM i))

private lemma center_comm (i j : Fin K) : Commute (centered i) (centered j) := by
  unfold centered
  exact ((commute_num i j).sub_right ((Commute.one_right _).smul_right _)).sub_left
    ((Commute.one_left _).smul_left _)

private lemma coord_centerL (i : Fin M) (f : Finset (Fin (M + M)) → ℂ) :
    spatialCoordinates (centered (upM i) *ᵥ f) = centered i * spatialCoordinates f := by
  simp only [centered, num, Matrix.sub_mulVec, Matrix.smul_mulVec, one_mulVec, coordinates_sub,
    coordinates_smul, coordinates_hop_left, sub_mul, Matrix.smul_mul, one_mul]

private lemma coord_centerR (i : Fin M) (f : Finset (Fin (M + M)) → ℂ) :
    spatialCoordinates (centered (dnM i) *ᵥ f) = -(spatialCoordinates f * centered i) := by
  have he := ann_mul_cre_add i i
  simp only [ite_true] at he
  rw [centered, num, Matrix.sub_mulVec, Matrix.smul_mulVec, one_mulVec, coordinates_sub,
    coordinates_smul, coordinates_hop_right, eq_sub_of_add_eq he]
  simp only [centered, num, mul_sub, Matrix.mul_smul, mul_one]
  module

private lemma coord_halfL (A : Sites N) (U : Fin N → ℝ) (f : Finset (Fin ((N + N) + (N + N))) → ℂ) :
    spatialCoordinates (embeddedHubbard upM A U *ᵥ f) =
      embeddedHubbard id A U * spatialCoordinates f := by
  have cc (x : Fin N) : spatialCoordinates
      ((centered (upM (upM x)) * centered (upM (dnM x))) *ᵥ f) =
      centered (upM x) * centered (dnM x) * spatialCoordinates f := by
    rw [← mulVec_mulVec, coord_centerL, coord_centerL, Matrix.mul_assoc]
  simp only [embeddedHubbard, add_mulVec, sum_mulVec, smul_mulVec, coordinates_add,
    coordinates_sum, coordinates_smul, coordinates_hop_left, Matrix.add_mul, Matrix.sum_mul,
    Matrix.smul_mul, id_eq, cc]

private lemma coord_halfR (C : Sites N) (hz : ∀ i, C i i = 0) (U : Fin N → ℝ)
    (f : Finset (Fin ((N + N) + (N + N))) → ℂ) :
    spatialCoordinates (embeddedHubbard dnM C U *ᵥ f) =
      spatialCoordinates f * embeddedHubbard id (-C) U := by
  let W := spatialCoordinates f
  have hop (σ : Bool) (x y : Fin N) :
      C x y • (W * (ann (mirrorOrbital σ y) * cre (mirrorOrbital σ x))) =
      W * ((-C x y) • (cre (mirrorOrbital σ x) * ann (mirrorOrbital σ y))) := by
    by_cases h : x = y
    · subst y; simp [hz]
    · have he := ann_mul_cre_add (mirrorOrbital σ y) (mirrorOrbital σ x)
      rw [ite_eq_right ((orbital_inj σ).ne (Ne.symm h))] at he
      simp [eq_neg_of_add_eq_zero_left he]
  simp only [embeddedHubbard, add_mulVec, sum_mulVec, smul_mulVec, coordinates_add,
    coordinates_sum, coordinates_smul, coordinates_hop_right, Matrix.mul_add, Matrix.mul_sum,
    id_eq, Matrix.neg_apply]
  apply congrArg₂ (· + ·)
  · exact Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun x _ =>
      Finset.sum_congr rfl fun y _ => hop σ x y
  · apply Finset.sum_congr rfl
    intro x _
    rw [← mulVec_mulVec, coord_centerR, coord_centerR, neg_mul, neg_neg, Matrix.mul_smul,
      Matrix.mul_assoc, (center_comm (dnM x) (upM x)).eq]

/-- Pair transfer between the two halves in coefficient-matrix coordinates. -/
def cutPair (W : FockOp M) (i : Fin M) (z : ℂ) : FockOp M :=
  z • (cre i * W * ann i) + star z • (ann i * W * cre i)

/-- The physical Hamiltonian acting on all coefficients, before taking its expectation. -/
theorem coordinates_spatialHubbard (A C : Sites N) (hz : ∀ i, C i i = 0) (r : Fin N → ℂ)
    (U : Fin N → ℝ) (f : Finset (Fin ((N + N) + (N + N))) → ℂ) :
    let W := spatialCoordinates f
    spatialCoordinates (spatialHubbard A C r U *ᵥ f) =
      embeddedHubbard id A U * W + W * embeddedHubbard id (-C) U -
      ∑ σ : Bool, ∑ x, cutPair W (mirrorOrbital σ x) (r x) := by
  dsimp only
  simp only [spatialHubbard, add_mulVec, sum_mulVec, smul_mulVec, coordinates_add,
    coordinates_sum, coordinates_smul, coord_halfL, coord_halfR C hz, (coordinates_cut _ _).1,
    (coordinates_cut _ _).2, cutPair, smul_neg, ← neg_add, Finset.sum_neg_distrib, sub_eq_add_neg]

/-- Expectation numerator in the full physical Fock basis. -/
noncomputable def spatialHubbardEnergy (A C : Sites N) (r : Fin N → ℂ) (U : Fin N → ℝ)
    (Ψ : Fock ((N + N) + (N + N))) : ℝ :=
  (∑ w, star (Ψ w) * (spatialHubbard A C r U *ᵥ Ψ.ofLp) w).re

/-- Half Hamiltonian contributions and the cross-bond hopping expectation. -/
noncomputable def hubbardTraceEnergy (A C : Sites N) (r : Fin N → ℂ) (U : Fin N → ℝ)
    (W : FockOp (N + N)) : ℝ :=
  (W * Wᴴ * embeddedHubbard id A U).trace.re + (Wᴴ * W * embeddedHubbard id (-C) U).trace.re -
    ∑ σ : Bool, ∑ x, (Wᴴ * cutPair W (mirrorOrbital σ x) (r x)).trace.re

theorem spatialHubbard_expectation (A C : Sites N) (hz : ∀ i, C i i = 0) (r : Fin N → ℂ)
    (U : Fin N → ℝ) (Ψ : Fock ((N + N) + (N + N))) :
    spatialHubbardEnergy A C r U Ψ = hubbardTraceEnergy A C r U (spatialCoordinates Ψ.ofLp) := by
  unfold spatialHubbardEnergy
  rw [← spatialCoordinates_inner Ψ.ofLp, coordinates_spatialHubbard A C hz]
  simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_sum, trace_sub, trace_add, trace_sum,
    Complex.sub_re, Complex.add_re, Complex.re_sum, hubbardTraceEnergy]
  simp only [← Matrix.mul_assoc]
  rw [trace_mul_comm (_ * _) (spatialCoordinates Ψ.ofLp), ← Matrix.mul_assoc]

end QM.ManyBody
