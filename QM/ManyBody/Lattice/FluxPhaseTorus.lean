/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.ManyBody.Lattice.FluxPhaseMirror

/-!
# Minimizers under perpendicular reflections

A torus cut through opposite bonds in both directions has four quadrants.
A horizontal winding circuit crosses the horizontal-coordinate cut twice and
stays on one side of the other cut. Vertical windings have the transposed geometry.

## Main results

* `exists_perpendicular_winding_minimum` realizes the two canonical winding
  phases in the same energy minimizer.
-/

namespace QM.ManyBody

open Matrix Complex

variable {V q : Type*} [Fintype V] [DecidableEq V] [Fintype q] [DecidableEq q]

/-- Minimize the half-filled energy among all Hermitian matrices of the given entry magnitudes. -/
def IsFluxMinimum (T H : Matrix V V ℂ) : Prop :=
  H ∈ hoppingModuli T ∧ ∀ X ∈ hoppingModuli T, fermiSeaEnergy H ≤ fermiSeaEnergy X

/-- Apply a spatial reflection in the chosen coordinates, retaining the first half. -/
noncomputable def foldAlong (e : q ⊕ q ≃ V) (H : Matrix V V ℂ) : Matrix V V ℂ :=
  (foldLeft (H.submatrix e e)).submatrix e.symm e.symm

theorem IsFluxMinimum.foldAlong {T H : Matrix V V ℂ} (hm : IsFluxMinimum T H) (e : q ⊕ q ≃ V)
    (hc : MirrorBonds (T.submatrix e e)) : IsFluxMinimum T (foldAlong e H) := by
  let D := H.submatrix e e
  have hd : D.IsHermitian := hm.1.1.submatrix e
  have hc' : MirrorBonds D :=
    hc.of_moduli ⟨hd, fun i j => hm.1.2 (e i) (e j)⟩
  have hf := foldLeft_mem hd hc'
  have hg (X : Matrix (q ⊕ q) (q ⊕ q) ℂ) (hx : X ∈ hoppingModuli D) :
      X.submatrix e.symm e.symm ∈ hoppingModuli T := by
    refine ⟨hx.1.submatrix e.symm, fun i j => ?_⟩
    simpa [D] using (hx.2 (e.symm i) (e.symm j)).trans (hm.1.2 _ _)
  have he : fermiSeaEnergy (foldLeft D) = fermiSeaEnergy D := by
    apply foldLeft_min hd hc'
    intro X hx
    rw [fermiSeaEnergy_submatrix_equiv e hm.1.1, ← fermiSeaEnergy_submatrix_equiv e.symm hx.1]
    exact hm.2 _ (hg X hx)
  refine ⟨hg _ hf, fun X hx => ?_⟩
  change fermiSeaEnergy ((foldLeft D).submatrix e.symm e.symm) ≤ _
  rw [fermiSeaEnergy_submatrix_equiv _ hf.1, he,
    fermiSeaEnergy_submatrix_equiv _ hm.1.1]
  exact hm.2 X hx

private abbrev Quad (q : Type*) := (q ⊕ q) ⊕ (q ⊕ q)

/-- Exchange the two mirror coordinates of a site in four-quadrant order. -/
def swapCutAxes : Quad q ≃ Quad q :=
  let f : Quad q → Quad q :=
    Sum.elim (Sum.elim (Sum.inl ∘ Sum.inl) (Sum.inr ∘ Sum.inl))
      (Sum.elim (Sum.inl ∘ Sum.inr) (Sum.inr ∘ Sum.inr))
  have hi : Function.Involutive f := by rintro ((i | i) | (i | i)) <;> rfl
  hi.toPerm f

/-- A reflected circuit has the required sign and a possibly zero magnitude.
For positive bonds this determines its phase uniquely. -/
def CanonicalProduct (d : ℕ) (z : ℂ) : Prop :=
  ∃ a : ℝ, 0 ≤ a ∧ z = (-1 : ℂ) ^ d * (a : ℂ)

/-- The normalized phase of a nonzero canonical circuit product. -/
theorem CanonicalProduct.phase {d : ℕ} {z : ℂ} (h : CanonicalProduct d z) (hz : z ≠ 0) :
    z / (‖z‖ : ℂ) = (-1 : ℂ) ^ d := by
  obtain ⟨a, ha, rfl⟩ := h
  have hn : (a : ℂ) ≠ 0 := right_ne_zero_of_mul hz
  simp [norm_pow, Complex.norm_real, Real.norm_of_nonneg ha, hn]

omit [Fintype q] in
theorem foldLeft_circuit {d : ℕ} (H : Matrix (q ⊕ q) (q ⊕ q) ℂ) (hh : H.IsHermitian)
    (p : Fin (d + 1) → q) : CanonicalProduct d (mirrorCircuitProduct (foldLeft H) p) := by
  have hb : H.toBlocks₁₁.IsHermitian := hh.submatrix Sum.inl
  rw [foldLeft, mirror_circuit_product _ hb]
  exact ⟨_, mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => sq_nonneg _), rfl⟩

omit [Fintype q] [DecidableEq q] in
lemma mirrorCircuit_neg {d : ℕ} (H : Matrix (q ⊕ q) (q ⊕ q) ℂ)
    (p : Fin (d + 1) → q) : mirrorCircuitProduct (-H) p = mirrorCircuitProduct H p := by
  simp [mirrorCircuitProduct]

omit [Fintype V] [DecidableEq V] [Fintype q] in
lemma foldAlong_chart (e : q ⊕ q ≃ V) (H : Matrix V V ℂ) :
    (foldAlong e H).submatrix e e = foldLeft (H.submatrix e e) := by
  ext i j
  simp [foldAlong]

/-- Two perpendicular compatible mirror cuts suffice for a common global energy
minimizer with canonical products around horizontal and vertical windings.
A horizontal half-path lies in one lower quadrant and its reflection, with either
choice of row half. Vertical half-paths may occupy the entire lower half. -/
theorem exists_perpendicular_winding_minimum (T : Matrix (Quad q) (Quad q) ℂ)
    (ht : T.IsHermitian) (hy : MirrorBonds T)
    (hx : MirrorBonds (T.submatrix swapCutAxes swapCutAxes)) :
    ∃ H, IsFluxMinimum T H ∧
      (∀ (d : ℕ) (p : Fin (d + 1) → q ⊕ q), CanonicalProduct d (mirrorCircuitProduct H p)) ∧
      (∀ (d : ℕ) (p : Fin (d + 1) → q),
        CanonicalProduct d (mirrorCircuitProduct H.toBlocks₁₁ p) ∧
        CanonicalProduct d (mirrorCircuitProduct H.toBlocks₂₂ p)) := by
  obtain ⟨X, hX, hmin⟩ := exists_hopping_flux_minimum ht
  have hm : IsFluxMinimum T X := ⟨hX, hmin⟩
  let Y := foldAlong swapCutAxes X
  have hym : IsFluxMinimum T Y := hm.foldAlong _ hx
  have hzm : IsFluxMinimum T (foldLeft Y) :=
    hym.foldAlong (Equiv.refl _) hy
  refine ⟨foldLeft Y, hzm, fun _ p => foldLeft_circuit Y hym.1.1 p, ?_⟩
  intro d p
  let p' : Fin (d + 1) → q ⊕ q := Sum.inl ∘ p
  have hcanon := foldLeft_circuit (X.submatrix swapCutAxes swapCutAxes)
    (hX.1.submatrix swapCutAxes) p'
  have hY : CanonicalProduct d (mirrorCircuitProduct Y.toBlocks₁₁ p) := by
    have hh := foldAlong_chart swapCutAxes X
    rw [← hh] at hcanon
    exact hcanon
  exact ⟨hY, by change CanonicalProduct d (mirrorCircuitProduct (-Y.toBlocks₁₁) p)
                rwa [mirrorCircuit_neg]⟩

end QM.ManyBody
