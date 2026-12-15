/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.BoseLattice.Phase
import DFT.Lattice.Bridge.BoseLattice.OnsiteInverse

/-!
# Gauge covariance of the zero-temperature inverse

## Main results

* `transport` moves any fit along a site gauge change.
* `removable` handles a rephased real hopping with a diagonal pair field.
-/

namespace DFT.Lattice.Bridge.BoseLattice.Paired.Gauge

open Matrix Matrix.Spectral
open scoped InnerProductSpace ComplexConjugate ComplexOrder
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable (g : ι → Circle) {H Δ : Matrix ι ι ℂ} {n : ι → ℝ} {φ η : ι → ℂ}

/-- One phase per site on amplitudes and sources. -/
def vector (φ : ι → ℂ) (i : ι) := (g i : ℂ) * φ i

/-- Opposite phases on the two ends of the normal hopping. -/
def normalField (H : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i j ↦ (g i : ℂ) * H i j * (g j : ℂ)⁻¹

/-- Equal charges on the two ends of a pair term. -/
def pairField (Δ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i j ↦ (g i : ℂ) * Δ i j * (g j : ℂ)

theorem energy_eq (H Δ : Matrix ι ι ℂ) (η : ι → ℂ) (v : State ι) :
    energy (normalField g H) (pairField g Δ) (vector g η) (rotate g v) = energy H Δ η v := by
  have hn (i j : ι) : normalField g H i j * ⟪(rotate g v).y i, (rotate g v).y j⟫_ℂ =
      H i j * ⟪v.y i, v.y j⟫_ℂ := by
    simp only [normalField, of_apply, rotate, inner_smul_left, inner_smul_right,
      lift_inner, ← Circle.coe_inv_eq_conj, Circle.coe_inv]
    field_simp [Circle.coe_ne_zero]
  have hp (i j : ι) : pairField g Δ i j / 2 * ⟪(rotate g v).y i, (rotate g v).z j⟫_ℂ =
      Δ i j / 2 * ⟪v.y i, v.z j⟫_ℂ := by
    simp only [pairField, of_apply, rotate, inner_smul_left, inner_smul_right,
      lift_inner, ← Circle.coe_inv_eq_conj, Circle.coe_inv]
    field_simp [Circle.coe_ne_zero]
  have hs (i : ι) : vector g η i * ⟪(rotate g v).y i, (rotate g v).x⟫_ℂ =
      η i * ⟪v.y i, v.x⟫_ℂ := by
    simp only [vector, rotate, inner_smul_left, lift_inner, ← Circle.coe_inv_eq_conj,
      Circle.coe_inv]
    field_simp [Circle.coe_ne_zero]
  simp only [energy, drive, hn, hp, hs]

lemma ground_iff (v : State ι) :
    Ground (normalField g H) (pairField g Δ) (vector g η) (rotate g v) ↔ Ground H Δ η v := by
  have hu (w : State ι) : ‖(rotate g w).x‖ = ‖w.x‖ := lift_norm g _
  unfold Ground
  rw [hu, energy_eq]
  constructor
  · rintro ⟨hn, hh⟩
    refine ⟨hn, fun w hw ↦ ?_⟩
    rw [← energy_eq g H Δ η w]
    exact hh _ ((hu w).trans hw)
  · rintro ⟨hn, hh⟩
    refine ⟨hn, fun w hw ↦ ?_⟩
    have he := hh (rotate g⁻¹ w) (by change ‖lift g⁻¹ w.x‖ = 1; rwa [lift_norm])
    rw [← energy_eq g H Δ η (rotate g⁻¹ w)] at he
    have hi : rotate g (rotate g⁻¹ w) = w := by simpa using involution g⁻¹ w
    rwa [hi] at he

theorem transport (h : Fits H Δ η n φ) :
    Fits (normalField g H) (pairField g Δ) (vector g η) n (vector g φ) := by
  have hi (w : State ι) : rotate g (rotate g⁻¹ w) = w := by simpa using involution g⁻¹ w
  have hb (w : State ι) (hw : Ground (normalField g H) (pairField g Δ) (vector g η) w) :
      Ground H Δ η (rotate g⁻¹ w) :=
    (ground_iff g _).mp (by rwa [hi])
  obtain ⟨v, hv⟩ := h.1
  refine ⟨⟨rotate g v, (ground_iff g _).mpr hv⟩, ?_, ?_⟩
  · intro a b ha hb'
    obtain ⟨c, hc, he⟩ := h.2.1 _ _ (hb a ha) (hb b hb')
    refine ⟨c, hc, ?_⟩
    have hx (x : Space ι) : lift g (lift g⁻¹ x) = x := by simpa using undo g⁻¹ x
    simpa only [rotate, lift_smul, hx] using congrArg (lift g) he
  · intro w hw i
    obtain ⟨ha, hn⟩ := h.2.2 _ (hb w hw) i
    have he (a : State ι) : ⟪(rotate g a).x, (rotate g a).y i⟫_ℂ =
        (g i : ℂ) * ⟪a.x, a.y i⟫_ℂ ∧ ‖(rotate g a).y i‖ ^ 2 = ‖a.y i‖ ^ 2 := by
      simp only [rotate, inner_smul_right, lift_inner, norm_smul, Circle.norm_coe, one_mul,
        lift_norm, and_self]
    simpa only [hi, ha, hn, vector] using he (rotate g⁻¹ w)

omit [Fintype ι] in
lemma shift_field (H : Matrix ι ι ℂ) (u : ι → ℝ) :
    normalField g (field H u) = field (normalField g H) u := by
  ext i j
  by_cases h : i = j
  · subst j
    simp only [normalField, field, of_apply, Matrix.add_apply, diagonal_apply_eq]
    field_simp [Circle.coe_ne_zero]
  · simp [field, normalField, h]

omit [Fintype ι] in
lemma onsite : pairField g (-1) = diagonal fun i ↦ -(g i : ℂ) ^ 2 := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [pairField, sq]
  · simp [pairField, h]

/-- Every strictly positive depletion is attainable if hopping phases are removable
and the onsite pair phases can follow the gauge. -/
theorem removable {T : Matrix ι ι ℝ} (hT : T.IsSymm) (hn : ∀ i, ‖φ i‖ ^ 2 < n i) :
    ∃ (u : ι → ℝ) (η : ι → ℂ), Fits (field (normalField g (complexify T)) u)
      (diagonal fun i ↦ -(g i : ℂ) ^ 2) η n φ := by
  have hh (i : ι) : ‖vector g⁻¹ φ i‖ ^ 2 < n i := by
    simpa [vector, norm_mul] using hn i
  obtain ⟨u, _, hf⟩ := onsite_inverse hT n (vector g⁻¹ φ) hh
  have hx := transport g hf
  have he : vector g (vector g⁻¹ φ) = φ := by
    funext i
    simp [vector, Circle.coe_ne_zero]
  rw [shift_field, onsite, he] at hx
  exact ⟨u, _, hx⟩

omit [Fintype ι] [DecidableEq ι] in
lemma triangle_invariant (H : Matrix ι ι ℂ) (i j k : ι) :
    normalField g H i j * normalField g H j k * normalField g H k i =
      H i j * H j k * H k i := by
  simp only [normalField, of_apply]
  field_simp [Circle.coe_ne_zero]

end
end DFT.Lattice.Bridge.BoseLattice.Paired.Gauge
