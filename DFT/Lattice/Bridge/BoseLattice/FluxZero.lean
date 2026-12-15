/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.BoseLattice.FluxLattice

/-!
# Degenerate squeezed ground states carrying magnetic flux

## Main results

* `translated` constructs ground states with different amplitudes and
  identical external fields using the null directions of the critical form.
-/

namespace DFT.Lattice.Bridge.BoseLattice.Paired.Flux

open Matrix Matrix.Spectral Complex
open scoped InnerProductSpace ComplexConjugate ComplexOrder
noncomputable section

/-- Displacement in a zero mode, in the original site coordinates. -/
def direction (j : Fin 4) : Fin 4 → ℂ :=
  (3 : ℂ) • Pi.single j 1 - (1 / 3 : ℂ) • B.col j

lemma first : direction 0 0 = 3 := by simp [direction, B]

lemma size (i : Fin 4) : ∑ j, ‖direction j i‖ ^ 2 = 10 := by
  fin_cases i <;> norm_num [Fin.sum_univ_four, direction, B, Pi.single_apply, Complex.sq_norm,
    Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im]

lemma null (j : Fin 4) : field hop potential *ᵥ direction j = star (direction j) := by
  have hh : field hop potential = hop + (5 / 4 : ℂ) • 1 := by
    ext i j
    by_cases h : i = j <;> simp [h, field, potential]
  have hb : B *ᵥ B.col j = (9 : ℂ) • Pi.single j 1 := by
    rw [← mulVec_single_one, mulVec_mulVec, squared, smul_mulVec, one_mulVec]
  rw [hh, Matrix.add_mulVec, smul_mulVec, one_mulVec, hop, smul_mulVec,
    direction, mulVec_sub, mulVec_smul, mulVec_smul, mulVec_single_one, hb]
  funext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.star_apply,
    Complex.star_def, map_sub, map_mul, map_div₀, map_one, map_ofNat, col_apply, imaginary]
  have he : conj ((Pi.single j 1 : Fin 4 → ℂ) i) = (Pi.single j 1 : Fin 4 → ℂ) i := by
    by_cases h : i = j <;> simp [h]
  rw [he]
  ring

/-- Linear source shared by all translates of a target amplitude. -/
def driveAt (φ : Fin 4 → ℂ) := field hop potential *ᵥ φ - star φ

lemma same_source (φ : Fin 4 → ℂ) (j : Fin 4) (r : ℝ) :
    driveAt (φ + (r : ℂ) • direction j) = driveAt φ := by
  simp only [driveAt, mulVec_add, mulVec_smul, null, star_add, star_smul, Complex.star_def,
    Complex.conj_ofReal]
  abel

lemma critical (φ : Fin 4 → ℂ) :
    ∃ a : State (Fin 4), Ground (field hop potential) (-1) (driveAt φ) a ∧
      ∀ i, ⟪a.x, a.y i⟫_ℂ = φ i ∧ ‖a.y i‖ ^ 2 = ‖φ i‖ ^ 2 + 1 / 3 := by
  have ht (i : Fin 4) : 0 ≤ ratio i := by norm_num [ratio]
  have hl (i : Fin 4) : ratio i < 1 := by norm_num [ratio]
  obtain ⟨a, hn, ha⟩ := exists_vacuum ht hl φ
  refine ⟨a, ⟨hn, ?_⟩, fun i ↦ ?_⟩
  · intro b hb
    have hc : cost weight (mode ratio φ a) = 0 := by simp [cost, ha]
    have hh : cost weight (mode ratio φ a) ≤ cost weight (mode ratio φ b) := by
      rw [hc]
      exact (cost_sum _ _).nonneg fun _ ↦
        (Complex.nonneg_iff.mp (positive.dotProduct_mulVec_nonneg _)).1
    rw [expansion weight_hermitian hn, expansion weight_hermitian hb, source_formula,
      fixed_normal, fixed_pair, neg_mulVec, one_mulVec, ← sub_eq_add_neg] at hh
    exact le_of_add_le_add_right hh
  · have hh := vacuum_data ht hl ha hn i
    norm_num [ratio] at hh
    exact hh

/-- Four opposite pairs of translates with the same hopping, pair field and source. -/
theorem translated (φ : Fin 4 → ℂ) (r : ℝ) :
    ∃ X : Fin 4 × Bool → State (Fin 4),
      (∀ s, Ground (field hop potential) (-1) (driveAt φ) (X s)) ∧
      ∀ s i, let p := φ i + (if s.2 then (r : ℂ) else -(r : ℂ)) * direction s.1 i
             ⟪(X s).x, (X s).y i⟫_ℂ = p ∧ ‖(X s).y i‖ ^ 2 = ‖p‖ ^ 2 + 1 / 3 := by
  let c (s : Fin 4 × Bool) := if s.2 then r else -r
  choose X hg hx using fun s ↦ critical (φ + (c s : ℂ) • direction s.1)
  refine ⟨X, fun s ↦ ?_, fun s i ↦ ?_⟩
  · simpa only [same_source] using hg s
  · cases h : s.2 <;> simpa only [c, h, Bool.false_eq_true, ite_false, ite_true,
      Complex.ofReal_neg, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hx s i

end
end DFT.Lattice.Bridge.BoseLattice.Paired.Flux
