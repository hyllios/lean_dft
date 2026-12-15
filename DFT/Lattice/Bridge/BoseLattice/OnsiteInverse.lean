/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.BoseLattice.Transport
import DFT.Lattice.Bridge.BoseLattice.RealModes
import DFT.Lattice.Bridge.BoseLattice.Fluctuations
import DFT.Lattice.Bridge.BoseLattice.UniformPair

/-!
# Uniform onsite pairing in the positive-depletion interior

## Main results

* `uniform_data` computes site observables on the full common domain.
* `onsite_inverse` realizes arbitrary strictly positive depletions at fixed real hopping.
-/

namespace DFT.Lattice.Bridge.BoseLattice.Paired

open QM.ManyBody.BoseMode Matrix
open scoped InnerProductSpace ComplexConjugate ComplexOrder
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open Matrix.Spectral

variable {T : Matrix ι ι ℝ} {H : Matrix ι ι ℂ} {e : ι → ℝ}

omit [DecidableEq ι] in
/-- The linear source after undoing the displacement. -/
lemma source_formula (K : Matrix ι ι ℂ) (t : ι → ℝ) (φ : ι → ℂ) :
    source K t φ = normal K t *ᵥ φ + pairing K t *ᵥ star φ := by
  funext i
  simp only [source, Pi.add_apply, mulVec, dotProduct, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [normal, pairing, bond, offset, of_apply, Pi.star_apply, Complex.star_def,
    map_sub, map_mul, Complex.conj_ofReal, starRingEnd_self_apply]
  ring

lemma diagonal_modes (he : ∀ i, 1 < e i) (φ : ι → ℂ) :
    ∃ t : ι → ℝ, (∀ i, 0 ≤ t i) ∧ (∀ i, t i < 1) ∧
      (∀ i, t i ^ 2 / (1 - t i ^ 2) = squeezed (e i)) ∧
      let D := diagonal (fun i ↦ (e i : ℂ))
      (∃ v, Ground D (-1) (D *ᵥ φ - star φ) v) ∧
      ∀ v, Ground D (-1) (D *ᵥ φ - star φ) v → ∀ i, mode t φ v i = 0 := by
  choose k t hk ht hl hn hp hd using fun i ↦ single_mode (he i)
  let K := diagonal fun i ↦ (k i : ℂ)
  have hK : K.PosDef := posDef_diagonal_iff.mpr fun j ↦ by exact_mod_cast hk j
  have ha : normal K t = diagonal (fun i ↦ (e i : ℂ)) := by
    ext i j
    by_cases h : i = j
    · subst j
      simp only [normal, K, of_apply, diagonal_apply_eq]
      rw [← hn i]
      push_cast
      ring
    · simp [normal, K, h, Ne.symm h]
  have hb : pairing K t = -1 := by
    ext i j
    by_cases h : i = j
    · subst j
      simp only [pairing, K, of_apply, diagonal_apply_eq, Matrix.neg_apply, one_apply_eq]
      have hh : (2 : ℂ) * k i * t i = 1 := by exact_mod_cast hp i
      linear_combination -hh
    · simp [pairing, K, h, Ne.symm h]
  refine ⟨t, fun i ↦ (ht i).le, hl, hd, ?_⟩
  have hh := ground_modes hK (fun i ↦ (ht i).le) hl φ
  rw [source_formula, ha, hb, neg_mulVec, one_mulVec, ← sub_eq_add_neg] at hh
  exact hh

lemma source_rotate (ρ : Rotation ι) (D : Matrix ι ι ℂ) (h : H * ρ.R = ρ.R * D)
    (φ : ι → ℂ) :
    ρ.R *ᵥ (D *ᵥ φ - star φ) = H *ᵥ (ρ.R *ᵥ φ) - star (ρ.R *ᵥ φ) := by
  rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, h]
  have he : ρ.Rᴴ = ρ.Rᵀ := by ext i j; exact ρ.real j i
  rw [Matrix.star_mulVec, he, vecMul_transpose]

theorem uniform_data (hT : T.IsSymm)
    (hs : ∀ x ∈ spectrum ℝ (complexify T), 1 < x) (φ : ι → ℂ) :
    Fits (complexify T) (-1) (complexify T *ᵥ φ - star φ)
      (fun i ↦ ‖φ i‖ ^ 2 + site (cfc squeezed (complexify T)) i) φ := by
  obtain ⟨ρ, e, h⟩ := real_modes hT
  let ψ := ρ.Rᵀ *ᵥ φ
  have he (j : ι) := hs _ (ρ.in_spectrum h j)
  obtain ⟨t, ht, hl, hd, ⟨v, hv⟩, hu⟩ := diagonal_modes he ψ
  let D := diagonal (fun i ↦ (e i : ℂ))
  let η := D *ᵥ ψ - star ψ
  have ha : ρ.R *ᵥ ψ = φ := by unfold ψ; rw [mulVec_mulVec, ρ.right, one_mulVec]
  have hb : ρ.R *ᵥ η = complexify T *ᵥ φ - star φ := by
    rw [source_rotate ρ D h ψ, ha]
  rw [← hb]
  refine ⟨⟨ρ.apply v, (ρ.ground_iff h v η).mpr hv⟩, ?_, ?_⟩
  · intro a b ga gb
    have ga' := ρ.back_ground h ga
    have gb' := ρ.back_ground h gb
    obtain ⟨c, hc, hphase⟩ := unique_vacuum (hu _ ga') ga'.1 (hu _ gb') gb'.1
    refine ⟨c, hc, ?_⟩
    simpa [Rotation.apply, Rotation.back] using congrArg ρ.U hphase
  · intro a ga i
    have ga' := ρ.back_ground h ga
    have hh := rotated_data ρ ht hl (hu _ ga') ga'.1 i
    rw [ρ.apply_back, ha] at hh
    simp_rw [hd] at hh
    rw [← ρ.spectral_site (hermitian_real hT) h squeezed i] at hh
    exact hh

/-- At fixed real symmetric hopping a single uniform onsite pair field suffices. -/
theorem onsite_inverse (hT : T.IsSymm) (n : ι → ℝ) (φ : ι → ℂ)
    (hn : ∀ i, ‖φ i‖ ^ 2 < n i) :
    ∃ u : ι → ℝ, (∀ x ∈ spectrum ℝ (field (complexify T) u), 1 < x) ∧
      Fits (field (complexify T) u) (-1) (field (complexify T) u *ᵥ φ - star φ) n φ := by
  obtain ⟨u, ⟨hs, he⟩, _⟩ := uniform_inverse (hermitian_real hT)
    (fun i ↦ sub_pos.mpr (hn i))
  refine ⟨u, hs, ?_⟩
  have hh := uniform_data (hT.add (isSymm_diagonal u)) (by rwa [diagonal_real]) φ
  rw [diagonal_real, he] at hh
  simpa using hh

end
end DFT.Lattice.Bridge.BoseLattice.Paired
