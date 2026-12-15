/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.BoseLattice.OnsiteInverse

/-!
# Exact stable range and field uniqueness with fixed uniform pairing

## Main results

* `onsite_range` characterizes all densities and proves uniqueness of
  both the site potential and the linear source for pair coefficient minus one.
-/

namespace DFT.Lattice.Bridge.BoseLattice.Paired

open QM.ManyBody.BoseMode Matrix
open scoped InnerProductSpace ComplexConjugate ComplexOrder
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open Matrix.Spectral

variable {T : Matrix ι ι ℝ} {H : Matrix ι ι ℂ}
  {φ η : ι → ℂ} {n u : ι → ℝ}

private lemma drive_solution {x : ℝ} (hx : 1 < x) (b : ℂ) :
    ∃ a : ℂ, x * a - conj a = b := by
  have hn : (x : ℂ) ^ 2 - 1 ≠ 0 := by
    exact_mod_cast (show x ^ 2 - 1 ≠ 0 by nlinarith)
  refine ⟨((x : ℂ) * b + conj b) / ((x : ℂ) ^ 2 - 1), ?_⟩
  rw [map_div₀, map_sub, map_pow, Complex.conj_ofReal, map_one, map_add, map_mul,
    Complex.conj_ofReal, starRingEnd_self_apply, ← mul_div_assoc, ← sub_div, div_eq_iff hn]
  ring

lemma solve_source (hT : T.IsSymm) (hs : ∀ x ∈ spectrum ℝ (complexify T), 1 < x)
    (η : ι → ℂ) : ∃ φ, complexify T *ᵥ φ - star φ = η := by
  obtain ⟨ρ, e, h⟩ := real_modes hT
  choose ψ he using fun i ↦ drive_solution (hs _ (ρ.in_spectrum h i)) ((ρ.Rᵀ *ᵥ η) i)
  have heq : diagonal (fun i ↦ (e i : ℂ)) *ᵥ ψ - star ψ = ρ.Rᵀ *ᵥ η := by
    funext i
    simpa [mulVec_diagonal, Complex.star_def] using he i
  exact ⟨ρ.R *ᵥ ψ, by rw [← source_rotate ρ _ h, heq, mulVec_mulVec, ρ.right, one_mulVec]⟩

lemma positive_site (hH : H.IsHermitian) (hs : ∀ x ∈ spectrum ℝ H, 1 < x) (i : ι) :
    0 < site (cfc squeezed H) i := by
  have hf : ContinuousOn (depletion 1) (scale '' spectrum ℝ H) := by
    rw [hH.spectrum_real_eq_range_eigenvalues]
    exact ((Set.finite_range _).image _).continuousOn _
  rw [show squeezed = depletion 1 ∘ scale from rfl,
    cfc_comp (depletion 1) scale H hH.isSelfAdjoint hf scale_continuous.continuousOn]
  exact site_pos ((stable_iff hH).mpr hs) zero_lt_one i

/-- Site potential and linear source for the uniform onsite reference. -/
def Uniform (T : Matrix ι ι ℝ) (n : ι → ℝ) (φ : ι → ℂ) (p : (ι → ℝ) × (ι → ℂ)) :=
  (∀ x ∈ spectrum ℝ (field (complexify T) p.1), 1 < x) ∧
  Fits (field (complexify T) p.1) (-1) p.2 n φ

lemma equations (hT : T.IsSymm) {p : (ι → ℝ) × (ι → ℂ)} (h : Uniform T n φ p) :
    site (cfc squeezed (field (complexify T) p.1)) = (fun i ↦ n i - ‖φ i‖ ^ 2) ∧
    p.2 = field (complexify T) p.1 *ᵥ φ - star φ := by
  have ht := hT.add (isSymm_diagonal p.1)
  have hs : ∀ x ∈ spectrum ℝ (complexify (T + diagonal p.1)), 1 < x := by
    rw [diagonal_real]
    exact h.1
  obtain ⟨ψ, he⟩ := solve_source ht hs p.2
  have hf := uniform_data ht hs ψ
  rw [he, diagonal_real] at hf
  obtain ⟨v, hv⟩ := h.2.1
  have ha (i : ι) := h.2.2.2 v hv i
  have hb (i : ι) := hf.2.2 v hv i
  have hh : ψ = φ := funext fun i ↦ (hb i).1.symm.trans (ha i).1
  subst ψ
  rw [diagonal_real] at he
  refine ⟨funext fun i ↦ ?_, he.symm⟩
  have hi := (ha i).2.symm.trans (hb i).2
  exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans hi.symm)

/-- Exact range and uniqueness in the stable class with the pair field fixed to minus one. -/
theorem onsite_range (hT : T.IsSymm) (n : ι → ℝ) (φ : ι → ℂ) :
    ((∃ p, Uniform T n φ p) ↔ ∀ i, ‖φ i‖ ^ 2 < n i) ∧
      (∀ p q, Uniform T n φ p → Uniform T n φ q → p = q) := by
  have ht := hermitian_real hT
  have hp (p) (h : Uniform T n φ p) (i : ι) : 0 < n i - ‖φ i‖ ^ 2 := by
    have hh := positive_site (hermitian ht p.1) h.1 i
    rwa [(equations hT h).1] at hh
  constructor
  · constructor
    · rintro ⟨p, h⟩ i
      exact sub_pos.mp (hp p h i)
    intro hn
    obtain ⟨u, hs, hf⟩ := onsite_inverse hT n φ hn
    exact ⟨(u, _), hs, hf⟩
  intro p q h k
  have hu := uniform_inverse ht (hp p h)
  obtain ⟨hd, hs⟩ := equations hT h
  obtain ⟨hd', hs'⟩ := equations hT k
  have he : p.1 = q.1 := hu.unique ⟨h.1, hd⟩ ⟨k.1, hd'⟩
  exact Prod.ext he (by rw [hs, hs', he])

end
end DFT.Lattice.Bridge.BoseLattice.Paired
