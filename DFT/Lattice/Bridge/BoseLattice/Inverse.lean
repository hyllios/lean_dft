/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.BoseLattice.Modes
import DFT.Lattice.Bridge.BoseLattice.Occupation

/-!
# Griffin data for a thermal ideal Bose lattice at fixed hopping

## Main results

* `thermal_inverse` characterizes representability and proves uniqueness of
  both the potential and the linear source in displaced normal coordinates.
-/

namespace DFT.Lattice.Bridge.BoseLattice

open Matrix Matrix.Spectral QM.ManyBody.BoseMode BoseMode
open scoped ComplexOrder
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T A : Matrix ι ι ℂ}
  {β ε : ℝ} {d : ι → ℝ}

/-- Fit by stable displaced modes. The source convention is
`-a†η - η†a`. The real potential includes the chemical potential. -/
def Thermal (T : Matrix ι ι ℂ) (β : ℝ) (n : ι → ℝ) (φ : ι → ℂ)
    (p : (ι → ℝ) × (ι → ℂ)) : Prop :=
  ∃ ha : (field T p.1).PosDef, p.2 = field T p.1 *ᵥ φ ∧
    ∀ i, HasSum (fun m ↦ probability β ha.isHermitian.eigenvalues m • φ i) (φ i) ∧
      HasSum (fun m ↦ probability β ha.isHermitian.eigenvalues m *
        siteNumber ha.isHermitian φ i m) (n i)

variable {n : ι → ℝ} {φ : ι → ℂ} {p : (ι → ℝ) × (ι → ℂ)}

theorem thermal_iff (hb : 0 < β) :
    Thermal T β n φ p ↔
      ((field T p.1).PosDef ∧ site (cfc (depletion β) (field T p.1)) =
        fun i ↦ n i - ‖φ i‖ ^ 2) ∧ p.2 = field T p.1 *ᵥ φ := by
  constructor
  · rintro ⟨ha, he, hs⟩
    refine ⟨⟨ha, ?_⟩, he⟩
    funext i
    have hu := (hs i).2.unique (thermal_data ha hb φ i).2
    exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans hu.symm)
  · rintro ⟨⟨ha, hd⟩, he⟩
    refine ⟨ha, he, fun i ↦ ?_⟩
    simpa [hd] using thermal_data ha hb φ i

lemma necessary (hb : 0 < β) (h : Thermal T β n φ p) (i : ι) :
    0 < n i - ‖φ i‖ ^ 2 := by
  obtain ⟨⟨ha, hd⟩, _⟩ := (thermal_iff hb).mp h
  simpa [hd] using site_pos ha hb i

/-- On any finite lattice at positive temperature a fit exists precisely for
strictly positive site depletions. Whenever it exists, the fit is unique. -/
theorem thermal_inverse (hT : T.IsHermitian) (hb : 0 < β) (n : ι → ℝ) (φ : ι → ℂ) :
    ((∃ p, Thermal T β n φ p) ↔ ∀ i, 0 < n i - ‖φ i‖ ^ 2) ∧
    (∀ p q, Thermal T β n φ p → Thermal T β n φ q → p = q) := by
  constructor
  · constructor
    · rintro ⟨p, hp⟩
      exact necessary hb hp
    · intro hd
      obtain ⟨v, hv, _⟩ := potential hT hb hd
      exact ⟨(v, field T v *ᵥ φ), (thermal_iff hb).mpr ⟨hv, rfl⟩⟩
  · intro p q hp hq
    have hu := potential hT hb (necessary hb hp)
    obtain ⟨hv, he⟩ := (thermal_iff hb).mp hp
    obtain ⟨hw, hf⟩ := (thermal_iff hb).mp hq
    have heq : p.1 = q.1 := hu.unique hv hw
    exact Prod.ext heq (by rw [he, hf, heq])

end

end DFT.Lattice.Bridge.BoseLattice
