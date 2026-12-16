/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.HardCore.Variables

/-!
# Unique thermal fits and cooling of independent hard-core sites

The empty state and three independent site variations eliminate every
scalar direction. With no internal energy all fitted potentials then
scale exactly with temperature, including the two source quadratures.

## Main results

* `thermal_inverse` gives the exact existence and uniqueness criterion.
* `cooling` fixes the fields and Gibbs state at every positive temperature.
-/

namespace DFT.Lattice.Bridge.HardCore

noncomputable section
open Matrix QM.ManyBody QM.Finite DFT.Scope
open Complex (I)

variable {L : ℕ} {H : FockOp L} {hh : H.IsHermitian} {v w : Field L} {c : ℝ}

private lemma test (he : (scope H hh).pot v = (c : ℂ) • (1 : FockOp L))
    {m : Fin L → ℝ} {Φ : Fin L → ℂ} (h : ∀ i, Allowed (m i) (Φ i)) :
    target m Φ ⬝ᵥ v = c := by
  obtain ⟨ρ,hρ,hd⟩ := domain.mpr h
  rw [← (density_iff hh hρ m Φ).mpr hd, ← trv_pot, he]
  change ((ρ * ((c : ℂ) • 1)).trace).re = _
  rw [Matrix.mul_smul, Matrix.mul_one, trace_smul, hρ.2]
  simp

private lemma single_test (he : (scope H hh).pot v = (c : ℂ) • (1 : FockOp L))
    (i : Fin L) {r : ℝ} {z : ℂ} (h : Allowed r z) :
    r * v (i,0) + z.re * v (i,1) + z.im * v (i,2) = c := by
  have ha (j : Fin L) : Allowed ((Pi.single i r : Fin L → ℝ) j)
      ((Pi.single i z : Fin L → ℂ) j) := by
    by_cases hj : j = i
    · simpa [hj] using h
    · simp [hj, Allowed]
  have ht := test he ha
  rw [dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single i] at ht
  · simpa [target, Fin.sum_univ_three] using ht
  · intro j _ hj
    simp [target, Fin.sum_univ_three, hj]
  · simp

theorem scalar (he : (scope H hh).pot v = (c : ℂ) • (1 : FockOp L)) : v = 0 := by
  have hz : c = 0 := by
    have ht := test (m := 0) (Φ := 0) he (by intro i; simp [Allowed])
    simpa [target, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three] using ht.symm
  subst c
  funext ⟨i,k⟩
  have hn := single_test he i (r := 1) (z := 0) (by simp [Allowed])
  have hr := single_test he i (r := 1/2) (z := 1/2) (by norm_num [Allowed])
  have hi := single_test he i (r := 1/2) (z := I/2) (by norm_num [Allowed])
  norm_num at hn hr hi
  fin_cases k <;> norm_num <;> linarith

theorem unique {β : ℝ} (hb : 0 < β)
    (h : (scope H hh).thermal β v = (scope H hh).thermal β w) : v = w := by
  obtain ⟨c,hc⟩ := (scope H hh).thermal_unique hb h
  apply sub_eq_zero.mp
  apply scalar (H := H) (hh := hh) (c := c)
  rw [pot_sub, ← hc, ham, ham, add_sub_add_left_eq_sub]

theorem thermal_inverse (hh : H.IsHermitian) {β : ℝ} (hb : 0 < β)
    (m : Fin L → ℝ) (Φ : Fin L → ℂ) :
    (∃! v, (scope H hh).thermal β v = target m Φ) ↔
      ∀ i, ‖Φ i‖ ^ 2 < m i * (1 - m i) := by
  rw [← thermal_range hh hb]
  exact ⟨fun h => h.exists, fun ⟨v,hv⟩ =>
    ⟨v,hv,fun _ hw => unique hb (hw.trans hv.symm)⟩⟩

def independent (L : ℕ) := scope (0 : FockOp L) (by simp [IsHermitian])

theorem cooling {m : Fin L → ℝ} {Φ : Fin L → ℂ}
    (h : ∀ i, ‖Φ i‖ ^ 2 < m i * (1 - m i)) :
    ∃ v, ∀ β : ℝ, 0 < β →
      gibbs ((independent L).ham (β⁻¹ • v)) β = gibbs ((independent L).ham v) 1 ∧
      ∀ w, (independent L).thermal β w = target m Φ ↔ w = β⁻¹ • v := by
  have hx : target m Φ ∈ intrinsicInterior ℝ (independent L).Be := by
    rw [← Scope.thermal_range _ zero_lt_one]
    exact (thermal_range _ zero_lt_one m Φ).mpr h
  obtain ⟨v,hv⟩ := (independent L).thermal_scaling rfl hx
  refine ⟨v,fun β hb => ⟨(hv β hb).1,fun w => ?_⟩⟩
  exact ⟨fun hw => unique hb (hw.trans (hv β hb).2.1.symm),fun hw => hw.symm ▸ (hv β hb).2.1⟩

end

end DFT.Lattice.Bridge.HardCore
