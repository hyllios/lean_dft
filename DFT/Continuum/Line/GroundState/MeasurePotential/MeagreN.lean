/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import DFT.Continuum.Line.GroundState.MeasurePotential.Holder

/-!
# Interacting `v`-representable densities in measure potentials are meagre

For `N` interacting bosons or fermions (continuous `w`) in measure potentials, the ground-state
densities form a meagre subset of the `N`-representable densities (**`vrepMeasN_meagre`**); the
complement is residual, hence dense (**`vrepMeasN_nonrep_dense`**).

The densities are `5/8`-Hölder (`rhoHat_holder`), so their second differences are at most
`L h^{5/8}`. The sets `BsetH L` of such densities are closed with empty interior in `SN n`
(**`exists_not_BsetH`**, from `exists_not_D2Set`, since `L h^{5/8} = o(√h)`). (General `H¹`
densities are only `1/2`-Hölder.)
-/

open DFT.Continuum.General

open QM.Finite QM.Spin

namespace DFT.Continuum.Line.GroundState

open MeasureTheory Set SturmLiouville Real Filter Topology

/-- Second differences of `ρ_f` at most `L h^{5/8}` for `h ≤ 1`. -/
noncomputable abbrev BsetH (L : ℝ) : Set L2I := D2Set (fun h => L * h ^ (5 / 8 : ℝ)) 1

lemma isClosed_BsetH (L : ℝ) : IsClosed (BsetH L) := isClosed_D2Set _ _

variable {n : ℕ}

/-- **`BsetH L` has empty interior in `SN n`**: `L h^{5/8} = o(√h)`. -/
theorem exists_not_BsetH {L : ℝ} (_hL : 0 ≤ L) {x : L2I} (hx : x ∈ SN n)
    (hxB : x ∈ BsetH L) {ε : ℝ} (hε : 0 < ε) : ∃ y ∈ SN n, ‖y - x‖ < ε ∧ y ∉ BsetH L :=
  exists_not_D2Set one_pos (tendsto_mul_rpow_div_sqrt (by norm_num)) hx hxB hε

/-! ### Meagreness -/

/-- `BsetH L` in `SN n`. -/
noncomputable def BsetHS (n : ℕ) (L : ℝ) : Set (SN n) := Subtype.val ⁻¹' BsetH L

lemma isNowhereDense_BsetHS {L : ℝ} (_hL : 0 ≤ L) : IsNowhereDense (BsetHS n L) :=
  isNowhereDense_D2Set one_pos (tendsto_mul_rpow_div_sqrt (by norm_num))

/-- A `5/8`-Hölder density has second differences `O(h^{5/8})`. -/
lemma mem_BsetH_of_holder {x : L2I} {ρ : C01} (hx : ∀ t : Icc (0 : ℝ) 1, prim x t ^ 2 = ρ t)
    {C : ℝ} (hC : ∀ t t' : Icc (0 : ℝ) 1, |ρ t' - ρ t| ≤ C * |(t' : ℝ) - t| ^ (5 / 8 : ℝ)) :
    x ∈ BsetH (2 * C) := by
  intro t h h0 _ h1 h2
  have m1 : t + h ∈ Icc (0 : ℝ) 1 := ⟨by linarith, h2⟩
  have m2 : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have m3 : t - h ∈ Icc (0 : ℝ) 1 := ⟨h1, by linarith⟩
  have a1 := hC ⟨t, m2⟩ ⟨t + h, m1⟩
  have a2 := hC ⟨t - h, m3⟩ ⟨t, m2⟩
  simp only [show t + h - t = h by ring, show t - (t - h) = h by ring, abs_of_nonneg h0] at a1 a2
  simp only [D2]
  rw [hx ⟨t + h, m1⟩, hx ⟨t, m2⟩, hx ⟨t - h, m3⟩]
  calc |ρ ⟨t + h, m1⟩ - 2 * ρ ⟨t, m2⟩ + ρ ⟨t - h, m3⟩|
      = |(ρ ⟨t + h, m1⟩ - ρ ⟨t, m2⟩) - (ρ ⟨t, m2⟩ - ρ ⟨t - h, m3⟩)| := by ring_nf
    _ ≤ |ρ ⟨t + h, m1⟩ - ρ ⟨t, m2⟩| + |ρ ⟨t, m2⟩ - ρ ⟨t - h, m3⟩| := abs_sub _ _
    _ ≤ 2 * C * h ^ (5 / 8 : ℝ) := by linarith

variable {τ : Stat} {w : Cfg n → ℝ}

/-- **Interacting measure-`v`-representable densities are meagre**: for `N` interacting bosons or
fermions (continuous `w`), the ground-state densities of measure potentials form a meagre subset of
the `N`-representable densities. -/
theorem vrepMeasN_meagre (hw : Continuous w) :
    IsMeagre {x : SN n | ∃ ρ : C01, VRepMeasN τ n w ρ ∧
      ∀ t : Icc (0 : ℝ) 1, prim (x : L2I) t ^ 2 = ρ t} :=
  (isMeagre_iUnion fun L : ℕ =>
    (isNowhereDense_BsetHS (n := n) (Nat.cast_nonneg L)).isMeagre).mono fun x hx => by
    obtain ⟨ρ, ⟨μp, μm, _, _, Φ, hΦ, rfl⟩, hx⟩ := hx
    obtain ⟨C, -, hC⟩ := rhoHat_holder hw hΦ
    obtain ⟨L, hL⟩ := exists_nat_ge (2 * C)
    refine mem_iUnion.2 ⟨L, fun t h h0 h1 h2 h3 => ?_⟩
    refine (mem_BsetH_of_holder hx hC t h h0 h1 h2 h3).trans ?_
    exact mul_le_mul_of_nonneg_right hL (Real.rpow_nonneg h0 _)

/-- **Most densities are not ground-state densities of any measure potential**, for interacting
bosons or fermions: the complement is residual, hence dense. -/
theorem vrepMeasN_nonrep_dense (hw : Continuous w) :
    Dense {x : SN n | ¬ ∃ ρ : C01, VRepMeasN τ n w ρ ∧
      ∀ t : Icc (0 : ℝ) 1, prim (x : L2I) t ^ 2 = ρ t} := by
  have : CompleteSpace (SN n) := (isClosed_SN n).completeSpace_coe
  exact dense_of_mem_residual (vrepMeasN_meagre (τ := τ) hw)

end DFT.Continuum.Line.GroundState
