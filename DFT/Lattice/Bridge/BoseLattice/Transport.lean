/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.BoseLattice.Rotation
import DFT.Lattice.Bridge.BoseLattice.Pairing

/-!
# Transport of the quadratic form and its minimizers

## Main results

* `Rotation.energy_eq` gives the energy in rotated coordinates.
* `Rotation.ground_iff` transports global minimality with the common domain.
-/

namespace DFT.Lattice.Bridge.BoseLattice.Paired

open QM.ManyBody.BoseMode Matrix
open scoped InnerProductSpace ComplexConjugate ComplexOrder
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace Rotation

variable (ρ : Rotation ι) {H D : Matrix ι ι ℂ}

private def act (A : Matrix ι ι ℂ) (v : ι → Space ι) (i : ι) :=
  ∑ j, A i j • v j

omit [DecidableEq ι] in
private lemma compose (A B : Matrix ι ι ℂ) (v : ι → Space ι) :
    act A (act B v) = act (A * B) v := by
  funext i
  simp only [act, Matrix.mul_apply, Finset.smul_sum, smul_smul, Finset.sum_smul]
  rw [Finset.sum_comm]

private lemma intertwine (h : H * ρ.R = ρ.R * D) (v : ι → Space ι) :
    act H (ρ.mix v) = ρ.mix (act D v) := by
  change act H (act ρ.R (fun j ↦ ρ.U (v j))) = _
  rw [compose, h, ← compose]
  funext i
  simp [mix, act, map_sum]

lemma total_inner (u v : ι → Space ι) :
    ∑ i, ⟪ρ.mix u i, ρ.mix v i⟫_ℂ = ∑ i, ⟪u i, v i⟫_ℂ := by
  have he (j : ι) : ρ.U (v j) = ∑ i, ρ.R i j • ρ.mix v i := by
    have hu := ρ.back.undo v j
    have hh : ρ.back.back = ρ := by cases ρ; rfl
    rw [hh] at hu
    simpa [mix, back, map_sum] using congrArg ρ.U hu.symm
  calc
    _ = ∑ i, ∑ j, ⟪ρ.U (u j), ρ.R i j • ρ.mix v i⟫_ℂ := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mix, sum_inner]
      simp only [inner_smul_left, inner_smul_right, ρ.real, mix]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← inner_sum, ← he, LinearIsometryEquiv.inner_map_map]

lemma quadratic (h : H * ρ.R = ρ.R * D) (u v : ι → Space ι) :
    ∑ i, ∑ j, H i j * ⟪ρ.mix u i, ρ.mix v j⟫_ℂ =
    ∑ i, ∑ j, D i j * ⟪u i, v j⟫_ℂ := by
  have he := ρ.total_inner u (act D v)
  rw [← ρ.intertwine h] at he
  simpa only [act, inner_sum, inner_smul_right] using he

lemma linear (v : State ι) (η : ι → ℂ) :
    ∑ i, (ρ.R *ᵥ η) i * ⟪ρ.mix v.y i, ρ.U v.x⟫_ℂ =
      ∑ i, η i * ⟪v.y i, v.x⟫_ℂ := by
  have he (i : ι) : ρ.mix (fun j ↦ η j • v.x) i = (ρ.R *ᵥ η) i • ρ.U v.x := by
    simp [mix, map_smul, smul_smul, mulVec, dotProduct, Finset.sum_smul]
  simpa only [he, inner_smul_right] using ρ.total_inner v.y (fun j ↦ η j • v.x)

theorem energy_eq (h : H * ρ.R = ρ.R * D) (v : State ι) (η : ι → ℂ) :
    energy H (-1) (ρ.R *ᵥ η) (ρ.apply v) = energy D (-1) η v := by
  have he (u : State ι) (a : ι → ℂ) :
      drive (-1) a u = (∑ i, ⟪u.y i, u.z i⟫_ℂ) * (-(1 : ℂ) / 2) -
        ∑ i, a i * ⟪u.y i, u.x⟫_ℂ := by
    unfold drive
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp [mul_comm]
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  simp only [energy, he, apply, ρ.quadratic h, ρ.total_inner, ρ.linear]

theorem ground_iff (h : H * ρ.R = ρ.R * D) (v : State ι) (η : ι → ℂ) :
    Ground H (-1) (ρ.R *ᵥ η) (ρ.apply v) ↔ Ground D (-1) η v := by
  have hn (w : State ι) : ‖(ρ.apply w).x‖ = ‖w.x‖ := ρ.U.norm_map _
  unfold Ground
  rw [hn, ρ.energy_eq h]
  constructor
  · rintro ⟨hv, hg⟩
    refine ⟨hv, fun w hw ↦ ?_⟩
    rw [← ρ.energy_eq h w]
    exact hg _ ((hn w).trans hw)
  · rintro ⟨hv, hg⟩
    refine ⟨hv, fun w hw ↦ ?_⟩
    have hh := hg (ρ.back.apply w) (by simpa [apply, back] using hw)
    rwa [← ρ.energy_eq h (ρ.back.apply w), ρ.apply_back] at hh

/-- Recover a state in the original coordinates and its minimality. -/
lemma back_ground (h : H * ρ.R = ρ.R * D) {w : State ι} {η : ι → ℂ}
    (hw : Ground H (-1) (ρ.R *ᵥ η) w) : Ground D (-1) η (ρ.back.apply w) := by
  apply (ρ.ground_iff h _ η).mp
  rwa [ρ.apply_back]

end Rotation

end
end DFT.Lattice.Bridge.BoseLattice.Paired
