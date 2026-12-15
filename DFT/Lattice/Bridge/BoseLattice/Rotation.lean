/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.BoseLattice.Coherent

/-!
# Lifting an orthogonal matrix to the full occupation space

## Main results

* `lift_exists` implements a real orthogonal matrix on coherent vectors.
* `Rotation.apply` transports both ladders on their common domain.
-/

namespace DFT.Lattice.Bridge.BoseLattice.Paired

open QM.ManyBody.BoseMode Matrix
open scoped InnerProductSpace ComplexConjugate ComplexOrder
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A real orthogonal change of modes and its implementation on all occupations. -/
structure Rotation (ι : Type*) [Fintype ι] [DecidableEq ι] where
  R : Matrix ι ι ℂ
  real : ∀ i j, conj (R i j) = R i j
  left : Rᵀ * R = 1
  right : R * Rᵀ = 1
  U : Space ι ≃ₗᵢ[ℂ] Space ι
  action : ∀ w, U (packet w) = packet (R *ᵥ w)

/-- Isometry on a total family, extended by continuity. -/
theorem lift_exists (R : Matrix ι ι ℂ) (hr : ∀ i j, conj (R i j) = R i j)
    (hl : Rᵀ * R = 1) (hh : R * Rᵀ = 1) : ∃ ρ : Rotation ι, ρ.R = R := by
  have he : Rᴴ = Rᵀ := by ext i j; exact hr j i
  have hg (z w : ι → ℂ) :
      ⟪packet z, packet w⟫_ℂ = ⟪packet (R *ᵥ z), packet (R *ᵥ w)⟫_ℂ := by
    rw [packet_inner, packet_inner, Matrix.star_mulVec, he, ← dotProduct_mulVec,
      mulVec_mulVec, hl, one_mulVec]
  have ht : Set.range (fun w ↦ packet (R *ᵥ w)) = Set.range (packet (ι := ι)) := by
    ext x
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨_, rfl⟩
    · rintro ⟨w, rfl⟩
      exact ⟨Rᵀ *ᵥ w, by dsimp; rw [mulVec_mulVec, hh, one_mulVec]⟩
  obtain ⟨U, hu⟩ := Matrix.exists_unitary_of_total_gram _ _ hg packet_total
    (by rw [ht]; exact packet_total)
  exact ⟨⟨R, hr, hl, hh, U, hu⟩, rfl⟩

namespace Rotation

variable (ρ : Rotation ι)

/-- Reverse rotation on both the single-particle and many-body spaces. -/
def back : Rotation ι where
  R := ρ.Rᵀ
  real i j := ρ.real j i
  left := by rw [transpose_transpose, ρ.right]
  right := by rw [transpose_transpose, ρ.left]
  U := ρ.U.symm
  action w := by
    apply ρ.U.injective
    rw [ρ.U.apply_symm_apply, ρ.action, mulVec_mulVec, ρ.right, one_mulVec]

/-- Rotate a family of ladder images. -/
def mix (v : ι → Space ι) (i : ι) : Space ι := ∑ j, ρ.R i j • ρ.U (v j)

lemma row (i j : ι) : ∑ k, ρ.R i k * ρ.R j k = if i = j then 1 else 0 := by
  simpa [Matrix.mul_apply, Matrix.one_apply] using
    congrArg (fun A : Matrix ι ι ℂ ↦ A i j) ρ.right

lemma undo (v : ι → Space ι) (i : ι) : ρ.mix (ρ.back.mix v) i = v i := by
  simp only [mix, back, map_sum, map_smul, LinearIsometryEquiv.apply_symm_apply,
    transpose_apply, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, ρ.row]
  simp

lemma raises {x : Space ι} {z : ι → Space ι} (h : ∀ i, Raised i x (z i)) (i : ι) :
    Raised i (ρ.U x) (ρ.mix z i) := by
  apply (raised_iff _ _ _).mpr
  intro w
  have hw : w = ρ.R *ᵥ ρ.Rᵀ *ᵥ w := by rw [mulVec_mulVec, ρ.right, one_mulVec]
  generalize he : ρ.Rᵀ *ᵥ w = u at hw
  rw [hw, ← ρ.action, LinearIsometryEquiv.inner_map_map, mix, sum_inner]
  simp only [inner_smul_left, LinearIsometryEquiv.inner_map_map, ρ.real,
    fun j ↦ (raised_iff _ _ _).mp (h j) u, mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

omit [Fintype ι] in
private lemma adjoint (v : State ι) (i : ι) {x z : Space ι} (h : Raised i x z) :
    ⟪z, v.x⟫_ℂ = ⟪x, v.y i⟫_ℂ := by
  have hi : Function.Injective (inc i) := fun _ _ he ↦ add_right_cancel he
  apply (lp.hasSum_inner (𝕜 := ℂ) z v.x).unique
  apply (hi.hasSum_iff fun m hm ↦ ?_).mp
  · refine (lp.hasSum_inner (𝕜 := ℂ) x (v.y i)).congr_fun fun m ↦ ?_
    simp only [Function.comp_apply, h.1, v.down, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
    ring
  · have he : m i = 0 := by_contra fun hn ↦ hm (predecessor i m hn)
    simp [h.2 m he]

private def basis (m : ι → ℕ) : Space ι := lp.single 2 m 1

omit [DecidableEq ι] in
private lemma basis_inner (m : ι → ℕ) (x : Space ι) : ⟪basis m, x⟫_ℂ = x m := by
  simp [basis, lp.inner_single_left, RCLike.inner_apply]

private lemma basis_up (m : ι → ℕ) (i : ι) :
    Raised i (basis m) ((Real.sqrt (m i + 1 : ℝ) : ℂ) • basis (inc i m)) := by
  apply (raised_iff _ _ _).mpr
  intro w
  rw [inner_smul_left, basis_inner, basis_inner, Complex.conj_ofReal, packet_inc]

lemma lowers (v : State ι) (i : ι) (m : ι → ℕ) :
    ρ.mix v.y i m = (Real.sqrt (m i + 1 : ℝ) : ℂ) * ρ.U v.x (inc i m) := by
  let z (j : ι) := (Real.sqrt (m j + 1 : ℝ) : ℂ) • basis (inc j m)
  have he (j : ι) : ⟪ρ.back.mix z j, v.x⟫_ℂ = ⟪ρ.U.symm (basis m), v.y j⟫_ℂ :=
    adjoint v j (ρ.back.raises (z := z) (basis_up m) j)
  have hh (j : ι) : ⟪ρ.U (ρ.back.mix z j), ρ.U v.x⟫_ℂ = ⟪basis m, ρ.U (v.y j)⟫_ℂ := by
    rw [LinearIsometryEquiv.inner_map_map, he, LinearIsometryEquiv.inner_map_eq_flip,
      LinearIsometryEquiv.symm_symm]
  have hw : ⟪ρ.mix (ρ.back.mix z) i, ρ.U v.x⟫_ℂ = ⟪basis m, ρ.mix v.y i⟫_ℂ := by
    simp only [mix, sum_inner, inner_sum, inner_smul_left, inner_smul_right, ρ.real]
    exact Finset.sum_congr rfl fun j _ ↦ congrArg (_ * ·) (hh j)
  rw [undo, basis_inner] at hw
  simpa only [z, inner_smul_left, Complex.conj_ofReal, basis_inner] using hw.symm

/-- Full common form domain, transported along with both first ladder actions. -/
def apply (v : State ι) : State ι where
  x := ρ.U v.x
  y := ρ.mix v.y
  z := ρ.mix v.z
  down := ρ.lowers v
  up i := (ρ.raises (z := v.z) (fun j ↦ ⟨v.up j, v.empty j⟩) i).1
  empty i := (ρ.raises (z := v.z) (fun j ↦ ⟨v.up j, v.empty j⟩) i).2

lemma apply_back (v : State ι) : ρ.apply (ρ.back.apply v) = v := by
  have hu (u : ι → Space ι) : ρ.mix (ρ.back.mix u) = u := funext (ρ.undo u)
  unfold apply
  simp only [hu]
  exact (by cases v; simp [back])

end Rotation

end
end DFT.Lattice.Bridge.BoseLattice.Paired
