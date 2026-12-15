/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.BoseLattice.Ground
import DFT.Lattice.Bridge.BoseLattice.Kernel

/-!
# Normal ordering of the positive form

## Main results

* `expansion` identifies the potential, symmetric pair field and source
  in the original site operators, including the additive energy constant.
-/

namespace DFT.Lattice.Bridge.BoseLattice.Paired

open QM.ManyBody.BoseMode
open scoped InnerProductSpace ComplexConjugate ComplexOrder
noncomputable section

variable {ι : Type*} [DecidableEq ι] {v : State ι} {t : ι → ℝ} {φ : ι → ℂ}
  {K T : Matrix ι ι ℂ}

/-- Symmetric creation coefficient in the half-sum convention. -/
def pairing (K : Matrix ι ι ℂ) (t : ι → ℝ) : Matrix ι ι ℂ :=
  Matrix.of fun i j ↦ -(K i j * t j + K j i * t i)

omit [DecidableEq ι] in
lemma symmetric (K : Matrix ι ι ℂ) (t : ι → ℝ) : (pairing K t).IsSymm := by
  ext i j
  simp [pairing, add_comm]

/-- Contribution to the linear source from a single bond. -/
def bond (K : Matrix ι ι ℂ) (t : ι → ℝ) (φ : ι → ℂ) (i j : ι) :=
  K i j * offset t φ j - (t i : ℂ) * K j i * conj (offset t φ j)

/-- Constant contributed by displacement and normal ordering on each bond. -/
def shiftTerm (K : Matrix ι ι ℂ) (t : ι → ℝ) (φ : ι → ℂ) (i j : ι) :=
  K i j * (conj (offset t φ i) * offset t φ j +
    (t i : ℂ) * t j * (if i = j then 1 else 0))

/-- The non-number-conserving part of the energy, before adding its conjugate. -/
def creation (K : Matrix ι ι ℂ) (t : ι → ℝ) (φ : ι → ℂ) (v : State ι) (i j : ι) :=
  pairing K t i j / 2 * ⟪v.y i, v.z j⟫_ℂ - bond K t φ i j * ⟪v.y i, v.x⟫_ℂ

def term (K : Matrix ι ι ℂ) (t : ι → ℝ) (φ : ι → ℂ) (v : State ι) (i j : ι) :=
  normal K t i j * ⟪v.y i, v.y j⟫_ℂ + shiftTerm K t φ i j +
    creation K t φ v i j + conj (creation K t φ v i j)

private lemma one_order (hn : ‖v.x‖ = 1) (t : ι → ℝ) (φ : ι → ℂ) (i j : ι) :
    ⟪mode t φ v i, mode t φ v j⟫_ℂ =
    ⟪v.y i, v.y j⟫_ℂ - (t j : ℂ) * ⟪v.y i, v.z j⟫_ℂ -
      offset t φ j * ⟪v.y i, v.x⟫_ℂ -
      (t i : ℂ) * (conj ⟪v.y j, v.z i⟫_ℂ -
        (t j : ℂ) * (⟪v.y j, v.y i⟫_ℂ + if i = j then 1 else 0) -
        offset t φ j * conj ⟪v.y i, v.x⟫_ℂ) -
      conj (offset t φ i) * (conj ⟪v.y j, v.x⟫_ℂ -
        (t j : ℂ) * ⟪v.y j, v.x⟫_ℂ - offset t φ j) := by
  have hx : ⟪v.x, v.x⟫_ℂ = 1 := by simp [hn]
  have hz : ⟪v.x, v.z j⟫_ℂ = ⟪v.y j, v.x⟫_ℂ := by
    rw [← inner_conj_symm v.x (v.z j), v.adjoint, inner_conj_symm]
  simp only [mode, inner_sub_left, inner_smul_left, inner_sub_right, inner_smul_right,
    Complex.conj_ofReal, inner_conj_symm, v.normal, hz, hx, v.adjoint, mul_one]
  ring

private lemma two_orders (hk : K.IsHermitian) (hn : ‖v.x‖ = 1)
    (t : ι → ℝ) (φ : ι → ℂ) (i j : ι) :
    K i j * ⟪mode t φ v i, mode t φ v j⟫_ℂ + K j i * ⟪mode t φ v j, mode t φ v i⟫_ℂ =
      term K t φ v i j + term K t φ v j i := by
  rw [one_order hn, one_order hn]
  simp only [term, creation, normal, pairing, Matrix.of_apply, bond, shiftTerm, map_sub,
    map_mul, map_div₀, map_ofNat, map_neg, map_add, starRingEnd_self_apply,
    Complex.conj_ofReal, show conj (K i j) = K j i from hk.apply j i,
    show conj (K j i) = K i j from hk.apply i j, v.pair j i]
  ring

variable [Fintype ι]

/-- Linear source in the convention with a minus sign in the Hamiltonian. -/
def source (K : Matrix ι ι ℂ) (t : ι → ℝ) (φ : ι → ℂ) (i : ι) :=
  ∑ j, bond K t φ i j

/-- Pair creation minus linear driving. -/
def drive (Δ : Matrix ι ι ℂ) (η : ι → ℂ) (v : State ι) :=
  (∑ i, ∑ j, Δ i j / 2 * ⟪v.y i, v.z j⟫_ℂ) - ∑ i, η i * ⟪v.y i, v.x⟫_ℂ

/-- Original site energy form with the scalar potential included in the normal matrix. -/
def energy (H Δ : Matrix ι ι ℂ) (η : ι → ℂ) (v : State ι) : ℝ :=
  ((∑ i, ∑ j, H i j * ⟪v.y i, v.y j⟫_ℂ) + drive Δ η v + conj (drive Δ η v)).re

/-- State-independent difference between the two energy conventions. -/
def constant (K : Matrix ι ι ℂ) (t : ι → ℝ) (φ : ι → ℂ) :=
  (∑ i, ∑ j, shiftTerm K t φ i j).re

omit [DecidableEq ι] in
private lemma symmetrize {a b : ι → ι → ℂ} (h : ∀ i j, a i j + a j i = b i j + b j i) :
    ∑ i, ∑ j, a i j = ∑ i, ∑ j, b i j := by
  have he := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ ↦
    Finset.sum_congr (s₁ := Finset.univ) rfl fun j _ ↦ h i j
  simp only [Finset.sum_add_distrib] at he
  rw [Finset.sum_comm (f := fun i j ↦ a j i), Finset.sum_comm (f := fun i j ↦ b j i),
    ← two_mul, ← two_mul] at he
  exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) he

/-- The factorized form and the original quadratic Hamiltonian agree up to a constant
on every unit vector in the common domain. -/
theorem expansion (hk : K.IsHermitian) (hn : ‖v.x‖ = 1) (t : ι → ℝ) (φ : ι → ℂ) :
    cost K (mode t φ v) =
      energy (normal K t) (pairing K t) (source K t φ) v + constant K t φ := by
  have hc : ∑ i, ∑ j, creation K t φ v i j = drive (pairing K t) (source K t φ) v := by
    simp only [creation, drive, source, Finset.sum_mul, Finset.sum_sub_distrib]
  unfold cost
  rw [symmetrize (a := fun i j ↦ K i j * ⟪mode t φ v i, mode t φ v j⟫_ℂ)
    (b := term K t φ v) (two_orders hk hn t φ)]
  simp only [term, Finset.sum_add_distrib, ← map_sum, hc, energy, constant, Complex.add_re]
  ring

end
end DFT.Lattice.Bridge.BoseLattice.Paired
