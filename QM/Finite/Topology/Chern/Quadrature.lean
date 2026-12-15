/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Finite.Topology.Chern.Plaquette

/-!
# Tiling the Brillouin torus by uniform plaquettes
-/

open Filter Set Matrix
open scoped Real Topology ComplexConjugate Matrix.Norms.Elementwise

namespace QM.Finite.Chern
noncomputable section

variable {ι : Type*} [Fintype ι]

/-- Square torus grid, with addition modulo the mesh count along each axis. -/
abbrev Grid (n : ℕ) := Fin n × Fin n

def mesh (n : ℕ) : ℝ := (n : ℝ)⁻¹

def coord {n : ℕ} (i : Fin n) : ℝ := (i.val : ℝ) * mesh n

def base {n : ℕ} (k : Grid n) : Plane := (coord k.1, coord k.2)

/-- Total Berry flux through a fundamental cell. -/
def totalFlux (P : Plane → Orb ι) :=
  ∫ s : ℝ in 0..1, ∫ t : ℝ in 0..1, curvature P (s, t)

/-- Continuum Chern integral, before proving its integrality. -/
def continuum (P : Plane → Orb ι) := totalFlux P / (2 * π)

variable {P : Plane → Orb ι} {n : ℕ} [NeZero n]

theorem mesh_pos (n : ℕ) [NeZero n] : 0 < mesh n := by
  have := NeZero.pos n
  unfold mesh
  positivity

theorem base_mem (k : Grid n) : base k ∈ cell := by
  have := NeZero.pos n
  have he (i : Fin n) : coord i ∈ Icc (0 : ℝ) 1 := by
    unfold coord mesh
    rw [← div_eq_mul_inv]
    exact ⟨by positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast i.isLt.le)⟩
  exact ⟨he _, he _⟩

private theorem tile (n : ℕ) [NeZero n] {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ x : ℝ in 0..1, f x) =
    ∑ i : Fin n, mesh n * ∫ t : ℝ in 0..1, f (coord i + mesh n * t) := by
  have := NeZero.pos n
  let a := fun k : ℕ => (k : ℝ) * mesh n
  have hs := intervalIntegral.sum_integral_adjacent_intervals
    (μ := MeasureTheory.volume) (a := a) (n := n) (fun _ _ => hf.intervalIntegrable _ _)
  rw [show a 0 = 0 by simp [a], show a n = 1 by
    exact mul_inv_cancel₀ (by positivity : (n : ℝ) ≠ 0)] at hs
  rw [← hs, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_comp_add_mul f (mesh_pos n).ne', smul_eq_mul,
    mul_inv_cancel_left₀ (mesh_pos n).ne', mul_zero, add_zero, mul_one]
  simp [a, coord, add_mul]

theorem Band.sum_flux (hp : Band P) (n : ℕ) [NeZero n] :
    ∑ k : Grid n, flux P (base k) (mesh n) = totalFlux P := by
  have hc := hp.curvature_cont
  have hi : Continuous (fun x => ∫ y : ℝ in 0..1, curvature P (x, y)) := by fun_prop
  rw [totalFlux, tile n hi, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he (s : ℝ) := tile n (f := fun y => curvature P (coord i + mesh n * s, y))
    (by fun_prop)
  simp_rw [he]
  rw [intervalIntegral.integral_finsetSum (fun j _ =>
    Continuous.intervalIntegrable (by fun_prop) _ _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [flux, base, Prod.mk_add_mk, Prod.smul_mk, smul_eq_mul,
    intervalIntegral.integral_const_mul, sq, mul_assoc]

def step₁ (n : ℕ) [NeZero n] : Grid n := (1, 0)
def step₂ (n : ℕ) [NeZero n] : Grid n := (0, 1)

private theorem next_coord (i : Fin n) : coord i + mesh n = coord (i + 1) ∨
    coord i + mesh n = coord (i + 1) + 1 := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    by_cases h : i = Fin.last n
    · subst i
      right
      rw [Fin.last_add_one]
      simp only [coord, Fin.val_last, Fin.val_zero, Nat.cast_zero, zero_mul, zero_add]
      rw [← add_one_mul, mesh, Nat.cast_succ, mul_inv_cancel₀ (by positivity)]
    · left
      simp only [coord, Fin.val_add_one, ite_eq_right h, Nat.cast_add,
        Nat.cast_one, add_mul, one_mul]

theorem Band.right (hp : Band P) (k : Grid n) (v : Plane) :
    P (base k + mesh n • e₁ + v) = P (base (k + step₁ n) + v) := by
  rcases next_coord k.1 with h | h
  · simp [base, e₁, step₁, h]
  · rw [← hp.periodic₁ (base (k + step₁ n) + v)]
    apply congrArg P
    ext <;> simp [base, e₁, step₁, h]
    ring

theorem Band.up (hp : Band P) (k : Grid n) (v : Plane) :
    P (base k + mesh n • e₂ + v) = P (base (k + step₂ n) + v) := by
  rcases next_coord k.2 with h | h
  · simp [base, e₂, step₂, h]
  · rw [← hp.periodic₂ (base (k + step₂ n) + v)]
    apply congrArg P
    ext <;> simp [base, e₂, step₂, h]
    ring

theorem Band.diagonal (hp : Band P) (k : Grid n) :
    P (base k + mesh n • (e₁ + e₂)) = P (base (k + step₁ n + step₂ n)) := by
  rw [smul_add, ← add_assoc, hp.right]
  simpa only [add_zero] using hp.up (k + step₁ n) 0

end
end QM.Finite.Chern
