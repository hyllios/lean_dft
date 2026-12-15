/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.BoseCubic.Limit

/-!
# Excited modes with infinite repulsion within each momentum mode

## Main results

* `occupation_eq` computes the mean from the two allowed Boltzmann weights.
* `bath_mono` gives monotonicity of the thermal density excluding the origin.
-/

namespace DFT.Lattice.Bridge.BoseCloud.Cubic.Repulsive

open Filter Topology Set Real
noncomputable section

/-- Occupations zero and one have weights 1 and exp(β(μ-x)). -/
def occupation (β μ x : ℝ) := (1 + exp (β * (x - μ)))⁻¹

def ratio (a q : ℝ) := a * q / (1 + a * q)

lemma occupation_eq (β μ x : ℝ) :
    occupation β μ x = ratio (exp (β * μ)) (exp (-(β * x))) := by
  unfold occupation ratio
  rw [← exp_add, show β * (x - μ) = -(β * μ + -(β * x)) by ring, exp_neg]
  field_simp
  ring

lemma pos (β μ x : ℝ) : 0 < occupation β μ x := by unfold occupation; positivity

variable {β : ℝ} {n : ℕ}

lemma band_le (x : ℝ) : band x ≤ 4 := by
  unfold band
  nlinarith [sq_abs (sin (π * x)), abs_sin_le_one (π * x), abs_nonneg (sin (π * x))]

lemma ceiling (k : Mode n) : energy k ≤ 12 := by
  unfold energy
  linarith [band_le (mesh n k.1), band_le (mesh n k.2.1), band_le (mesh n k.2.2)]

def average (n : ℕ) (g : ℝ → ℝ) :=
  (∑ k : Mode n, g (energy k)) / (↑(n + 1 : ℕ) : ℝ) ^ 3

lemma average_const (n : ℕ) (c : ℝ) : average n (fun _ ↦ c) = c := by
  simp [average, Mode]
  field_simp

lemma average_mono {f g : ℝ → ℝ} (n : ℕ) (h : ∀ x ∈ Icc (0 : ℝ) 12, f x ≤ g x) :
    average n f ≤ average n g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun k _ ↦ h _ ⟨energy_nonneg k, ceiling k⟩)
    (by positivity)

lemma average_close {f g : ℝ → ℝ} {ε : ℝ} (n : ℕ)
    (h : ∀ x ∈ Icc (0 : ℝ) 12, |f x - g x| ≤ ε) : |average n f - average n g| ≤ ε := by
  rw [average, average, ← sub_div, ← Finset.sum_sub_distrib, abs_div,
    abs_of_pos (by positivity : 0 < (↑(n + 1 : ℕ) : ℝ) ^ 3)]
  have he := average_mono (f := fun x ↦ |f x - g x|) (g := fun _ ↦ ε) n h
  rw [average_const] at he
  exact (div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans he

/-- The origin is handled by the interacting condensate Hamiltonian. -/
def bath (β : ℝ) (n : ℕ) (μ : ℝ) :=
  (∑ k ∈ Finset.univ.erase (origin n), occupation β μ (energy k)) / (↑(n + 1 : ℕ) : ℝ) ^ 3

lemma bath_eq (β : ℝ) (n : ℕ) (μ : ℝ) :
    bath β n μ = average n (occupation β μ) - occupation β μ 0 / (↑(n + 1 : ℕ) : ℝ) ^ 3 := by
  rw [bath, average, ← sub_div, ← Finset.add_sum_erase _
    (fun k ↦ occupation β μ (energy k)) (Finset.mem_univ (origin n)),
    energy_origin, add_sub_cancel_left]

lemma bath_mono (hb : 0 < β) (n : ℕ) : Monotone (bath β n) := by
  intro a b hab
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro k _
  unfold occupation
  apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
  exact add_le_add_right (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (sub_le_sub_left hab _) hb.le)) _

lemma bath_continuous (β : ℝ) (n : ℕ) : Continuous (bath β n) := by
  unfold bath occupation
  fun_prop (disch := intros; positivity)

end
end DFT.Lattice.Bridge.BoseCloud.Cubic.Repulsive
