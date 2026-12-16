/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.SquareCooling.Approach
import DFT.Lattice.Bridge.SquareCooling.Segment

/-!
# Fixed fields and variable density targets on the square

Every supporting potential, including both endpoints, occurs
as a limit of thermal inversions of densities approaching the
same target. Keeping the density exactly fixed is essential.

## Main results

* `fixed_interior` gives the hidden signal at a fixed interior potential.
* `fixed_endpoint` shows how cooling at an endpoint changes the answer.
* `all_limits` constructs the paths for all supporting potentials.
-/

namespace DFT.Lattice.Bridge.SquareCooling

noncomputable section
open Real Matrix Filter Topology
open DFT.Lattice.HK DFT.Lattice.KohnSham.Thermal Square
open Ensemble.SquareGOK (radius radius_pos radius_sq)

variable {u a β : ℝ}

lemma profile_limit {f g : ℝ → ℝ} {d e : ℝ} (hf : Tendsto f atTop (𝓝 d))
    (hg : Tendsto g atTop (𝓝 e)) :
    Tendsto (fun β => profile (f β) (g β)) atTop (𝓝 (profile d e)) := by
  rw [tendsto_pi_nhds]
  intro i
  fin_cases i
  · exact ((hf.const_sub 1).sub hg).div_const 2
  · exact ((hf.const_add 1).sub hg).div_const 2
  · exact ((hf.const_add 1).add hg).div_const 2
  · exact ((hf.const_sub 1).add hg).div_const 2

lemma zero_weight {f : ℝ → ℝ} (hf : Tendsto f atTop (𝓝 a))
    (hw : Tendsto (fun β => decay β (radius (3 / 4) - radius (f β))) atTop (𝓝 0)) :
    Tendsto (fun β => density squareInternal β (field (3 / 4) (f β))) atTop (𝓝 target) := by
  obtain ⟨hl,hr⟩ := coordinates hf le_rfl hw
  rw [at_center,add_zero,div_one] at hl
  rw [zero_mul] at hr
  rw [← central_profile]
  exact (profile_limit hl hr).congr fun β => (formula _ _ _).symm

theorem fixed_interior (ha : |a| < 3 / 4) :
    Tendsto (fun β => density squareInternal β (field (3 / 4) a)) atTop (𝓝 target) ∧
    Tendsto (fun β => exp (2 * β * (5/4 - radius a)) * contrast β a (3/4))
      atTop (𝓝 (ratio a)) := by
  have hh : radius a < radius (3 / 4) := by
    rw [central]
    nlinarith [abs_nonneg a,sq_abs a,radius_sq a]
  exact ⟨zero_weight tendsto_const_nhds (fixed_decay (sub_pos.mpr hh)),
    by simpa only [central] using scaled_hidden hh⟩

theorem fixed_endpoint (ha : |a| = 3 / 4) :
    Tendsto (fun β => density squareInternal β (field (3 / 4) a))
      atTop (𝓝 (profile (3 / 10) (ratio a / 2))) := by
  have he : radius a = radius (3 / 4) := by
    rw [central]
    nlinarith [radius_pos a,sq_abs a,radius_sq a]
  have hw : Tendsto (fun β => decay β (radius (3 / 4) - radius a)) atTop (𝓝 1) := by
    simp [he,decay]
  obtain ⟨hl,hr⟩ := coordinates (f := fun _ => a) tendsto_const_nhds zero_le_one hw
  rw [at_center,show (3 / 5 : ℝ) / (1 + 1) = 3 / 10 by norm_num] at hl
  rw [one_mul,one_add_one_eq_two] at hr
  exact (profile_limit hl hr).congr fun β => (formula _ _ _).symm

lemma unique_inverse (hb : 0 < β) (u a : ℝ) (v : Fin 4 → ℝ)
    (hv : ∑ i, v i = 0)
    (he : density squareInternal β v = density squareInternal β (field u a)) : v = field u a := by
  obtain ⟨hr,hs⟩ := density_interior square_hermitian (by decide) (by decide) β (field u a)
  exact (existsUnique_potential square_hermitian hb (by decide) (by decide) hr hs).unique
    ⟨hv,he⟩ ⟨centered _ _,rfl⟩

theorem all_limits {v : Fin 4 → ℝ} (hv : ∑ i, v i = 0) (hs : Supports v) :
    ∃ V : ℝ → Fin 4 → ℝ, Tendsto V atTop (𝓝 v) ∧
      Tendsto (fun β => density squareInternal β (V β)) atTop (𝓝 target) ∧
      ∀ β, 0 < β → ∀ w, ((∑ i, w i) = 0 ∧
        density squareInternal β w = density squareInternal β (V β)) ↔ w = V β := by
  obtain ⟨a,ha,rfl⟩ := (segment hv).mp hs
  refine ⟨fun β => field (3 / 4) (retreat a β),?_,zero_weight (bias_path a) (retreat_weight ha),
    fun β hb w => ⟨fun h => unique_inverse hb _ _ _ h.1 h.2,?_⟩⟩
  · have hc : Continuous (field (3 / 4)) := by
      apply continuous_pi
      intro i
      fin_cases i <;> norm_num [field] <;> fun_prop
    exact (hc.tendsto _).comp (bias_path a)
  rintro rfl
  exact ⟨centered _ _,rfl⟩

end

end DFT.Lattice.Bridge.SquareCooling
