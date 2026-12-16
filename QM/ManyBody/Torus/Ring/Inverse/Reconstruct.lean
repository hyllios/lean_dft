/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Torus.Ring.GroundLimit
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Potential reconstruction from a positive mesh orbital

The orbital uses the continuum density convention. Its
squared norm summed over the sites is the number of sites.
A constant rescaling leaves the reconstructed potential alone.

## Main results

* `local_iff` identifies the inverse up to the energy shift.
* `realize` proves minimality against arbitrary complex orbitals.
-/

namespace QM.ManyBody.Torus.Ring.Inverse

noncomputable section
open Real Filter Topology Function

variable {m : ℕ} {u : Fin m → ℝ} {V : ℝ → ℝ} {E : ℝ}

def orbital (u : Fin m → ℝ) (i : Fin m) : ℂ := u i

def lap (u : Fin m → ℝ) (i : Fin m) :=
  (m : ℝ)^2 * (u (finRotate m i) - 2*u i + u ((finRotate m).symm i))

def potential (u : Fin m → ℝ) (i : Fin m) := lap u i / u i

def Represents (V : ℝ → ℝ) (u : Fin m → ℝ) (E : ℝ) :=
  ∀ i, V (site i) = E + potential u i

lemma scale {c : ℝ} (hc : c ≠ 0) (u : Fin m → ℝ) :
    potential (fun i => c*u i) = potential u := by
  funext i
  have he : lap (fun j => c*u j) i = c*lap u i := by unfold lap; ring
  rw [potential,he,potential,mul_div_mul_left _ _ hc]

lemma sample_site (m : ℕ) : Injective (site (m := m)) := by
  intro i j h
  have := i.pos
  exact Fin.ext (by exact_mod_cast (div_left_inj₀ (by positivity : (m : ℝ) ≠ 0)).mp h)

def extend (v : Fin m → ℝ) : ℝ → ℝ := Function.extend site v (fun _ => 0)

lemma at_site (v : Fin m → ℝ) (i : Fin m) : extend v (site i) = v i :=
  (sample_site m).extend_apply v _ i

theorem local_iff : Represents V u E ↔ ∀ i, localEnergy V u i = E := by
  unfold Represents
  apply forall_congr'
  intro i
  rw [localEnergy,potential,lap]
  constructor <;> intro h <;> linear_combination h

lemma real_mass (u : Fin m → ℝ) (i : Fin m) : ‖orbital u i‖^2 = u i^2 := by
  simp [orbital]

lemma exact_energy (hu : ∀ i, 0 < u i) (hs : ∑ i, u i ^ 2 = (m : ℝ))
    (hm : 0 < m) (hv : Represents V u E) : gridEnergy V (orbital u) = E := by
  have he := grid_transform V hu (fun _ => 1)
  simp only [mul_one,sub_self,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,mul_zero,Finset.sum_const_zero,add_zero,local_iff.mp hv,
    Complex.norm_real,Real.norm_eq_abs,sq_abs,← Finset.mul_sum,hs] at he
  exact he.trans (mul_div_cancel_right₀ _ (by positivity))

theorem realize (hu : ∀ i, 0 < u i) (hs : ∑ i, u i ^ 2 = (m : ℝ))
    (hm : 0 < m) (hv : Represents V u E) :
    GridGround V (orbital u) ∧ gridEnergy V (orbital u) = E := by
  have he := exact_energy hu hs hm hv
  refine ⟨⟨by simpa only [real_mass] using hs,?_⟩,he⟩
  intro g hg
  have h := grid_transform V hu (ratio u g)
  have hc (i) : (u i : ℂ)*ratio u g i = g i :=
    mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (hu i).ne')
  simp only [hc,local_iff.mp hv,← Finset.mul_sum,hg] at h
  rw [he,h,le_div_iff₀ (by positivity : (0 : ℝ) < m)]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (sq_nonneg _) (mul_pos (hu _) (hu _)).le) (sq_nonneg _))

end

end QM.ManyBody.Torus.Ring.Inverse
