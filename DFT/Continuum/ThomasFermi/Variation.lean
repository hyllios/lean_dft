/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Continuum.ThomasFermi.Minimum

/-!
# Admissible variations and positivity of the Coulomb form
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology
open QM.ManyBody.LiebOxford (X)

namespace DFT.Continuum.ThomasFermi
noncomputable section

variable {c N : ℝ} {V ρ σ : X → ℝ}
variable {τ : X → ℝ} {t : ℝ}

theorem Trial.scale (h : Trial ρ) (ht : 0 ≤ t) : Trial (fun x => t * ρ x) := by
  refine ⟨measurable_const.mul h.meas, fun x => mul_nonneg ht (h.nn x), h.mass.const_mul t, ?_⟩
  simp only [power, Real.mul_rpow ht (h.nn _)]
  exact h.kin.const_mul _

theorem Trial.add (h : Trial ρ) (k : Trial σ) : Trial (fun x => ρ x + σ x) := by
  have he : (fun x => ρ x + σ x) = fun x => 2 * avg ρ σ x := by
    funext x
    unfold avg
    ring
  rw [he]
  exact (h.average k).scale (by norm_num)

/-- A straight segment in the cone of nonnegative densities. -/
def mix (t : ℝ) (ρ σ : X → ℝ) (x : X) := (1 - t) * ρ x + t * σ x

theorem Trial.segment (h : Trial ρ) (k : Trial σ) (ht : t ∈ Icc (0 : ℝ) 1) :
    Trial (mix t ρ σ) :=
  (h.scale (sub_nonneg.mpr ht.2)).add (k.scale ht.1)

theorem Admissible.segment (h : Admissible N ρ) (k : Admissible N σ) (ht : t ∈ Icc (0 : ℝ) 1) :
    Admissible N (mix t ρ σ) := by
  refine ⟨h.toTrial.segment k.toTrial ht, ?_⟩
  unfold mix
  rw [integral_add (h.mass.const_mul _) (k.mass.const_mul _),
    integral_const_mul, integral_const_mul]
  linarith only [mul_le_mul_of_nonneg_left h.bound (sub_nonneg.mpr ht.2),
    mul_le_mul_of_nonneg_left k.bound ht.1]

theorem coul_mix (h : Trial ρ) (k : Trial σ) (l : Trial τ) (ht : t ∈ Icc (0 : ℝ) 1) :
    coul τ (mix t ρ σ) = (1 - t) * coul τ ρ + t * coul τ σ := by
  rw [coul_field l (h.segment k ht), coul_field l h, coul_field l k]
  have he (x : X) : field τ x * mix t ρ σ x =
      (1 - t) * (field τ x * ρ x) + t * (field τ x * σ x) := by
    unfold mix
    ring
  simp_rw [he]
  rw [integral_add ((field_int l h).const_mul _) ((field_int l k).const_mul _),
    integral_const_mul, integral_const_mul]

theorem coul_cross (h : Trial ρ) (k : Trial σ) :
    2 * coul ρ σ ≤ coul ρ ρ + coul σ σ := by
  have hm : mix (1 / 2) ρ σ = avg ρ σ := by
    funext x
    unfold mix avg
    ring
  have ht : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have he := coul_avg h k
  rw [← hm, coul_mix h k (h.segment k ht) ht, coul_symm _ ρ, coul_symm _ σ,
    coul_mix h k h ht, coul_mix h k k ht, coul_symm σ ρ] at he
  linarith

end
end DFT.Continuum.ThomasFermi
