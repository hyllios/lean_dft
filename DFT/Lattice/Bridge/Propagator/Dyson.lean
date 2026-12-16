/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Propagator.Screen

/-!
# Dyson equation for the variable-residue propagator

The two spectral lines are the unique inverse of the prescribed scalar
Dyson denominator on the upper half-plane. The static endpoint cancels
one of the candidate poles.

## Main results

* `model_dyson` verifies the inverse in both channels.
* `model_exact` identifies the full Fock propagator at the exact residue.
* `model_static` reduces the other endpoint to free propagation.
-/

namespace DFT.Lattice.Bridge.Propagator

noncomputable section
open Real Matrix QM.Green QM.Green.Dimer
open scoped InnerProductSpace

def lines (e R : ℝ) (z : ℂ) :=
  (strength e R : ℂ)/(z-↑(e-R))+(strength (-e) R : ℂ)/(z-↑(e+R))

def model (t r : ℝ) (z : ℂ) :=
  lines t (radius t r) z • projB rD + lines (-t) (radius t r) z • projA rD

variable {t r e U : ℝ} {z : ℂ}

lemma combined (e : ℝ) {R : ℝ} (hp : 0 < R) (hz : 0 < z.im) :
    lines e R z = (z-3*e)/((z-↑(e-R))*(z-↑(e+R))) := by
  have ha := sub_ofReal_ne_zero hz (e-R)
  have hb := sub_ofReal_ne_zero hz (e+R)
  rw [lines,div_add_div _ _ ha hb,div_eq_div_iff (mul_ne_zero ha hb) (mul_ne_zero ha hb)]
  unfold strength
  push_cast
  have hn : (R : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  field_simp
  ring

theorem model_dyson (ht : 0 < t) (hr : 0 ≤ r) (he : |e| = t) (hz : 0 < z.im) :
    (z+e-(r : ℂ)/(z-3*e))*lines e (radius t r) z = 1 := by
  have hn : z-3*e ≠ 0 := by simpa using sub_ofReal_ne_zero hz (3*e)
  have ha := sub_ofReal_ne_zero hz (e-radius t r)
  have hb := sub_ofReal_ne_zero hz (e+radius t r)
  have hs : (radius t r : ℂ)^2 = 4*(e : ℂ)^2+r := by
    exact_mod_cast (show radius t r ^ 2 = 4*e^2+r by rw [radius_sq hr,← he,sq_abs])
  rw [combined e (radius_pos ht hr) hz,← mul_div_assoc,div_eq_iff (mul_ne_zero ha hb),
    sub_mul,div_mul_cancel₀ _ hn]
  push_cast
  linear_combination hs

theorem model_static (ht : 0 < t) (he : |e| = t) (hz : 0 < z.im) :
    lines e (radius t 0) z = (z+e)⁻¹ := by
  have hh := model_dyson ht (le_refl 0) he hz
  simp only [Complex.ofReal_zero,zero_div,sub_zero] at hh
  exact eq_inv_of_mul_eq_one_left ((mul_comm _ _).trans hh)

theorem model_exact (ht : 0 < t) (hz : 0 < z.im) :
    greenMat (dimerH t U) (psi0 (aD t U) (bD t U)) ((U : ℂ)/2+z) =
      model t (U^2/4) z := by
  rw [greenMat_hubbardDimer ht.ne' (by simpa using hz),model,(endpoints ht U).2]
  congr 1
  · congr 1
    unfold gB lines strength
    push_cast
    ring
  · congr 1
    unfold gA lines strength
    push_cast
    ring

end

end DFT.Lattice.Bridge.Propagator
