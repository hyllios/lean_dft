/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Scope.Photon.Defect

/-!
# Varying the relative probabilities of the electronic sites

The two oscillator wavefunctions are independently rescaled. This
retains correlations within each component and gives a polynomial
variational identity with no spectral assumptions.

## Main results

* `stationary` recovers the bias from a minimizing state.
-/

namespace DFT.Scope.Photon

noncomputable section
open DFT.Scope.PhotonDimer Filter QM.ManyBody.BoseMode
open scoped InnerProductSpace Topology

def stretch (a : ℝ) (u : Orbital) : Orbital where
  amp := a • u.amp
  lower := a • u.lower
  lower_apply n := by
    simp only [lp.coeFn_smul,Pi.smul_apply,Orbital.lower_apply]
    rw [smul_comm]

def tilt (d : ℝ) (s : State) : State :=
  (stretch (1+d) s.1,stretch (1-d) s.2)

lemma stretched (a b : ℝ) (u : Orbital) :
    ‖(stretch a u).lower + b • (stretch a u).amp‖ ^ 2 =
      a^2 * ‖u.lower + b • u.amp‖ ^ 2 := by
  dsimp only [stretch]
  rw [smul_comm b,← smul_add,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]

lemma tilt_identity (t g w E d : ℝ) (s : State) :
    energy t g w 0 (tilt d s) - E * mass (tilt d s) =
      (energy t g w 0 s - E * mass s) * (1+d^2) +
      2*d*(‖s.1.lower + g • s.1.amp‖^2 - ‖s.2.lower + (-g) • s.2.amp‖^2 +
        w*mass s - E*imbalance s) + 4*t*⟪s.1.amp,s.2.amp⟫_ℝ*d^2 := by
  simp only [energy,internal,zero_mul,add_zero,tilt,stretched,imbalance,mass]
  simp only [stretch,real_inner_smul_left,real_inner_smul_right,norm_smul,
    Real.norm_eq_abs,mul_pow,sq_abs]
  ring

variable {t g w : ℝ} {s : State}

lemma tilt_pos (ht : 0 < t) (h : Minimizes t g w 0 s) (d : ℝ) :
    0 < mass (tilt d s) := by
  obtain ⟨hl,hr⟩ := edge_excluded ht h
  simp only [densities,lt_div_iff₀ h.1,div_lt_iff₀ h.1] at hl hr
  unfold imbalance mass at hl hr
  have ha : 0 < ‖s.1.amp‖^2 := by linarith
  have hb : 0 < ‖s.2.amp‖^2 := by linarith
  simp only [tilt,mass,stretch,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  by_cases hd : 1 + d = 0
  · rw [hd]
    have hn : 1 - d ≠ 0 := by linarith
    exact add_pos_of_nonneg_of_pos (by simp) (mul_pos (sq_pos_of_ne_zero hn) hb)
  exact add_pos_of_pos_of_nonneg (mul_pos (sq_pos_of_ne_zero hd) ha)
    (mul_nonneg (sq_nonneg _) hb.le)

theorem stationary (ht : 0 < t) (h : Minimizes t g w 0 s) :
    w*(1-(densities s).1^2) =
      (densities s).1 * (leftCost g s + rightCost g s - hopping t s) -
      leftCost g s + rightCost g s := by
  have hh := (div_eq_iff h.1.ne').mp h.2
  have he : 2 * (‖s.1.lower + g • s.1.amp‖^2 - ‖s.2.lower + (-g) • s.2.amp‖^2 +
      w*mass s - groundEnergy t g w 0 * imbalance s) = 0 := by
    apply QM.Finite.lin_coeff_zero (b := 4*t*⟪s.1.amp,s.2.amp⟫_ℝ)
    intro d
    have hu := (le_div_iff₀ (tilt_pos ht h d)).mp
      (groundEnergy_le t g w 0 (tilt_pos ht h d))
    have hi := tilt_identity t g w (groundEnergy t g w 0) d s
    rw [hh,sub_self,zero_mul] at hi
    linarith only [hu,hi]
  have hr : leftCost g s - rightCost g s + w - groundEnergy t g w 0 * (densities s).1 = 0 := by
    simp only [leftCost,rightCost,densities]
    have hm := h.1
    field_simp
    linarith
  rw [decomposition h] at hr
  linarith only [hr]

end
end DFT.Scope.Photon
