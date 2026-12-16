/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.HardCore.Local

/-!
# The spectral axis of a hard-core site

A local density matrix splits into two rank-one projections. At the
centre the direction is arbitrary. The ratio of its two eigenvalues
sets the temperature-scaled splitting.

## Main results

* `One.decomposition` constructs a projection even for zero polarization.
* `One.boltzmann_ratio` identifies the Boltzmann factor.
-/

namespace DFT.Lattice.Bridge.HardCore
namespace One

noncomputable section
open Real Matrix

def radius (m : ℝ) (z : ℂ) := √((1-2*m)^2 + 4*‖z‖^2)
def ratio (r : ℝ) := (1-r)/(1+r)
def gap (β r : ℝ) := log ((1+r)/(1-r)) / β

structure Axis where
  P : Local
  herm : P.IsHermitian
  tr : P.trace = 1
  idem : P * P = P

def Axis.Q (p : Axis) := 1 - p.P

lemma Axis.q_herm (p : Axis) : p.Q.IsHermitian := isHermitian_one.sub p.herm

lemma Axis.q_tr (p : Axis) : p.Q.trace = 1 := by
  rw [Axis.Q, trace_sub, p.tr]
  norm_num

lemma Axis.q_idem (p : Axis) : p.Q * p.Q = p.Q := by
  rw [Axis.Q, Matrix.sub_mul, Matrix.mul_sub p.P, p.idem]
  simp

lemma Axis.qp (p : Axis) : p.Q * p.P = 0 := by
  rw [Axis.Q, Matrix.sub_mul, p.idem, one_mul, sub_self]

def pureSite (m : ℝ) (z : ℂ) (h : ‖z‖ ^ 2 = m * (1 - m)) : Axis where
  P := site m z
  herm := site_herm m z
  tr := site_trace m z
  idem := by
    have he := site_sq m z
    rw [(site_herm _ _).eq, site_det, h, sub_self, Complex.ofReal_zero,
      zero_smul,add_zero] at he
    exact he.symm

lemma radius_sq (m : ℝ) (z : ℂ) : radius m z ^ 2 = (1-2*m)^2 + 4*‖z‖^2 :=
  sq_sqrt (by positivity)

lemma interior {m : ℝ} {z : ℂ} (h : ‖z‖ ^ 2 < m * (1 - m)) :
    0 ≤ radius m z ∧ radius m z < 1 := by
  exact ⟨sqrt_nonneg _,by nlinarith [radius_sq m z]⟩

theorem decomposition (m : ℝ) (z : ℂ) :
    ∃ p : Axis, site m z =
      ((1+↑(radius m z))/2 : ℂ) • p.P + ((1-↑(radius m z))/2 : ℂ) • p.Q := by
  let r := radius m z
  have he : r^2 = (1-2*m)^2 + 4*‖z‖^2 := radius_sq m z
  rcases eq_or_ne r 0 with hz | hn
  · have hm : m = 1/2 := by nlinarith [sq_nonneg ‖z‖]
    have h₀ : z = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg (1-2*m)])
    refine ⟨pureSite 0 0 (by norm_num),?_⟩
    change site m z = ((1+↑r)/2 : ℂ) • _ + ((1-↑r)/2 : ℂ) • _
    rw [hz,hm,h₀]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Axis.Q, pureSite, site, Matrix.one_apply]
  let d := (m-(1-r)/2)/r
  let w := z / (r : ℂ)
  have hp : ‖w‖ ^ 2 = d * (1 - d) := by
    rw [show w = z / (r : ℂ) by rfl, norm_div, div_pow, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
    unfold d
    field_simp
    nlinarith
  refine ⟨pureSite d w hp,?_⟩
  have hc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn
  change site m z = ((1+↑r)/2 : ℂ) • _ + ((1-↑r)/2 : ℂ) • _
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Axis.Q, pureSite, site, d, w] <;> field_simp <;> ring

theorem boltzmann_ratio {β r : ℝ} (hb : 0 < β) (hr : 0 ≤ r) (hl : r < 1) :
    exp (-β * gap β r) = ratio r := by
  have hp : 0 < (1+r)/(1-r) := div_pos (by positivity) (sub_pos.mpr hl)
  rw [gap, neg_mul, mul_div_cancel₀ _ hb.ne', Real.exp_neg, Real.exp_log hp, inv_div]
  rfl

end
end One

end DFT.Lattice.Bridge.HardCore
