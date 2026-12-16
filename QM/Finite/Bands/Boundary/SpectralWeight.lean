/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Finite.Bands.Boundary.Moments

/-!
# Local spectral weight of a boundary level

The same polynomial controls the Fermi-step approximation
and the entire local spectral weight at the threshold.

## Main results

* `local_average` expresses a diagonal observable in the eigenbasis.
* `step_bound` permits a different filling of each threshold mode.
* `gapped_weight` bounds the polynomial on the reference spectrum.
-/

namespace QM.Finite.Bands.Boundary

noncomputable section
open Matrix Real QM.Finite
open scoped InnerProductSpace

variable {ι : Type*} {d : ι → ℕ} {H K : Matrix ι ι ℂ}
variable [Fintype ι] [DecidableEq ι]

def density (hH : H.IsHermitian) (a : ι → ℝ) (x : ι) :=
  ∑ i, ‖hH.eigenvectorUnitary.val x i‖^2 * a i

theorem local_average (hH : H.IsHermitian) (f : ℝ → ℝ) (x : ι) :
    cfc f H x x = (density hH (fun i => f (hH.eigenvalues i)) x : ℂ) := by
  rw [IsHermitian.cfc_eq hH,IsHermitian.cfc,Unitary.conjStarAlgAut_apply,Matrix.mul_apply,
    density,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_diagonal,Matrix.star_apply,Complex.ofReal_mul,mul_right_comm,
    RCLike.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  rfl

variable {μ W δ a e : ℝ}

def Fills (μ e a : ℝ) : Prop :=
  0 ≤ a ∧ a ≤ 1 ∧ (e < μ → a = 1) ∧ (μ < e → a = 0)

lemma step_fills (μ e : ℝ) : Fills μ e (if e < μ then 1 else 0) := by
  unfold Fills
  split <;> grind

theorem step_bound (hW : 0 < W) (hw : |e - μ| ≤ W) (ha : Fills μ e a) (n : ℕ) :
    |a - bernsteinLow n (shiftScaleR μ W e)| ≤ weight μ W n e := by
  let t := shiftScaleR μ W e
  obtain ⟨hl,hr⟩ := abs_le.mp hw
  have ht0 : 0 ≤ t := div_nonneg (by linarith) (by positivity)
  have ht1 : t ≤ 1 := (div_le_one (by positivity : 0 < 2*W)).mpr (by linarith)
  have hs : t < 1/2 ↔ e < μ := by
    unfold t shiftScaleR
    rw [div_lt_iff₀ (by positivity)]
    constructor <;> intro <;> linarith
  by_cases he : e = μ
  · have hh : t = 1/2 := by unfold t shiftScaleR; rw [he]; field_simp; ring
    change |a - bernsteinLow n t| ≤ (4*t*(1-t))^n
    rw [show 4*t*(1-t) = 1 by rw [hh]; norm_num,one_pow]
    obtain ⟨ha,hb,_⟩ := ha
    have hu := bernsteinLow_add_high n t
    have hm := bernsteinHigh_nonneg n ht0 ht1
    have hp := bernsteinLow_nonneg n ht0 ht1
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hb : a = if t < 1/2 then 1 else 0 := by
    simp only [hs]
    split
    · exact ha.2.2.1 ‹_›
    · exact ha.2.2.2 (lt_of_le_of_ne (not_lt.mp ‹¬e < μ›) (Ne.symm he))
  rw [hb]
  exact abs_step_sub_bernstein_le n ht0 ht1

theorem gapped_weight (hW : 0 < W) (hd : 0 ≤ δ) (hw : |e - μ| ≤ W) (hg : δ ≤ |e - μ|) (n : ℕ) :
    |weight μ W n e| ≤ (1-δ^2/W^2)^n := by
  rw [weight,show 4*shiftScaleR μ W e*(1-shiftScaleR μ W e) =
    1-(e-μ)^2/W^2 by unfold shiftScaleR; field_simp; ring]
  have hs : (e-μ)^2 ≤ W^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hw 2
  have hl : δ^2 ≤ (e-μ)^2 := by simpa using pow_le_pow_left₀ hd hg 2
  have hn := sub_nonneg.mpr ((div_le_one (by positivity : 0 < W^2)).mpr hs)
  rw [abs_of_nonneg (pow_nonneg hn _)]
  gcongr

end

end QM.Finite.Bands.Boundary
