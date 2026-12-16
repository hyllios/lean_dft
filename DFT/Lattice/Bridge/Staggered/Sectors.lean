/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Staggered.Fermi

/-!
# Four sectors of two commuting involutions

A joint sign sector sees a scalar Fermi occupation. Opposite
signs have complementary occupations. The product term therefore
drops out of the generalized density.

## Main results

* `two_signs` expands the Fermi matrix even at a crossing.
-/

namespace DFT.Lattice.Bridge.Staggered

noncomputable section
open Matrix QM.ManyBody PairedSites Onsite
open scoped ComplexOrder
open QM.Green
open scoped Matrix.Norms.L2Operator

def response (β l : ℝ) :=
  (1 - fermi β 0 (l + 1) - fermi β 0 (l - 1)) / 2

def coherence (β l : ℝ) :=
  (fermi β 0 (l + 1) - fermi β 0 (l - 1)) / 2

private def sector (X Y : Doubled) (s t : ℝ) :=
  (1 + (s : ℂ) • X) * (1 + (t : ℂ) • Y)

variable {X Y : Doubled}

private lemma sign_action (hx : X * X = 1) {s : ℝ} (hs : s * s = 1) :
    (1 + (s : ℂ) • X) * X = (s : ℂ) • (1 + (s : ℂ) • X) := by
  rw [Matrix.add_mul,Matrix.one_mul,Matrix.smul_mul,hx,smul_add,smul_smul,
    ← Complex.ofReal_mul,hs,Complex.ofReal_one,one_smul,add_comm]

private lemma joint {l β s t : ℝ} (hx : X * X = 1) (hy : Y * Y = 1) (hc : Y * X = X * Y)
    (hh : (X + (l : ℂ) • Y).IsHermitian) (hs : s * s = 1) (ht : t * t = 1) :
    sector X Y s t * cfc (fermi β 0) (X + (l : ℂ) • Y) =
      (fermi β 0 (s+l*t) : ℂ) • sector X Y s t := by
  apply left_cfc hh
  have he : (1 + (t : ℂ) • Y) * X = X * (1 + (t : ℂ) • Y) := by
    rw [Matrix.add_mul,Matrix.mul_add,Matrix.one_mul,Matrix.mul_one,
      Matrix.smul_mul,Matrix.mul_smul,hc]
  rw [Matrix.mul_add,Matrix.mul_smul,sector,Matrix.mul_assoc,he,← Matrix.mul_assoc,
    sign_action hx hs,Matrix.smul_mul,Matrix.mul_assoc,sign_action hy ht,Matrix.mul_smul,
    Complex.ofReal_add, Complex.ofReal_mul,add_smul,smul_smul]

set_option maxHeartbeats 800000 in -- heartbeats: combine four matrix identities over complex scalars.
theorem two_signs {l β : ℝ} (hx : X * X = 1) (hy : Y * Y = 1) (hc : Y * X = X * Y)
    (hh : (X + (l : ℂ) • Y).IsHermitian) :
    cfc (fermi β 0) (X + (l : ℂ) • Y) =
      (1/2 : ℂ) • (1 : Doubled) + (coherence β l : ℂ) • X - (response β l : ℂ) • Y := by
  let P := sector X Y
  have hu : P 1 1 + P (-1) 1 + P 1 (-1) + P (-1) (-1) = (4 : ℂ) • (1 : Doubled) := by
    simp only [P,sector,Matrix.add_mul,Matrix.mul_add,Matrix.one_mul,Matrix.mul_one,
      Matrix.smul_mul,Matrix.mul_smul,Complex.ofReal_neg,Complex.ofReal_one]
    module
  apply smul_right_injective Doubled (by norm_num : (4 : ℂ) ≠ 0)
  dsimp only
  conv_lhs =>
    rw [← Matrix.one_mul (cfc _ _), ← Matrix.smul_mul, ← hu]
  simp only [P, Matrix.add_mul,joint hx hy hc hh (s := 1) (t := 1) (by norm_num) (by norm_num),
    joint hx hy hc hh (s := -1) (t := 1) (by norm_num) (by norm_num),
    joint hx hy hc hh (s := 1) (t := -1) (by norm_num) (by norm_num),
    joint hx hy hc hh (s := -1) (t := -1) (by norm_num) (by norm_num)]
  rw [show 1+l*1 = l+1 by ring, show -1+l*1 = l-1 by ring,
    show 1+l*(-1) = -(l-1) by ring, show -1+l*(-1) = -(l+1) by ring,
    flip_fermi,flip_fermi]
  simp only [sector,Matrix.add_mul,Matrix.mul_add,Matrix.one_mul,Matrix.mul_one,
    Matrix.smul_mul,Matrix.mul_smul,Complex.ofReal_neg,Complex.ofReal_one,
    coherence,response,Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_ofNat]
  module

end

end DFT.Lattice.Bridge.Staggered
