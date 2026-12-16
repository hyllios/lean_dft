/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.SpinBreaking.Bound

/-!
# Opposite spin distortions of a bonding orbital

Use an orbital polarization m and a nonnegative bond order x
on the unit semicircle. The down-spin orbital is the site
reflection of the up-spin orbital.

## Main results

* `trial_det` constructs determinants saturating the bond inequality.
* `trial_data` computes all charge and spin observables.
-/

namespace DFT.Lattice.Bridge.SpinBreaking

noncomputable section
open Real Matrix HubbardDimer
open scoped ComplexConjugate

def up (a b : ℂ) : Spinor := ![a,b,0,0]
def down (a b : ℂ) : Spinor := ![0,0,a,b]

def restricted (s : Sector) : Prop :=
  s.unit ∧ ∃ a b, s = wedge (up a b) (down a b)

lemma closed_singlet {s : Sector} (hs : restricted s) :
    s.determinant ∧ s.spin = 0 := by
  obtain ⟨hn,a,b,rfl⟩ := hs
  refine ⟨⟨hn,_,_,rfl⟩,?_⟩
  simp [Sector.spin,wedge,minor,up,down,mul_comm]

def trial (x m : ℝ) : Sector :=
  ⟨↑(x/2 : ℝ),↑(x/2 : ℝ),↑((1+m)/2 : ℝ),↑((1-m)/2 : ℝ),0,0⟩

def moment (s : Sector) := ‖s.c‖^2 - ‖s.d‖^2 + ‖s.p‖^2 - ‖s.q‖^2

lemma trial_unit {x m : ℝ} (he : x ^ 2 + m ^ 2 = 1) : (trial x m).unit := by
  simp only [Sector.unit,Sector.ionic,Sector.neutral,trial,Complex.norm_real,Real.norm_eq_abs,
    sq_abs,norm_zero]
  linarith

lemma trial_bond (x m : ℝ) : (trial x m).bond = x := by
  simp [trial,Sector.bond,Complex.mul_re]
  ring

lemma trial_ionic (x m : ℝ) : (trial x m).ionic = x^2/2 := by
  simp only [trial,Sector.ionic,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  ring

theorem trial_data {x m : ℝ} (he : x ^ 2 + m ^ 2 = 1) :
    (trial x m).left = 1 ∧ (trial x m).right = 1 ∧ moment (trial x m) = m ∧
    (trial x m).spin = m^2 := by
  simp only [Sector.left,Sector.right,Sector.ionic,Sector.neutral,Sector.spin,moment,
    trial,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs,norm_zero]
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> ring

def major (m : ℝ) := √((1+m)/2)
def minorAmp (m : ℝ) := √((1-m)/2)

lemma reflected {x m : ℝ} (hx : 0 ≤ x) (he : x ^ 2 + m ^ 2 = 1) :
    trial x m = wedge (up (major m) (minorAmp m)) (down (minorAmp m) (major m)) := by
  have hp : 0 ≤ (1+m)/2 := by nlinarith [sq_nonneg (m+1)]
  have hn : 0 ≤ (1-m)/2 := by nlinarith [sq_nonneg (m-1)]
  have hm : major m * minorAmp m = x/2 := by
    rw [major,minorAmp,← sqrt_mul hp,
      show (1+m)/2*((1-m)/2) = (x/2)^2 by linarith,sqrt_sq (by positivity)]
  have ha : major m * major m = (1+m)/2 := mul_self_sqrt hp
  have hb : minorAmp m * minorAmp m = (1-m)/2 := mul_self_sqrt hn
  simp [trial,wedge,minor,up,down,← Complex.ofReal_mul,ha,hb,
    mul_comm (minorAmp m) (major m),hm]

theorem trial_det {x m : ℝ} (hx : 0 ≤ x) (he : x ^ 2 + m ^ 2 = 1) :
    (trial x m).determinant := ⟨trial_unit he,_,_,reflected hx he⟩

theorem closed_bond : restricted (trial 1 0) := by
  refine ⟨trial_unit (by norm_num),major 0,major 0,?_⟩
  simpa [major,minorAmp] using reflected (x := 1) (m := 0) zero_le_one (by norm_num)

lemma trial_energy (t U x m : ℝ) : (trial x m).energy t U = U*x^2/2-2*t*x := by
  rw [Sector.energy_formula,trial_ionic,trial_bond]
  ring

end

end DFT.Lattice.Bridge.SpinBreaking
