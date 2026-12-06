/-
Copyright (c) 2026 Mihály A. Csirik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mihály A. Csirik, lean_dft contributors
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Thomas–Fermi, von Weizsäcker and Hodges kinetic coefficients

In the spinless −Δ convention the local Legendre coefficients through fourth order
are computed at positive density. X = Δρ/ρ and Y = |∇ρ|²/ρ².

## Main results

* `legendreZero_eq`, `legendreSecond_eq` and `legendreFourth_eq` identify the three coefficients.
-/

noncomputable section

namespace DFT.Continuum.HEG.KineticGradient

/-- Spinless Fermi wave number in three dimensions. -/
def fermiWaveNumber (ρ : ℝ) : ℝ := (6 * Real.pi ^ 2 * ρ) ^ (1 / 3 : ℝ)

def cTF : ℝ := 3 / 5 * (6 * Real.pi ^ 2) ^ (2 / 3 : ℝ)

def fermiPotential (r : ℝ) : ℝ := (6 * Real.pi ^ 2 * r) ^ (2 / 3 : ℝ)

theorem fermiWaveNumber_sq {ρ : ℝ} (hρ : 0 ≤ ρ) : fermiWaveNumber ρ ^ 2 = fermiPotential ρ := by
  rw [fermiWaveNumber, ← Real.rpow_ofNat _ 2, ← Real.rpow_mul (by positivity)]
  norm_num [fermiPotential]

def freePressure (u : ℝ) : ℝ := (max u 0) ^ (5 / 2 : ℝ) / (15 * Real.pi ^ 2)

def tf (r : ℝ) : ℝ := cTF * r ^ (5 / 3 : ℝ)

/-- One ninth of the von Weizsäcker integrand in normalized density variables. -/
def weiz (r Y : ℝ) : ℝ := r * Y / 36

def hodgesPolynomial (X Y : ℝ) : ℝ := X ^ 2 - 9 / 8 * X * Y + 1 / 3 * Y ^ 2

def hodges (r X Y : ℝ) : ℝ :=
  1 / (450 * cTF) * r ^ (1 / 3 : ℝ) * hodgesPolynomial X Y

theorem hodges_coercive (X Y : ℝ) : 13 / 256 * X ^ 2 ≤ hodgesPolynomial X Y := by
  have h : hodgesPolynomial X Y =
      13 / 256 * X ^ 2 + (Y - 27 / 16 * X) ^ 2 / 3 := by
    unfold hodgesPolynomial
    ring
  rw [h]
  exact le_add_of_nonneg_right (by positivity)

theorem fermiPotential_pos {r : ℝ} (hr : 0 < r) : 0 < fermiPotential r := by
  unfold fermiPotential
  positivity

theorem cTF_pos : 0 < cTF := by
  unfold cTF
  positivity

/-- The positive free-gas Legendre integrand evaluated at the Fermi potential. -/
def legendreZero (r : ℝ) : ℝ := fermiPotential r * r - freePressure (fermiPotential r)

theorem legendreZero_eq {r : ℝ} (hr : 0 < r) : legendreZero r = tf r := by
  let k := 6 * Real.pi ^ 2
  have hk : 0 < k := by dsimp [k]; positivity
  have hkr := mul_pos hk hr
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  have h5 : (k * r) ^ (5 / 3 : ℝ) = (k * r) ^ (2 / 3 : ℝ) * (k * r) := by
    convert Real.rpow_add_one hkr.ne' (2 / 3) using 1
    norm_num
  have hr5 : r ^ (5 / 3 : ℝ) = r ^ (2 / 3 : ℝ) * r := by
    convert Real.rpow_add_one hr.ne' (2 / 3) using 1
    norm_num
  unfold legendreZero freePressure
  rw [max_eq_left (fermiPotential_pos hr).le]
  change (k * r) ^ (2 / 3 : ℝ) * r -
      ((k * r) ^ (2 / 3 : ℝ)) ^ (5 / 2 : ℝ) / (15 * Real.pi ^ 2) =
    3 / 5 * k ^ (2 / 3 : ℝ) * r ^ (5 / 3 : ℝ)
  rw [← Real.rpow_mul hkr.le, show (2 / 3 : ℝ) * (5 / 2) = 5 / 3 by norm_num,
    h5, Real.mul_rpow hk.le hr.le, hr5]
  change _ - _ * (6 * Real.pi ^ 2 * r) / _ = _
  field_simp
  ring

/- The free-pressure derivatives at u with p'(u) = r. -/
def p2 (r u : ℝ) : ℝ := 3 * r / (2 * u)
def p3 (r u : ℝ) : ℝ := 3 * r / (4 * u ^ 2)
def p4 (r u : ℝ) : ℝ := -(3 * r / (8 * u ^ 3))
def p5 (r u : ℝ) : ℝ := 9 * r / (16 * u ^ 4)
def p6 (r u : ℝ) : ℝ := -(45 * r / (32 * u ^ 5))

/-- Chain rule values for the Fermi potential in normalized density variables. -/
def potentialGradSq (u Y : ℝ) : ℝ := 4 / 9 * u ^ 2 * Y
def potentialLaplacian (u X Y : ℝ) : ℝ := u * (2 / 3 * X - 2 / 9 * Y)

/-- Integrated pressure coefficients expressed as pointwise integrands after
integration by parts. `g` denotes the squared gradient and `l` the Laplacian. -/
def pressureSecond (r u g : ℝ) : ℝ := -(p3 r u * g / 12)

def pressureFourth (r u l g : ℝ) : ℝ :=
  p4 r u * l ^ 2 / 120 + p5 r u * g * l / 180 + p6 r u * g ^ 2 / 1440

def densitySecond (r u l g : ℝ) : ℝ := (2 * p3 r u * l + p4 r u * g) / 12

def legendreSecond (r Y : ℝ) : ℝ :=
  -(pressureSecond r (fermiPotential r) (potentialGradSq (fermiPotential r) Y))

def legendreFourth (r X Y : ℝ) : ℝ :=
  let u := fermiPotential r
  let g := potentialGradSq u Y
  let l := potentialLaplacian u X Y
  (densitySecond r u l g) ^ 2 / (2 * p2 r u) - pressureFourth r u l g

theorem legendreSecond_eq {r Y : ℝ} (hr : 0 < r) : legendreSecond r Y = weiz r Y := by
  have hu := (fermiPotential_pos hr).ne'
  unfold legendreSecond pressureSecond potentialGradSq p3 weiz
  field_simp
  ring

theorem densitySecond_eq (r u X Y : ℝ) (hu : u ≠ 0) :
    densitySecond r u (potentialLaplacian u X Y) (potentialGradSq u Y) =
      r / (24 * u) * (2 * X - Y) := by
  unfold densitySecond p3 p4 potentialLaplacian potentialGradSq
  field_simp
  ring

theorem pressureFourth_eq (r u X Y : ℝ) (hu : u ≠ 0) :
    pressureFourth r u (potentialLaplacian u X Y) (potentialGradSq u Y) =
      r / u * (-(X ^ 2 / 720) + X * Y / 540 - 17 * Y ^ 2 / 25920) := by
  unfold pressureFourth p4 p5 p6 potentialLaplacian potentialGradSq
  field_simp
  ring

/-- The conversion ρ/u₀ = 3 ρ^(1/3)/(5 cTF). -/
theorem density_div_potential {r : ℝ} (hr : 0 < r) :
    r / fermiPotential r = 3 / (5 * cTF) * r ^ (1 / 3 : ℝ) := by
  let k := 6 * Real.pi ^ 2
  have hk : 0 < k := by dsimp [k]; positivity
  have hk' : 0 < k ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hk _
  have hr' : 0 < r ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hr _
  have he : r ^ (1 / 3 : ℝ) * r ^ (2 / 3 : ℝ) = r := by
    rw [← Real.rpow_add hr, show (1 / 3 : ℝ) + 2 / 3 = 1 by norm_num, Real.rpow_one]
  change r / (k * r) ^ (2 / 3 : ℝ) = 3 / (5 * (3 / 5 * k ^ (2 / 3 : ℝ))) * _
  rw [Real.mul_rpow hk.le hr.le]
  field_simp
  nlinarith [he]

theorem legendreFourth_eq {r X Y : ℝ} (hr : 0 < r) : legendreFourth r X Y = hodges r X Y := by
  let u := fermiPotential r
  have hu : u ≠ 0 := (fermiPotential_pos hr).ne'
  have hr' := hr.ne'
  unfold legendreFourth
  dsimp only
  rw [densitySecond_eq _ _ _ _ hu, pressureFourth_eq _ _ _ _ hu]
  change (r / (24 * u) * (2 * X - Y)) ^ 2 / (2 * p2 r u) -
      r / u * (-(X ^ 2 / 720) + X * Y / 540 - 17 * Y ^ 2 / 25920) = _
  calc
    _ = r / u * (X ^ 2 / 270 - X * Y / 240 + Y ^ 2 / 810) := by
      unfold p2
      field_simp
      ring
    _ = _ := by
      rw [show r / u = _ from density_div_potential hr]
      unfold hodges hodgesPolynomial
      have hc := cTF_pos.ne'
      field_simp
      ring


open scoped Topology

/-- All positive-branch pressure derivatives at the local Fermi potential. -/
theorem pressure_deriv_at_density (n : ℕ) {r : ℝ} (hr : 0 < r) :
    iteratedDeriv (n + 1) freePressure (fermiPotential r) =
      (descPochhammer ℝ (n + 1)).eval (5 / 2) * (2 / 5) * r / (fermiPotential r) ^ n := by
  let u := fermiPotential r
  have hu : 0 < u := fermiPotential_pos hr
  have hπ := Real.pi_ne_zero
  have hkr : 0 ≤ 6 * Real.pi ^ 2 * r := by positivity
  have hd : u ^ (3 / 2 : ℝ) = 6 * Real.pi ^ 2 * r := by
    change ((6 * Real.pi ^ 2 * r) ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) = _
    rw [← Real.rpow_mul hkr]
    norm_num
  have hbranch : freePressure =ᶠ[𝓝 u] (fun w : ℝ => w ^ (5 / 2 : ℝ) / (15 * Real.pi ^ 2)) :=
    (lt_mem_nhds hu).mono fun w hw => by simp [freePressure, max_eq_left hw.le]
  change iteratedDeriv (n + 1) freePressure u = _
  rw [hbranch.iteratedDeriv_eq _, iteratedDeriv_div_const, iteratedDeriv_eq_iterate,
    Real.iter_deriv_rpow_const]
  rw [show (5 / 2 : ℝ) - ↑(n + 1) = 3 / 2 - ↑n by push_cast; ring,
    Real.rpow_sub_natCast hu.ne', hd]
  dsimp only [u]
  field_simp
  ring

/-- In particular, the first derivative recovers the prescribed density.
The next five derivatives are the values used by the pressure coefficients. -/
theorem pressure_jet {r : ℝ} (hr : 0 < r) :
    let u := fermiPotential r
    [iteratedDeriv 1 freePressure u, iteratedDeriv 2 freePressure u,
      iteratedDeriv 3 freePressure u, iteratedDeriv 4 freePressure u,
      iteratedDeriv 5 freePressure u, iteratedDeriv 6 freePressure u] =
      [r, p2 r u, p3 r u, p4 r u, p5 r u, p6 r u] := by
  dsimp only
  rw [pressure_deriv_at_density 0 hr, pressure_deriv_at_density 1 hr,
    pressure_deriv_at_density 2 hr, pressure_deriv_at_density 3 hr,
    pressure_deriv_at_density 4 hr, pressure_deriv_at_density 5 hr]
  norm_num [descPochhammer_succ_eval, p2, p3, p4, p5, p6]
  ring_nf
  simp

end DFT.Continuum.HEG.KineticGradient
