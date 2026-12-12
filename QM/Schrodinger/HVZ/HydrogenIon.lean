/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import ForMathlib.MeasureTheory.Integral.Prolate
import QM.Schrodinger.HVZ.HydrogenIonDomain
import QM.Schrodinger.Kato.HydrogenCusp

/-!
# Hydrogen molecular ion at two bohr

## Main results

* `hydrogenIon_trial_closed_energy` exhibits the normalized two-centre orbital
  in the closed Hamiltonian domain and evaluates its total energy.
* `hydrogenIon_binding` proves that the clamped-nuclei ground energy at two
  bohr is strictly below the hydrogen-plus-proton threshold.
* `hydrogenIon_overlap_radial`, `hydrogenIon_cross_radial`, and
  `hydrogenIon_direct_radial` evaluate the three reduced integrals for the symmetric
  two-centre trial state.
* `hydrogenIon_reduced_energy_lt` compares the resulting quotient, including nuclear
  repulsion, with the dissociated hydrogen energy.
-/

namespace QM.Schrodinger.HVZ

open Real MeasureTheory Set Filter
open scoped Topology Laplacian

open Kato (R3)

private noncomputable def primitive (a b c x : ℝ) : ℝ := -(a * x^2 + b * x + c) * exp (-2 * x)

private theorem primitive_deriv (a b c x : ℝ) :
    HasDerivAt (primitive a b c) (((2 * a * x^2 + (2 * b - 2 * a) * x + (2 * c - b))) * exp (-2 * x)) x := by
  have h := ((((hasDerivAt_id x).pow 2).const_mul a).add
    ((hasDerivAt_id x).const_mul b)).add_const c
  apply (h.neg.mul (((hasDerivAt_id x).const_mul (-2 : ℝ)).exp)).congr_deriv
  simp
  ring

private theorem primitive_limit (a b c : ℝ) : Tendsto (primitive a b c) atTop (𝓝 0) := by
  have h (n : ℕ) : Tendsto (fun x : ℝ => x^n * exp (-2 * x)) atTop (𝓝 0) := by
    simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n : ℝ) 2 (by norm_num)
  have he := ((((h 2).const_mul a).add ((h 1).const_mul b)).add ((h 0).const_mul c)).neg
  simp only [mul_zero, add_zero, neg_zero] at he
  exact he.congr fun x => by simp [primitive]; ring

private theorem quadratic_tail (a b c L : ℝ)
    (h : ∀ x ∈ Ioi L, 0 ≤ 2 * a * x^2 + (2 * b - 2 * a) * x + (2 * c - b)) :
    (∫ x in Ioi L, (2 * a * x^2 + (2 * b - 2 * a) * x + (2 * c - b)) * exp (-2 * x)) =
      (a * L^2 + b * L + c) * exp (-2 * L) := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun x _ => primitive_deriv a b c x)
    (fun x hx => mul_nonneg (h x hx) (exp_pos _).le) (primitive_limit a b c)]
  simp only [primitive, zero_sub, neg_mul, neg_neg]

theorem hydrogenIon_overlap_radial :
    4 * (∫ u in Ioi (1 : ℝ), (u^2 - 1 / 3) * exp (-2 * u)) = 13 * exp (-2) / 3 := by
  have h := quadratic_tail (1 / 2) (1 / 2) (1 / 12) 1 (by
    intro x hx; have hx' : 1 < x := hx; nlinarith [sq_nonneg (x - 1)])
  norm_num at h
  convert congrArg (4 * ·) h using 1 <;> ring_nf

theorem hydrogenIon_cross_radial (L : ℝ) (hL : 0 ≤ L) :
    4 * (∫ u in Ioi L, u * exp (-2 * u)) = (2 * L + 1) * exp (-2 * L) := by
  have h := quadratic_tail 0 (1 / 2) (1 / 4) L (by
    intro x hx; have hx' : L < x := hx; linarith)
  norm_num at h
  simp only [neg_mul] at *
  rw [h]; ring

theorem hydrogenIon_direct_radial :
    2 * (∫ x in (0 : ℝ)..2, x^2 * exp (-2 * x)) +
      4 * (∫ x in Ioi (2 : ℝ), x * exp (-2 * x)) = (1 - 3 * exp (-2)^2) / 2 := by
  have hd (x : ℝ) : HasDerivAt (primitive (1 / 2) (1 / 2) (1 / 4)) (x^2 * exp (-2 * x)) x := by
    convert primitive_deriv (1 / 2) (1 / 2) (1 / 4) x using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((by fun_prop : Continuous (fun x : ℝ => x^2 * exp (-2 * x))).intervalIntegrable _ _),
    hydrogenIon_cross_radial 2 (by norm_num)]
  simp only [primitive]
  rw [← exp_nat_mul]
  norm_num
  ring

private theorem split_sum (f₁ f₂ g₁ g₂ : ℝ → ℝ)
    (h₁ : IntegrableOn f₁ (Ioi 1)) (h₂ : IntegrableOn f₂ (Ioi 1))
    (k₁ : Continuous g₁) (k₂ : Continuous g₂) :
    (∫ p in (Ioi (1 : ℝ) ×ˢ Ioo (-1 : ℝ) 1), f₁ p.1 * g₁ p.2 + f₂ p.1 * g₂ p.2) =
      (∫ u in Ioi 1, f₁ u) * (∫ v in (-1)..1, g₁ v) +
      (∫ u in Ioi 1, f₂ u) * (∫ v in (-1)..1, g₂ v) := by
  have intg {g : ℝ → ℝ} (hg : Continuous g) :
      IntegrableOn g (Ioo (-1 : ℝ) 1) := hg.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  simp only [Measure.volume_eq_prod, ← Measure.prod_restrict]
  rw [integral_add (h₁.mul_prod (intg k₁)) (h₂.mul_prod (intg k₂)),
    integral_prod_mul, integral_prod_mul]
  simp only [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    integral_Ioc_eq_integral_Ioo]

private noncomputable def moment (n : ℕ) (u : ℝ) : ℝ := u^n * exp (-2 * u)

private theorem moments :
    (∫ u in Ioi 1, moment 0 u) = exp (-2) / 2 ∧
    (∫ u in Ioi 1, moment 1 u) = 3 * exp (-2) / 4 ∧
    (∫ u in Ioi 1, moment 2 u) = 5 * exp (-2) / 4 := by
  have h₀ := quadratic_tail 0 0 (1 / 2) 1 (by norm_num)
  have h₁ := hydrogenIon_cross_radial 1 (by norm_num)
  have h₂ := quadratic_tail (1 / 2) (1 / 2) (1 / 4) 1 (by intro x _; ring_nf; positivity)
  norm_num [moment, neg_mul] at *; exact ⟨by linarith, by linarith, by linarith⟩

private theorem int_moment {n : ℕ} (hn : n ≤ 2) : IntegrableOn (moment n) (Ioi 1) := by
  apply Integrable.of_integral_ne_zero
  interval_cases n <;> first | rw [moments.1]; positivity | rw [moments.2.1]; positivity |
    rw [moments.2.2]; positivity

noncomputable abbrev hydrogenIonRadius (a : ℝ) (x : R3) := ‖x - EuclideanSpace.single 0 a‖

/-- The spatial overlap of the two unnormalized Slater orbitals. -/
theorem hydrogenIon_overlap :
    (∫ x : R3, exp (-(hydrogenIonRadius (-1) x + hydrogenIonRadius 1 x))) = π * (13 * exp (-2) / 3) := by
  rw [integral_two_focus_distances (fun a b => exp (-(a + b))) (by unfold Function.uncurry; fun_prop)]
  have he := split_sum (moment 2) (moment 0) (fun _ => 1) (fun v => -v^2)
    (int_moment (by decide)) (int_moment (by decide)) continuous_const (by fun_prop)
  have hi := setIntegral_congr_fun (s := Ioi (1 : ℝ) ×ˢ Ioo (-1 : ℝ) 1) (μ := volume) (measurableSet_Ioi.prod measurableSet_Ioo) (f :=
    fun p : ℝ × ℝ => 2 * (p.1^2 - p.2^2)* exp (-(p.1 + p.2 + (p.1 - p.2))))
    (g := fun p => 2 * (moment 2 p.1 * 1 + moment 0 p.1 * (-p.2^2))) (by
      intro p _
      dsimp [moment]; ring_nf)
  rw [hi, integral_const_mul]
  change π * (2 * (∫ p in (Ioi (1 : ℝ) ×ˢ Ioo (-1 : ℝ) 1), _)) = _
  rw [he, moments.1, moments.2.2, intervalIntegral.integral_neg, integral_pow]
  simp; ring

/-- The spatial cross attraction for the two unnormalized orbitals. -/
theorem hydrogenIon_cross :
    (∫ x : R3, exp (-(hydrogenIonRadius (-1) x + hydrogenIonRadius 1 x)) / hydrogenIonRadius 1 x) = π * (3 * exp (-2)) := by
  rw [integral_two_focus_distances (fun a b => exp (-(a + b)) / b) (by unfold Function.uncurry; fun_prop)]
  have he := split_sum (moment 1) (moment 0) (fun _ => 1) id
    (int_moment (by decide)) (int_moment (by decide)) continuous_const continuous_id
  have hi := setIntegral_congr_fun (s := Ioi (1 : ℝ) ×ˢ Ioo (-1 : ℝ) 1) (μ := volume) (measurableSet_Ioi.prod measurableSet_Ioo) (f :=
    fun p : ℝ × ℝ => 2 * (p.1^2 - p.2^2)* (exp (-(p.1 + p.2 + (p.1 - p.2))) / (p.1 - p.2)))
    (g := fun p => 2 * (moment 1 p.1 * 1 + moment 0 p.1 * id p.2)) (by
      intro p hp
      have hh : p.1 - p.2 ≠ 0 := by linarith [show 1 < p.1 from hp.1, show p.2 < 1 from hp.2.2]
      dsimp [moment]; field_simp; ring_nf)
  rw [hi, integral_const_mul]
  change π * (2 * (∫ p in (Ioi (1 : ℝ) ×ˢ Ioo (-1 : ℝ) 1), _)) = _
  rw [he, moments.1, moments.2.1]
  change π * (2 * (_ * _ + _ * (∫ v : ℝ in (-1)..1, v))) = _
  rw [integral_id]; simp; ring

/-- The diagonal attraction to the opposite nucleus for an unnormalized orbital. -/
theorem hydrogenIon_direct :
    (∫ x : R3, exp (-2 * hydrogenIonRadius (-1) x) / hydrogenIonRadius 1 x) =
      π * ((1 - 3 * exp (-2)^2) / 2) := by
  rw [integral_two_focus_distances (fun a b => exp (-2 * a) / b) (by unfold Function.uncurry; fun_prop)]
  have he := split_sum (moment 1) (moment 0) (moment 0) (moment 1)
    (int_moment (by decide)) (int_moment (by decide)) (by unfold moment; fun_prop)
    (by unfold moment; fun_prop)
  have hi := setIntegral_congr_fun (s := Ioi (1 : ℝ) ×ˢ Ioo (-1 : ℝ) 1) (μ := volume)
    (measurableSet_Ioi.prod measurableSet_Ioo) (f := fun p : ℝ × ℝ =>
      2 * (p.1^2 - p.2^2)* (exp (-2 * (p.1 + p.2)) / (p.1 - p.2)))
    (g := fun p => 2 * (moment 1 p.1 * moment 0 p.2 + moment 0 p.1 * moment 1 p.2)) (by
      intro p hp
      have hh : p.1 - p.2 ≠ 0 := by linarith [show 1 < p.1 from hp.1, show p.2 < 1 from hp.2.2]
      simp only [moment, pow_one, pow_zero, one_mul, mul_add, exp_add]
      field_simp; ring)
  have hd (n : ℕ) (b c : ℝ) (hh : ∀ x : ℝ, 2 * b * x + (2 * c - b) = x^n) :
      (∫ x in (-1 : ℝ)..1, moment n x) = primitive 0 b c 1 - primitive 0 b c (-1) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro x _
      simpa [moment, hh] using primitive_deriv 0 b c x
    · exact (by unfold moment; fun_prop : Continuous (moment n)).intervalIntegrable _ _
  rw [hi, integral_const_mul]
  change π * (2 * (∫ p in (Ioi (1 : ℝ) ×ˢ Ioo (-1 : ℝ) 1), _)) = _
  rw [he, moments.1, moments.2.1, hd 0 0 (1 / 2) (by intro; ring),
    hd 1 (1 / 2) (1 / 4) (by intro; ring)]
  have ht := exp_pos 2
  norm_num [primitive, exp_neg]
  field_simp; ring

private lemma trial_upper :
    -1 / 2 - exp (-2) * (5 - 9 * exp (-2)) / (6 + 26 * exp (-2)) < -0.5537 := by
  have e : 7.389 < Real.exp 2 ∧ Real.exp 2 < 7.39 := by
    rw [show (2:ℝ) = 1+1 by norm_num,Real.exp_add]
    constructor <;> nlinarith [Real.exp_one_gt_d9,Real.exp_one_lt_d9]
  have lo : 0.1353 < Real.exp (-2) := by
    rw [Real.exp_neg,← one_div,lt_div_iff₀ (Real.exp_pos _)]
    linarith
  have hi : Real.exp (-2) < 0.1354 := by
    rw [Real.exp_neg,← one_div,div_lt_iff₀ (Real.exp_pos _)]
    linarith
  rw [sub_lt_comm,lt_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.mpr lo.le) (sub_nonneg.mpr hi.le)]

theorem hydrogenIon_reduced_energy_lt :
    let t := exp (-2)
    let S := 13 * t / 3
    let J := (1 - 3 * t^2) / 2
    let K := 3 * t;
    -1 / 2 - (J + K) / (1 + S) + 1 / 2 = -1 / 2 - t * (5 - 9 * t) / (6 + 26 * t) ∧
      -1 / 2 - t * (5 - 9 * t) / (6 + 26 * t) < -1 / 2 := by
  dsimp only
  have ht := exp_pos (-2)
  constructor
  · field_simp; ring
  · exact trial_upper.trans (by norm_num)

private noncomputable def atom (a : ℝ) (x : R3) := exp (-hydrogenIonRadius a x)

private theorem atom_self (a : ℝ) : ∫ x, atom a x ^ 2 = π := by
  simp only [atom, hydrogenIonRadius, ← exp_nat_mul]
  rw [integral_sub_right_eq_self (fun x : R3 => exp ((2 : ℕ) * -‖x‖))]
  simp only [Nat.cast_ofNat, mul_neg]
  rw [Kato.integral_exp_neg_mul_norm (by norm_num : (0 : ℝ) < 2)]
  ring

private theorem atom_prod :
    (∫ x, atom (-1) x * atom 1 x) = π * (13 * exp (-2) / 3) := by
  simpa only [atom, ← exp_add, ← neg_add] using hydrogenIon_overlap

private theorem atom_J :
    (∫ x, atom (-1) x ^ 2 / hydrogenIonRadius 1 x) = π * ((1 - 3 * exp (-2)^2) / 2) := by
  simpa [atom, ← exp_nat_mul] using hydrogenIon_direct

private theorem atom_K :
    (∫ x, atom (-1) x * atom 1 x / hydrogenIonRadius 1 x) = π * (3 * exp (-2)) := by
  simpa only [atom, ← exp_add, ← neg_add] using hydrogenIon_cross

private noncomputable def normFactor := (sqrt (2 * π * (1 + 13 * exp (-2) / 3)))⁻¹

private theorem normFactor_sq : normFactor^2 = (2 * π * (1 + 13 * exp (-2) / 3))⁻¹ := by
  rw [normFactor, inv_pow, sq_sqrt (by positivity)]

/-- Symmetric sum of the two Slater orbitals at axial positions ±1 in atomic units. -/
noncomputable def hydrogenIonTrial : R3 → ℝ := normFactor • (atom (-1) + atom 1)

private theorem norm_sum : (∫ x, (atom (-1) x + atom 1 x)^2) =
    2 * π * (1 + 13 * exp (-2) / 3) := by
  have ha (a : ℝ) : Integrable fun x => atom a x ^ 2 :=
    Integrable.of_integral_ne_zero ((atom_self a).trans_ne pi_pos.ne')
  have hab : Integrable fun x => atom (-1) x * atom 1 x :=
    Integrable.of_integral_ne_zero (atom_prod.trans_ne (by positivity))
  simp_rw [show ∀ x, (atom (-1) x + atom 1 x)^2 =
    (atom (-1) x^2 + atom 1 x^2) + 2 * (atom (-1) x * atom 1 x) by intro; ring]
  have hsum : Integrable fun x => atom (-1) x^2 + atom 1 x^2 := (ha (-1)).add (ha 1)
  rw [integral_add hsum (hab.const_mul 2), integral_add (ha (-1)) (ha 1),
    integral_const_mul, atom_self, atom_self, atom_prod]
  ring

theorem hydrogenIonTrial_normalized : ∫ x, hydrogenIonTrial x ^ 2 = 1 := by
  simp only [hydrogenIonTrial, Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_pow]
  rw [integral_const_mul, norm_sum, normFactor_sq, inv_mul_cancel₀ (by positivity)]

private theorem atom_laplacian (a : ℝ) (x : R3) (hx : x ≠ EuclideanSpace.single 0 a) :
    (Δ (atom a) : R3 → ℝ) x = atom a x - 2 * atom a x / hydrogenIonRadius a x := by
  let c : R3 := EuclideanSpace.single 0 a
  have h := Kato.hydrogen_eigen 1 (sub_ne_zero.mpr hx)
  have he : atom a = fun y => Kato.hydrogen 1 (y - c) := by
    funext y; simp [atom, hydrogenIonRadius, Kato.hydrogen, c]
  have hl : (Δ (atom a) : R3 → ℝ) x = (Δ (Kato.hydrogen 1) : R3 → ℝ) (x - c) := by
    simp only [he, InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
      iteratedFDeriv_comp_sub]
  rw [hl, he]
  change _ = _ - 2 * _ / ‖x - c‖
  dsimp only [c] at *
  simp only [div_eq_mul_inv] at *
  linarith only [h]

private theorem atom_neg (x : R3) (a : ℝ) : hydrogenIonRadius a (-x) = hydrogenIonRadius (-a) x := by
  unfold hydrogenIonRadius
  rw [← norm_neg]
  simp [sub_eq_add_neg, ← PiLp.single_neg, EuclideanSpace.single, add_comm]

private theorem attraction_sum :
    (∫ x, (atom (-1) x + atom 1 x) *
      (atom (-1) x / hydrogenIonRadius 1 x + atom 1 x / hydrogenIonRadius (-1) x)) =
      2 * (π * ((1 - 3 * exp (-2)^2) / 2) + π * (3 * exp (-2))) := by
  let f := fun x => atom (-1) x^2 / hydrogenIonRadius 1 x + atom (-1) x * atom 1 x / hydrogenIonRadius 1 x
  have hJ : Integrable fun x => atom (-1) x^2 / hydrogenIonRadius 1 x := by
    apply Integrable.of_integral_ne_zero
    rw [atom_J]
    have h : exp (-2) < 1 / 3 := by
      rw [exp_neg, ← one_div]
      apply one_div_lt_one_div_of_lt (by norm_num)
      linarith [add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)]
    have hh := exp_pos (-2)
    exact mul_ne_zero pi_pos.ne' (by nlinarith [mul_lt_mul_of_pos_right h hh])
  have hK := Integrable.of_integral_ne_zero (atom_K.trans_ne (by positivity))
  have hf : Integrable f := hJ.add hK
  have he (x : R3) : (atom (-1) x + atom 1 x) *
      (atom (-1) x / hydrogenIonRadius 1 x + atom 1 x / hydrogenIonRadius (-1) x) =
        f x + f (-x) := by simp only [f, atom, atom_neg, neg_neg]; ring
  simp_rw [he]
  rw [integral_add hf hf.comp_neg, integral_neg_eq_self]
  change (∫ x, f x) + (∫ x, f x) = _
  have hv : (∫ x, f x) = _ := integral_add hJ hK
  rw [hv, atom_J, atom_K]; ring

private noncomputable def imageAt (a b : ℝ) (x : R3) :=
  -(1 / 2) * atom a x - atom a x / hydrogenIonRadius b x

private theorem trial_action : ∀ᵐ x : R3,
    -(1 / 2) * (Δ hydrogenIonTrial : R3 → ℝ) x -
      ((hydrogenIonRadius (-1) x)⁻¹ + (hydrogenIonRadius 1 x)⁻¹) * hydrogenIonTrial x =
    normFactor * (imageAt (-1) 1 x + imageAt 1 (-1) x) := by
  filter_upwards [Measure.ae_ne volume (EuclideanSpace.single 0 (-1) : R3),
    Measure.ae_ne volume (EuclideanSpace.single 0 1 : R3)] with x hx hy
  have hs (a : ℝ) (h : x ≠ EuclideanSpace.single 0 a) : ContDiffAt ℝ 2 (atom a) x := by
    exact ((contDiffAt_norm ℝ (sub_ne_zero.mpr h)).comp x
      (contDiffAt_id.sub contDiffAt_const)).neg.exp
  have hsum : ContDiffAt ℝ 2 (atom (-1) + atom 1) x := (hs (-1) hx).add (hs 1 hy)
  rw [hydrogenIonTrial, InnerProductSpace.laplacian_smul normFactor hsum,
    (hs _ hx).laplacian_add (hs _ hy), atom_laplacian _ _ hx, atom_laplacian _ _ hy]
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, imageAt, div_eq_mul_inv]
  ring

/-- Total energy evaluated with the spatial differential expression, including
the proton repulsion at two bohr. -/
theorem hydrogenIonTrial_energy :
    let ψ := hydrogenIonTrial
    (∫ x : R3, ψ x * (-(1 / 2) * (Δ ψ : R3 → ℝ) x -
      ((hydrogenIonRadius (-1) x)⁻¹ + (hydrogenIonRadius 1 x)⁻¹) * ψ x)) + 1 / 2 =
      -1 / 2 - exp (-2) * (5 - 9 * exp (-2)) / (6 + 26 * exp (-2)) := by
  dsimp only
  let f := fun x => (atom (-1) x + atom 1 x) *
      (atom (-1) x / hydrogenIonRadius 1 x + atom 1 x / hydrogenIonRadius (-1) x)
  have he : ∀ᵐ x : R3, hydrogenIonTrial x * (-(1 / 2) * (Δ hydrogenIonTrial : R3 → ℝ) x -
      ((hydrogenIonRadius (-1) x)⁻¹ + (hydrogenIonRadius 1 x)⁻¹) * hydrogenIonTrial x) =
        -(1 / 2) * hydrogenIonTrial x^2 - normFactor^2 * f x := by
    filter_upwards [trial_action] with x hx
    rw [hx]
    simp only [hydrogenIonTrial, Pi.smul_apply, Pi.add_apply, smul_eq_mul, imageAt, f]
    ring
  have hf : Integrable f := by
    apply Integrable.of_integral_ne_zero
    change (∫ x, f x) ≠ 0
    rw [show (∫ x, f x) = _ from attraction_sum]
    have hJ : 0 ≤ π * ((1 - 3 * exp (-2)^2) / 2) :=
      atom_J ▸ integral_nonneg (fun _ => div_nonneg (sq_nonneg _) (norm_nonneg _))
    positivity
  rw [integral_congr_ae he, integral_sub ((Integrable.of_integral_ne_zero
    (hydrogenIonTrial_normalized.trans_ne one_ne_zero)).const_mul _) (hf.const_mul _),
    integral_const_mul, integral_const_mul, hydrogenIonTrial_normalized, normFactor_sq,
    show (∫ x, f x) = _ from attraction_sum]
  field_simp [pi_ne_zero]; ring

open QuantumMechanics QuantumMechanics.SpaceDQuantumSystem

/-- Proton locations at two bohr separation, in the coordinates of `molEnergy`. -/
noncomputable def hydrogenIonNuclei : Fin 2 → R3 :=
  ![EuclideanSpace.single 0 (-1), EuclideanSpace.single 0 1]

private noncomputable def centre (a : ℝ) : Space 3 :=
  Space.basis.repr.symm (EuclideanSpace.single 0 a)

private theorem dist_repr (a : ℝ) (x : Space 3) :
    hydrogenIonRadius a (Space.basis.repr x) = ‖x - centre a‖ := by
  rw [← Space.basis.repr.norm_map (x - centre a), map_sub]
  simp [centre, hydrogenIonRadius]

private theorem hydrogenIon_potential (x : Space 3) :
    (molecule 1 hydrogenIonNuclei (fun _ => 1)).potential x =
      -(‖x - centre (-1)‖⁻¹ + ‖x - centre 1‖⁻¹) := by
  have hp : pos (0 : Fin 1) x = Space.basis.repr x := by
    ext j
    fin_cases j <;> simp [pos, coord, idx, Space.basis_inner] <;> rfl
  let : IsEmpty {p : Fin 1 × Fin 1 // p.1 < p.2} := ⟨fun p =>
    (lt_irrefl p.1.1) ((Subsingleton.elim p.1.2 p.1.1) ▸ p.2)⟩
  simp only [molecule_potential_eq, molecularPotential, Fin.sum_univ_one, Fin.sum_univ_two,
    Finset.sum_empty, Finset.univ_eq_empty, add_zero, hp, hydrogenIonNuclei,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← dist_repr, ← dist_repr]
  unfold hydrogenIonRadius
  ring

/-- The two-bohr trial is a unit vector in the domain of the closed
molecular Hamiltonian, with the exact total energy including proton repulsion. -/
theorem hydrogenIon_trial_closed_energy :
    let Q := molecule 1 hydrogenIonNuclei (fun _ => 1)
    ∃ ψ : Q.hamiltonianOperator.closure.domain,
      ((ψ : Q.HS) : Space 3 → ℂ) =ᵐ[volume] (fun x => (hydrogenIonTrial (Space.basis.repr x) : ℂ)) ∧
      ‖(ψ : Q.HS)‖ = 1 ∧
      (inner ℂ (ψ : Q.HS) (Q.hamiltonianOperator.closure ψ)).re + 1 / 2 =
        -1 / 2 - exp (-2) * (5 - 9 * exp (-2)) / (6 + 26 * exp (-2)) := by
  let Q := molecule 1 hydrogenIonNuclei (fun _ => 1)
  have hQ := molecule_potential hydrogenIonNuclei (fun _ => (1 : ℝ)) 1
  obtain ⟨A,hA,hHA⟩ := slater_hamiltonian_graph Q _ hQ rfl (centre (-1)) (centre 1) hydrogenIon_potential
  obtain ⟨B,hB,hHB⟩ := slater_hamiltonian_graph Q _ hQ rfl (centre 1) (centre (-1))
    (fun x => (hydrogenIon_potential x).trans (by rw [add_comm]))
  let ψ := (normFactor : ℂ) • (A + B)
  let e := (Space.basis (d := 3)).repr
  have hr (a : ℝ) (x : Space 3) : slater (centre a) x = atom a (e x) := by
    rw [atom, dist_repr]; rfl
  have hψ : ((ψ : Q.HS) : Space 3 → ℂ) =ᵐ[volume] (fun x => (hydrogenIonTrial (e x) : ℂ)) := by
    filter_upwards [Lp.coeFn_smul (normFactor : ℂ) ((A : Q.HS) + (B : Q.HS)),
      Lp.coeFn_add (A : Q.HS) (B : Q.HS), hA, hB] with x hs ha hx hy
    change ((normFactor : ℂ) • ((A : Q.HS) + (B : Q.HS)) : Q.HS) x = _
    rw [hs, Pi.smul_apply, ha, Pi.add_apply, hx, hy, hr, hr]
    simp [hydrogenIonTrial, Complex.ofReal_mul, smul_eq_mul]
  have hH : (Q.hamiltonianOperator.closure ψ : Space 3 → ℂ) =ᵐ[volume]
      (fun x => ((normFactor * (imageAt (-1) 1 (e x) + imageAt 1 (-1) (e x)) : ℝ) : ℂ)) := by
    dsimp only [ψ]
    rw [LinearPMap.map_smul, LinearPMap.map_add]
    filter_upwards [Lp.coeFn_smul (normFactor : ℂ) (Q.hamiltonianOperator.closure A + Q.hamiltonianOperator.closure B),
      Lp.coeFn_add (Q.hamiltonianOperator.closure A) (Q.hamiltonianOperator.closure B), hHA, hHB]
      with x hs ha hx hy
    rw [hs, Pi.smul_apply, ha, Pi.add_apply, hx, hy, hr, hr]
    simp [imageAt, e, dist_repr, smul_eq_mul]
  have hnorm : ‖(ψ : Q.HS)‖^2 = 1 := by
    rw [norm_sq_eq_integral]
    calc
      _ = ∫ x : Space 3, hydrogenIonTrial (e x)^2 := integral_congr_ae (hψ.mono fun x hx => by simp [hx])
      _ = _ := (e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding
        (fun y => hydrogenIonTrial y^2)).trans hydrogenIonTrial_normalized
  refine ⟨ψ,hψ, (sq_eq_one_iff.mp hnorm).resolve_right (by have := norm_nonneg (ψ : Q.HS); linarith), ?_⟩
  let F := fun x : R3 => hydrogenIonTrial x * (normFactor * (imageAt (-1) 1 x + imageAt 1 (-1) x))
  have hcalc : inner ℂ (ψ : Q.HS) (Q.hamiltonianOperator.closure ψ) = ((∫ x, F x : ℝ) : ℂ) := by
    rw [inner_eq_integral_conj_mul, ← integral_complex_ofReal, ← e.measurePreserving.integral_comp
      e.toHomeomorph.measurableEmbedding (fun x => (F x : ℂ))]
    apply integral_congr_ae
    filter_upwards [hψ,hH] with x hx hy
    rw [hx, hy, Complex.conj_ofReal, ← Complex.ofReal_mul]
  rw [hcalc, Complex.ofReal_re]
  convert hydrogenIonTrial_energy using 2
  exact integral_congr_ae (trial_action.mono fun x hx => by simp only [F, hx])

/-- Variational bound at two bohr including the proton repulsion. -/
theorem hydrogenIon_binding_bound :
    molEnergy 1 hydrogenIonNuclei (fun _ => 1) + 1 / 2 < -0.5537 := by
  obtain ⟨ψ, _, hnorm, hE⟩ := hydrogenIon_trial_closed_energy
  have h := formEnergy_mul_le (molecule_formValues_bddBelow hydrogenIonNuclei (fun _ => 1) 1) ψ
  rw [hnorm, one_pow, mul_one] at h
  change molEnergy 1 hydrogenIonNuclei (fun _ => 1) ≤ _ at h
  linarith only [h,hE,trial_upper]

/-- The clamped-nuclei ground energy including the repulsion at two bohr lies
strictly below the hydrogen-plus-proton energy of minus one half hartree. -/
theorem hydrogenIon_binding :
    molEnergy 1 hydrogenIonNuclei (fun _ => 1) + 1 / 2 < -1 / 2 := by
  exact hydrogenIon_binding_bound.trans (by norm_num)

end QM.Schrodinger.HVZ
