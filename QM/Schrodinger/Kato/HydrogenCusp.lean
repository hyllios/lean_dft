/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import ForMathlib.Analysis.SphericalAverage
import ForMathlib.Analysis.RadialLaplacian
import ForMathlib.Analysis.ODE.RadialCusp
import ForMathlib.Analysis.SphericalLaplacian
import ForMathlib.Analysis.SphereIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Kato's cusp condition for hydrogen-like atoms

The sanity theorem of the cusp chapter (blueprint `thm:cusp-hydrogen`). The hydrogen-like ground
state `ψ(x) = e^{-Z|x|}` solves `-½ Δψ - (Z/|x|) ψ = -(Z²/2) ψ` away from the nucleus. Its spherical
average about the nucleus is `e^{-Z r}`, whose right derivative at `0` is `-Z ψ(0)`, as the radial
cusp condition (`ForMathlib.radial_cusp`, `μ = 1`, `q = -Z`) predicts. In particular `ψ` is not
differentiable at the nucleus. The density `ρ = (Z³/π) e^{-2Z|x - R|}` has `∫ ρ = 1` and the
density cusp `ρ̄'(0⁺) = -2Z ρ(R)`.

The Coulomb and exponential moment formulas for this density adapt results from
Mihály A. Csirik's [pf_ucp](https://github.com/xyzw/pf_ucp).

## Main results

* `hydrogen_eigen`: the Schrödinger equation away from the nucleus.
* `hasDerivWithinAt_sphericalAvg_hydrogen`, `not_differentiableAt_hydrogen`: the cusp.
* `integral_exp_neg_mul_norm`: `∫_{ℝ³} e^{-b|x|} dx = 8π/b³`.
* `hydrogenDensity`, `integral_hydrogenDensity`, `hasDerivWithinAt_sphericalAvg_hydrogenDensity`:
  the density and its cusp.
* `integral_hydrogenDensity_div_dist` and `integral_hydrogenDensity_exp`: Coulomb and exponential moments.
* `cusp_of_schrodinger`: **the cusp condition at a Coulomb centre** (blueprint `thm:cusp-3d`). If
  `-(1/2μ) Δψ + (q/|x - x₀|) ψ` is bounded near `x₀`, the spherical average of `ψ` has right
  derivative `μ q ψ(x₀)` at `0`.
-/

namespace QM.Schrodinger.Kato

open MeasureTheory Set Filter Topology Real ForMathlib Module Laplacian Metric

/-- Three-dimensional space. -/
abbrev R3 := EuclideanSpace ℝ (Fin 3)

lemma finrank_R3 : finrank ℝ R3 = 3 := by simp

/-! ### Radial functions -/

/-- The spherical average of a radial function about its centre. -/
lemma sphericalAvg_radial (g : ℝ → ℝ) (R : R3) (r : ℝ) :
    sphericalAvg (fun x => g ‖x - R‖) R r = g |r| := by
  have : ∀ ω : sphere (0 : R3) 1, g ‖R + r • (ω : R3) - R‖ = g |r| := fun ω => by
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, norm_eq_of_mem_sphere, mul_one]
  simp only [sphericalAvg, this, integral_const, probReal_univ, one_smul]

/-- `r ↦ A e^{-b|r|}` has right derivative `-b A` at `0`. -/
lemma hasDerivWithinAt_exp_neg_abs (A b : ℝ) :
    HasDerivWithinAt (fun r : ℝ => A * exp (-(b * |r|))) (-b * A) (Ici 0) 0 := by
  have h : HasDerivAt (fun r : ℝ => A * exp (-(b * r))) (A * (exp (-(b * 0)) * (-(b * 1)))) 0 :=
    HasDerivAt.const_mul A (HasDerivAt.exp (HasDerivAt.neg
      (HasDerivAt.const_mul b (hasDerivAt_id (x := (0 : ℝ))))))
  have h' := h.hasDerivWithinAt (s := Ici 0)
  simp only [mul_zero, neg_zero, exp_zero, mul_one, one_mul] at h'
  refine (h'.congr (fun r hr => ?_) (by simp)).congr_deriv (by ring)
  rw [abs_of_nonneg (mem_Ici.mp hr)]

/-! ### The hydrogen-like ground state -/

/-- The hydrogen-like ground state `ψ(x) = e^{-Z|x|}` (unnormalised). -/
noncomputable def hydrogen (Z : ℝ) (x : R3) : ℝ := exp (-(Z * ‖x‖))

lemma contDiff_exp_neg_mul (Z : ℝ) : ContDiff ℝ ⊤ fun s : ℝ => exp (-(Z * s)) := by fun_prop

/-- `ψ` is smooth away from the nucleus. -/
lemma contDiffAt_hydrogen (Z : ℝ) {x : R3} (hx : x ≠ 0) : ContDiffAt ℝ ⊤ (hydrogen Z) x :=
  (contDiff_exp_neg_mul Z).contDiffAt.comp x (contDiffAt_norm ℝ hx)

lemma deriv_exp_neg_mul (Z : ℝ) :
    deriv (fun s : ℝ => exp (-(Z * s))) = fun s => -Z * exp (-(Z * s)) := by
  funext s
  have : HasDerivAt (fun s : ℝ => exp (-(Z * s))) (exp (-(Z * s)) * -(Z * 1)) s :=
    HasDerivAt.exp (HasDerivAt.neg (HasDerivAt.const_mul Z (hasDerivAt_id (x := s))))
  rw [this.deriv]; ring

lemma deriv_deriv_exp_neg_mul (Z : ℝ) :
    deriv (deriv fun s : ℝ => exp (-(Z * s))) = fun s => Z ^ 2 * exp (-(Z * s)) := by
  rw [deriv_exp_neg_mul]
  funext s
  have : HasDerivAt (fun s : ℝ => -Z * exp (-(Z * s))) (-Z * (exp (-(Z * s)) * -(Z * 1))) s :=
    HasDerivAt.const_mul (-Z)
      (HasDerivAt.exp (HasDerivAt.neg (HasDerivAt.const_mul Z (hasDerivAt_id (x := s)))))
  rw [this.deriv]; ring

/-- **The hydrogen-like Schrödinger equation** away from the nucleus:
`-½ Δψ - (Z/|x|) ψ = -(Z²/2) ψ`. -/
theorem hydrogen_eigen (Z : ℝ) {x : R3} (hx : x ≠ 0) :
    -(1 / 2) * (Δ (hydrogen Z) : R3 → ℝ) x - Z / ‖x‖ * hydrogen Z x =
      -(Z ^ 2 / 2) * hydrogen Z x := by
  have hΔ := laplacian_comp_norm (φ := fun s : ℝ => exp (-(Z * s))) hx
    ((contDiff_exp_neg_mul Z).contDiffAt.of_le (by norm_num))
  have hfun : (fun y : R3 => exp (-(Z * ‖y‖))) = hydrogen Z := rfl
  rw [hfun, deriv_deriv_exp_neg_mul, deriv_exp_neg_mul, finrank_R3] at hΔ
  rw [hΔ]
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  simp only [hydrogen]
  field_simp
  ring

/-- The spherical average of `ψ` about the nucleus is `e^{-Z|r|}`. -/
lemma sphericalAvg_hydrogen (Z r : ℝ) : sphericalAvg (hydrogen Z) 0 r = exp (-(Z * |r|)) := by
  have := sphericalAvg_radial (fun s => exp (-(Z * s))) 0 r
  simp only [sub_zero] at this
  exact this

/-- **Cusp of the hydrogen-like ground state**: the spherical average has right derivative
`-Z ψ(0)` at `0`, the radial cusp condition with `μ = 1`, `q = -Z`. -/
theorem hasDerivWithinAt_sphericalAvg_hydrogen (Z : ℝ) :
    HasDerivWithinAt (sphericalAvg (hydrogen Z) 0) (-Z * hydrogen Z 0) (Ici 0) 0 := by
  have h := hasDerivWithinAt_exp_neg_abs 1 Z
  simp only [one_mul, mul_one] at h
  have heq : sphericalAvg (hydrogen Z) 0 = fun r => exp (-(Z * |r|)) :=
    funext (sphericalAvg_hydrogen Z)
  rw [heq]
  simpa [hydrogen] using h

/-- For `Z ≠ 0`, `ψ` is not differentiable at the nucleus. -/
theorem not_differentiableAt_hydrogen {Z : ℝ} (hZ : Z ≠ 0) :
    ¬ DifferentiableAt ℝ (hydrogen Z) 0 := by
  intro hd
  have hc : ∀ᶠ x in 𝓝[≠] (0 : R3), ContinuousAt (hydrogen Z) x :=
    Eventually.of_forall fun x => by unfold hydrogen; fun_prop
  have h0 := hasDerivWithinAt_sphericalAvg_zero hd hc
  have := (uniqueDiffOn_Ici (0 : ℝ) 0 (by simp)).eq_deriv _ h0
    (hasDerivWithinAt_sphericalAvg_hydrogen Z)
  simp [hydrogen] at this
  exact hZ this

/-! ### The hydrogen-like density -/

/-- `∫_{ℝ³} e^{-b|x|} dx = 8π / b³` for `b > 0`. -/
theorem integral_exp_neg_mul_norm {b : ℝ} (hb : 0 < b) :
    ∫ x : R3, exp (-(b * ‖x‖)) = 8 * π / b ^ 3 := by
  rw [integral_radial_fin_three (fun y => exp (-(b * y)))]
  have hrad : ∫ y in Ioi (0 : ℝ), y ^ (3 - 1) • exp (-(b * y)) = 2 / b ^ 3 := by
    have h := integral_rpow_mul_exp_neg_mul_Ioi (a := 3) (r := b) (by norm_num) hb
    have hΓ : Gamma 3 = 2 := by
      rw [show (3 : ℝ) = (2 : ℕ) + 1 by norm_num, Gamma_nat_eq_factorial]; norm_num
    rw [hΓ] at h
    rw [← show (1 / b) ^ (3 : ℝ) * 2 = 2 / b ^ 3 by
      rw [div_rpow (by norm_num) hb.le, one_rpow, show (3 : ℝ) = (3 : ℕ) by norm_num, rpow_natCast]
      ring, ← h]
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    simp only [smul_eq_mul]
    rw [show (3 : ℝ) - 1 = (2 : ℕ) by norm_num, rpow_natCast]
  simp only [smul_eq_mul, Nat.reduceSub] at hrad
  rw [hrad]
  ring

/-- The hydrogen-like density `ρ(x) = (Z³/π) e^{-2Z|x - R|}`. -/
noncomputable def hydrogenDensity (Z : ℝ) (R : R3) (x : R3) : ℝ :=
  Z ^ 3 / π * exp (-(2 * Z * ‖x - R‖))

/-- **The hydrogen-like density is normalised**: `∫ ρ = 1` for `Z > 0`. -/
theorem integral_hydrogenDensity {Z : ℝ} (hZ : 0 < Z) (R : R3) :
    ∫ x, hydrogenDensity Z R x = 1 := by
  unfold hydrogenDensity
  rw [integral_const_mul,
    integral_sub_right_eq_self (fun x : R3 => exp (-(2 * Z * ‖x‖))) R,
    integral_exp_neg_mul_norm (by positivity)]
  field_simp
  ring

lemma integrable_hydrogenDensity {Z : ℝ} (hZ : 0 < Z) (R : R3) :
    Integrable (hydrogenDensity Z R) :=
  Integrable.of_integral_ne_zero (by rw [integral_hydrogenDensity hZ R]; exact one_ne_zero)

/-- The Coulomb expectation of normalized hydrogen at any nuclear position. -/
theorem integral_hydrogenDensity_div_dist {Z : ℝ} (hZ : 0 < Z) (R : R3) :
    (∫ x, hydrogenDensity Z R x / ‖x - R‖) = Z := by
  let f := fun r : ℝ => exp (-(2 * Z * r)) / r
  have heq (x : R3) : hydrogenDensity Z R x / ‖x - R‖ = Z ^ 3 / π * f ‖x - R‖ := by
    unfold hydrogenDensity f
    ring
  simp_rw [heq]
  rw [integral_const_mul, integral_sub_right_eq_self (fun x : R3 => f ‖x‖) R,
    integral_radial_fin_three]
  have hrad : (∫ r in Ioi (0 : ℝ), r ^ 2 * f r) = 1 / (2 * Z) ^ 2 := by
    have h := integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := 2 * Z) (by norm_num) (by positivity)
    norm_num [rpow_natCast, Gamma_nat_eq_factorial] at h
    convert h using 1
    · apply setIntegral_congr_fun measurableSet_Ioi
      intro r hr
      dsimp [f]
      field_simp
    · ring
  rw [hrad]
  field_simp
  ring

/-- Exponential moments about the nucleus, with their exact value below the decay threshold. -/
theorem integral_hydrogenDensity_exp {Z α : ℝ} (hα : α < 2 * Z) (R : R3) :
    (∫ x, exp (α * ‖x - R‖) * hydrogenDensity Z R x) = 8 * Z ^ 3 / (2 * Z - α) ^ 3 := by
  have heq (x : R3) : exp (α * ‖x - R‖) * hydrogenDensity Z R x =
      Z ^ 3 / π * exp (-((2 * Z - α) * ‖x - R‖)) := by
    rw [hydrogenDensity, mul_left_comm, ← exp_add]
    congr 2
    ring
  simp_rw [heq]
  rw [integral_const_mul, integral_sub_right_eq_self (fun x : R3 => exp (-((2 * Z - α) * ‖x‖))) R,
    integral_exp_neg_mul_norm (sub_pos.mpr hα)]
  field_simp

theorem integrable_hydrogenDensity_exp {Z α : ℝ} (hZ : 0 < Z) (hα : α < 2 * Z) (R : R3) :
    Integrable (fun x => exp (α * ‖x - R‖) * hydrogenDensity Z R x) :=
  Integrable.of_integral_ne_zero (by rw [integral_hydrogenDensity_exp hα]; positivity)

lemma hydrogenDensity_pos {Z : ℝ} (hZ : 0 < Z) (R x : R3) : 0 < hydrogenDensity Z R x := by
  unfold hydrogenDensity; positivity

/-- `ρ` is differentiable away from the nucleus. -/
lemma differentiableAt_hydrogenDensity (Z : ℝ) (R : R3) {x : R3} (hx : x ≠ R) :
    DifferentiableAt ℝ (hydrogenDensity Z R) x := by
  unfold hydrogenDensity
  have h : DifferentiableAt ℝ (fun y : R3 => ‖y - R‖) x :=
    DifferentiableAt.norm ℝ (differentiableAt_id.sub_const R) (sub_ne_zero.mpr hx)
  exact (((h.const_mul (2 * Z)).neg).exp).const_mul _

/-- **The density cusp of hydrogen**: `ρ̄_R'(0⁺) = -2Z ρ(R)`. -/
theorem hasDerivWithinAt_sphericalAvg_hydrogenDensity (Z : ℝ) (R : R3) :
    HasDerivWithinAt (sphericalAvg (hydrogenDensity Z R) R) (-2 * Z * hydrogenDensity Z R R)
      (Ici 0) 0 := by
  have heq : sphericalAvg (hydrogenDensity Z R) R = fun r => Z ^ 3 / π * exp (-(2 * Z * |r|)) :=
    funext fun r => sphericalAvg_radial (fun s => Z ^ 3 / π * exp (-(2 * Z * s))) R r
  rw [heq]
  have := hasDerivWithinAt_exp_neg_abs (Z ^ 3 / π) (2 * Z)
  simpa [hydrogenDensity, mul_comm, mul_left_comm, mul_assoc] using this

/-! ### The cusp condition at a Coulomb centre -/

/-- The Laplacian of a `C²` function is continuous on an open set. -/
lemma continuousOn_laplacian {ψ : R3 → ℝ} {U : Set R3} (hU : IsOpen U)
    (hψ : ContDiffOn ℝ 2 ψ U) : ContinuousOn (Δ ψ : R3 → ℝ) U := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  have h : ContinuousOn (iteratedFDeriv ℝ 2 ψ) U :=
    (hψ.continuousOn_iteratedFDerivWithin (m := 2) le_rfl hU.uniqueDiffOn).congr
      fun x hx => (iteratedFDerivWithin_of_isOpen 2 hU hx).symm
  refine continuousOn_finsetSum _ fun i _ => ?_
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => R3) ℝ _).continuous.comp_continuousOn h

/-- **The cusp condition at a Coulomb centre** (blueprint `thm:cusp-3d`). Let `ψ` be continuous at
`x₀` and `C²` on the punctured ball `B_a(x₀) \ {x₀}`. If `-(1/2μ) Δψ + (q/|x - x₀|) ψ` is bounded
there and `r² ψ̄'(r) → 0`, then the spherical average `ψ̄` about `x₀` has right derivative
`μ q ψ(x₀)` at `0`. -/
theorem cusp_of_schrodinger {a μ q : ℝ} (ha : 0 < a) (hμ : μ ≠ 0) {x₀ : R3} {ψ : R3 → ℝ}
    (hψ0 : ContinuousAt ψ x₀) (hψ : ContDiffOn ℝ 2 ψ (ball x₀ a \ {x₀}))
    (hF : ∃ C, ∀ x ∈ ball x₀ a \ {x₀},
      |-(1 / (2 * μ)) * (Δ ψ : R3 → ℝ) x + q / ‖x - x₀‖ * ψ x| ≤ C)
    (h2 : Tendsto (fun r : ℝ => r ^ 2 * deriv (sphericalAvg ψ x₀) r) (𝓝[>] 0) (𝓝 0)) :
    HasDerivWithinAt (sphericalAvg ψ x₀) (μ * q * ψ x₀) (Ici 0) 0 := by
  obtain ⟨C, hC⟩ := hF
  have hU : IsOpen (ball x₀ a \ {x₀}) := isOpen_ball.sdiff isClosed_singleton
  have hc : ∀ᶠ y in 𝓝[≠] x₀, ContinuousAt ψ y := by
    filter_upwards [sdiff_mem_nhdsWithin_compl (ball_mem_nhds x₀ ha) {x₀}] with y hy
    exact hψ.continuousOn.continuousAt (hU.mem_nhds hy)
  have hΔ := continuousOn_laplacian hU hψ
  have hbound : ∀ r ∈ Ioo 0 a,
      ‖deriv (deriv (sphericalAvg ψ x₀)) r + (2 / r) • deriv (sphericalAvg ψ x₀) r -
        (2 * μ * q / r) • sphericalAvg ψ x₀ r‖ ≤ 2 * |μ| * C := by
    intro r hr
    set p : sphere (0 : R3) 1 → R3 := fun ω => x₀ + r • (ω : R3)
    have hp : ∀ ω, p ω ∈ ball x₀ a \ {x₀} := fun ω => add_smul_mem_punctured hr ω
    have hpn : ∀ ω, ‖p ω - x₀‖ = r := fun ω => by
      simp only [p, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr.1,
        norm_eq_of_mem_sphere, mul_one]
    have hi1 : Integrable (fun ω => (Δ ψ : R3 → ℝ) (p ω)) (sphereMeasure R3) :=
      integrable_of_continuous_sphere (hΔ.comp_continuous (by fun_prop) hp)
    have hi2 : Integrable (fun ω => ψ (p ω)) (sphereMeasure R3) :=
      integrable_of_continuous_sphere (hψ.continuousOn.comp_continuous (by fun_prop) hp)
    have hlap := sphericalAvg_laplacian hψ hr
    rw [finrank_R3] at hlap
    have heq : deriv (deriv (sphericalAvg ψ x₀)) r + (2 / r) • deriv (sphericalAvg ψ x₀) r -
        (2 * μ * q / r) • sphericalAvg ψ x₀ r =
        ∫ ω, (Δ ψ : R3 → ℝ) (p ω) - (2 * μ * q / r) * ψ (p ω) ∂sphereMeasure R3 := by
      rw [integral_sub hi1 (hi2.const_mul _), integral_const_mul]
      have : ((3 : ℕ) : ℝ) - 1 = 2 := by norm_num
      rw [this] at hlap
      change _ = sphericalAvg (Δ ψ) x₀ r - (2 * μ * q / r) * sphericalAvg ψ x₀ r
      rw [hlap]; simp [smul_eq_mul]
    rw [heq]
    have hb : ∀ ω : sphere (0 : R3) 1,
        ‖(Δ ψ : R3 → ℝ) (p ω) - (2 * μ * q / r) * ψ (p ω)‖ ≤ 2 * |μ| * C := by
      intro ω
      have h := hC (p ω) (hp ω)
      rw [hpn] at h
      have hr0 : r ≠ 0 := hr.1.ne'
      have : (Δ ψ : R3 → ℝ) (p ω) - (2 * μ * q / r) * ψ (p ω) =
          (-2 * μ) * (-(1 / (2 * μ)) * (Δ ψ : R3 → ℝ) (p ω) + q / r * ψ (p ω)) := by
        field_simp; ring
      rw [this, Real.norm_eq_abs, abs_mul, show |(-2 : ℝ) * μ| = 2 * |μ| by
        rw [abs_mul]; norm_num]
      exact mul_le_mul_of_nonneg_left h (by positivity)
    simpa using norm_integral_le_of_norm_le_const (μ := sphereMeasure R3) (Eventually.of_forall hb)
  have h := radial_cusp ha (continuousWithinAt_sphericalAvg_zero hψ0 hc)
    (contDiffOn_sphericalAvg hψ) (by simpa [smul_eq_mul] using h2) ⟨_, hbound⟩
  simpa [smul_eq_mul, sphericalAvg_zero] using h

end QM.Schrodinger.Kato
