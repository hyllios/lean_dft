/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.Dispersion.HydrogenPair
import QM.Dispersion.HydrogenLocalization

/-!
# Dirichlet energy of the hydrogen dipole trial

In the two scaled radii the angular-momentum-one energy contains two radial
derivatives and two centrifugal terms. All four are squares of polynomials
for the hydrogen-pair trial, whose monomials vanish on both axes.

## Main results

* `dipolePairRadialGap` bounds the smooth two-coordinate dipole form below by 3/4 of its mass.
* `dipolePair_resolvent_certificate` gives the conditional upper endpoint 6.49918.
* `trial_radial_energy` evaluates the four terms of the uncut radial energy.
* `tendsto_localized_radial_energy` gives the same coefficient for expanding cutoffs.
* `tendsto_scaled_radial_energy_error` controls the first radial moment of the cutoff error.
-/

namespace QM.Dispersion.HydrogenPair

open MeasureTheory Set Real Filter
open scoped Topology

local notation "ν" => (Measure.prod (volume.restrict (Ioi (0 : ℝ))) (volume.restrict (Ioi (0 : ℝ))))

private def lowerLeft (a : Term) : Term := { a with left := a.left - 1 }
private def lowerRight (a : Term) : Term := { a with right := a.right - 1 }
private def diffLeft (a : Term) : Term := { lowerLeft a with coeff := a.coeff * a.left }
private def diffRight (a : Term) : Term := { lowerRight a with coeff := a.coeff * a.right }

private lemma amplitude_cons (a : Term) (p : Poly) (x : ℝ × ℝ) :
    amplitude (a :: p) x = a.value x / denominator + amplitude p x := by
  simp [amplitude, add_div]

private lemma partials (p : Poly) (t s : ℝ) :
    HasDerivAt (fun u => amplitude p (u,s)) (amplitude (p.map diffLeft) (t,s)) t ∧
    HasDerivAt (fun u => amplitude p (t,u)) (amplitude (p.map diffRight) (t,s)) s := by
  induction p with
  | nil => simp [amplitude, hasDerivAt_const]
  | cons a p ih =>
    simp only [amplitude_cons, List.map_cons]
    constructor
    · apply HasDerivAt.add _ ih.1
      convert (((hasDerivAt_pow a.left t).const_mul (a.coeff : ℝ)).mul_const
        (s ^ a.right)).div_const (denominator : ℝ) using 1 <;>
        simp [Term.value, diffLeft, lowerLeft]; ring
    · apply HasDerivAt.add _ ih.2
      convert ((hasDerivAt_pow a.right s).const_mul ((a.coeff : ℝ) * t ^ a.left)).div_const
        (denominator : ℝ) using 1 <;> simp [Term.value, diffRight, lowerRight]; ring

private lemma centrifugal (p : Poly) (hp : ∀ a ∈ p, 0 < a.left ∧ 0 < a.right)
    (t s : ℝ) :
    amplitude p (t,s) = t * amplitude (p.map lowerLeft) (t,s) ∧
    amplitude p (t,s) = s * amplitude (p.map lowerRight) (t,s) := by
  induction p with
  | nil => simp [amplitude]
  | cons a p ih =>
    obtain ⟨hl, hr⟩ := hp a (by simp)
    obtain ⟨il, ir⟩ := ih (fun b hb => hp b (by simp [hb]))
    have l : t ^ a.left = t ^ (a.left - 1) * t := by
      rw [← pow_succ]; congr 1; omega
    have r : s ^ a.right = s ^ (a.right - 1) * s := by
      rw [← pow_succ]; congr 1; omega
    simp only [List.map_cons, amplitude_cons, Term.value, lowerLeft, lowerRight]
    constructor
    · rw [il, l]; ring
    · rw [ir, r]; ring

/-- Trial amplitude after removing its linear dipole zero in one radius. -/
def trialRadialQuotient (first : Bool) : Poly :=
  if first then trial.map lowerLeft else trial.map lowerRight

theorem trialRadialQuotient_spec (t s : ℝ) :
    amplitude trial (t,s) = t*amplitude (trialRadialQuotient true) (t,s) ∧
    amplitude trial (t,s) = s*amplitude (trialRadialQuotient false) (t,s) :=
  centrifugal trial (by decide +kernel) t s

private noncomputable def density (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  ((deriv (fun u => f (u,x.2)) x.1)^2 + (deriv (fun u => f (x.1,u)) x.2)^2 +
    2 * (f x / x.1)^2 + 2 * (f x / x.2)^2) * (radialWeight x.1 * radialWeight x.2)

/-- Shifted atomic Dirichlet form after angular integration in the dipole channel.
The two radii are scaled by two, and each angular Laplacian has eigenvalue two. -/
noncomputable def dipoleRadialEnergy (f : ℝ × ℝ → ℝ) : ℝ :=
  (4 / 3 : ℝ) * ∫ x, density f x ∂ν

private lemma positive_radii : ∀ᵐ x : ℝ × ℝ ∂ν, 0 < x.1 ∧ 0 < x.2 := by
  have hm : MeasurableSet (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := measurableSet_Ioi.prod measurableSet_Ioi
  apply (Measure.ae_prod_iff_ae_ae (p := fun x : ℝ × ℝ =>
    x.1 ∈ Ioi (0 : ℝ) ∧ x.2 ∈ Ioi (0 : ℝ)) hm).2
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  exact ⟨ht, hs⟩

/-- Product radial mass density before the angular normalization by 2/3. -/
noncomputable def pairRadialMassDensity (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  f x ^ 2 * radialWeight x.1 * radialWeight x.2

/-- Single-coordinate dipole energy density with the singular radial factors cancelled. -/
noncomputable def sliceEnergyDensity (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  exp (-t) * (t^2 * deriv f t^2 + 2 * f t^2)

private lemma weightedSliceGap {c : ℝ} (hc : 0 < c) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hm : IntegrableOn (fun t => f t^2 * radialWeight t * c) (Ioi 0))
    (he : IntegrableOn (fun t => sliceEnergyDensity f t * c) (Ioi 0)) :
    3/8 * (∫ t in Ioi 0, f t^2 * radialWeight t * c) ≤
      ∫ t in Ioi 0, sliceEnergyDensity f t * c := by
  have H := dipoleRadialGap_Ioi hf ((integrable_mul_const_iff hc.ne'.isUnit _).mp hm)
    ((integrable_mul_const_iff hc.ne'.isUnit _).mp he)
  rw [integral_mul_const, integral_mul_const, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right H hc.le

/-- The gap of the two-coordinate dipole Dirichlet form is at least 3/4 on
smooth finite-energy functions. Each positive radial coordinate contributes 3/8. -/
theorem dipolePairRadialGap {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hm : Integrable (pairRadialMassDensity f) ν)
    (hl : Integrable (fun x => sliceEnergyDensity (fun t => f (t,x.2)) x.1 * radialWeight x.2) ν)
    (hr : Integrable (fun x => sliceEnergyDensity (fun s => f (x.1,s)) x.2 * radialWeight x.1) ν) :
    3/4 * ((2/3 : ℝ) * ∫ x, pairRadialMassDensity f x ∂ν) ≤ dipoleRadialEnergy f := by
  let leftEnergy (x : ℝ × ℝ) := sliceEnergyDensity (fun t => f (t,x.2)) x.1 * radialWeight x.2
  let rightEnergy (x : ℝ × ℝ) := sliceEnergyDensity (fun s => f (x.1,s)) x.2 * radialWeight x.1
  have weight_pos {t : ℝ} (ht : t ∈ Ioi (0 : ℝ)) : 0 < radialWeight t := by
    change 0 < t at ht
    unfold radialWeight
    positivity
  have left : 3/8 * (∫ x, pairRadialMassDensity f x ∂ν) ≤ ∫ x, leftEnergy x ∂ν := by
    rw [integral_prod_symm _ hm, integral_prod_symm _ hl, ← integral_const_mul]
    apply integral_mono_ae (hm.integral_prod_right.const_mul _) hl.integral_prod_right
    filter_upwards [hm.prod_left_ae, hl.prod_left_ae, ae_restrict_mem measurableSet_Ioi] with s hms hes hs
    exact weightedSliceGap (weight_pos hs) (hf.comp (contDiff_id.prodMk contDiff_const)) hms hes
  have right : 3/8 * (∫ x, pairRadialMassDensity f x ∂ν) ≤ ∫ x, rightEnergy x ∂ν := by
    rw [integral_prod _ hm, integral_prod _ hr, ← integral_const_mul]
    apply integral_mono_ae (hm.integral_prod_left.const_mul _) hr.integral_prod_left
    filter_upwards [hm.prod_right_ae, hr.prod_right_ae, ae_restrict_mem measurableSet_Ioi] with t hmt het ht
    have swapMass (s : ℝ) : pairRadialMassDensity f (t,s) = f (t,s)^2 * radialWeight s * radialWeight t :=
      mul_right_comm ..
    simp_rw [swapMass] at hmt ⊢
    exact weightedSliceGap (weight_pos ht) (hf.comp (contDiff_const.prodMk contDiff_id)) hmt het
  have heq : (fun x => (2 : ℝ) * density f x) =ᵐ[ν] fun x => leftEnergy x + rightEnergy x := by
    filter_upwards [positive_radii] with x hx
    obtain ⟨ht, hs⟩ := hx
    change 0 < x.1 at ht
    change 0 < x.2 at hs
    dsimp only [density, leftEnergy, rightEnergy, sliceEnergyDensity,radialWeight]
    field_simp [ht.ne',hs.ne']; ring
  have H := integral_congr_ae heq
  rw [integral_const_mul, integral_add hl hr] at H
  unfold dipoleRadialEnergy
  linarith only [left, right, H]

/-- Numerical enclosure once a symmetric realization of the dipole-pair operator
has the pair gap and realizes the computed trial pairing and residual norm. -/
theorem dipolePair_resolvent_certificate {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {S : Submodule ℝ H} (L : S →ₗ[ℝ] H)
    (hs : ∀ a b : S, inner ℝ (L a) (b : H) = inner ℝ (a : H) (L b))
    (hgap : ∀ a : S, (3/4 : ℝ) * ‖(a : H)‖^2 ≤ inner ℝ (L a) (a : H))
    (u v : S) (horth : inner ℝ (L (u-v)) (v : H) = 0)
    (hv : inner ℝ (L u) (v : H) = (pairing source trial : ℝ))
    (hr : ‖L (u-v)‖^2 = (pairing residual residual : ℝ)) :
    (6313807/971504 : ℝ) ≤ inner ℝ (L u) (u : H) ∧
      inner ℝ (L u) (u : H) < 649918/100000 := by
  let T := (1/2 : ℝ) • L
  have ht (a : S) : T a = (1/2 : ℝ) • L a := rfl
  have symm (a b : S) : inner ℝ (T a) (b : H) = inner ℝ (a : H) (T b) := by
    rw [ht, ht, real_inner_smul_left, real_inner_smul_right, hs]
  have gap (a : S) : (3/8 : ℝ) * ‖(a : H)‖^2 ≤ inner ℝ (T a) (a : H) := by
    rw [ht, real_inner_smul_left]
    linarith only [hgap a]
  have orth : inner ℝ (T (u-v)) (v : H) = 0 := by rw [ht, real_inner_smul_left, horth, mul_zero]
  obtain ⟨lo, hi⟩ := reduced_resolvent_enclosure T symm gap u v orth
  have trialVal : inner ℝ (L u) (v : H) = 6313807/971504 := by
    rw [hv, hydrogenPair_trial_certificate.1]; norm_num
  have residualVal : ‖L (u-v)‖^2 = 246989335/1858145668344 := by
    rw [hr, hydrogenPair_trial_certificate.2.2.1]; norm_num
  simp only [ht, real_inner_smul_left, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    trialVal, residualVal] at lo hi
  constructor <;> linarith only [lo, hi]

private noncomputable def squares (p : Poly) (x : ℝ × ℝ) : ℝ :=
  amplitude p x * amplitude p x * (radialWeight x.1 * radialWeight x.2)

private lemma trial_sq_integrable (g : Term → Term)
    (h : pairing (trial.map g) (trial.map g) ≠ 0) : Integrable (squares (trial.map g)) ν := by
  apply Integrable.of_integral_ne_zero
  intro hz
  have he := integral_amplitude_mul (trial.map g) (trial.map g)
  change (2 / 3 : ℝ) * (∫ x, squares (trial.map g) x ∂ν) = _ at he
  rw [hz, mul_zero] at he
  exact h (by exact_mod_cast he.symm)

private lemma trial_density_eq : density (amplitude trial) =ᵐ[ν] fun x => squares (trial.map diffLeft) x +
    squares (trial.map diffRight) x + 2 * squares (trial.map lowerLeft) x +
    2 * squares (trial.map lowerRight) x := by
  have hp : ∀ a ∈ trial, 0 < a.left ∧ 0 < a.right := by decide +kernel
  filter_upwards [positive_radii] with x hx
  obtain ⟨dt, ds⟩ := partials trial x.1 x.2
  obtain ⟨ht, hs⟩ := centrifugal trial hp x.1 x.2
  change 0 < x.1 ∧ 0 < x.2 at hx
  have et : amplitude trial x / x.1 = _ := (div_eq_iff hx.1.ne').2 (ht.trans (mul_comm ..))
  have es : amplitude trial x / x.2 = _ := (div_eq_iff hx.2.ne').2 (hs.trans (mul_comm ..))
  unfold density
  rw [dt.deriv, ds.deriv, et, es]
  unfold squares
  ring

/-- The uncut sixteen-term trial costs exactly its source pairing in the radial
Dirichlet form, with both derivative and centrifugal contributions included. -/
theorem trial_radial_energy : dipoleRadialEnergy (amplitude trial) = 6313807 / 971504 := by
  have hL := trial_sq_integrable diffLeft (by decide +kernel)
  have hR := trial_sq_integrable diffRight (by decide +kernel)
  have hA := trial_sq_integrable lowerLeft (by decide +kernel)
  have hB := trial_sq_integrable lowerRight (by decide +kernel)
  unfold dipoleRadialEnergy
  rw [integral_congr_ae trial_density_eq]
  rw [integral_add (f := fun x => squares (trial.map diffLeft) x + squares (trial.map diffRight) x +
      2 * squares (trial.map lowerLeft) x) ((hL.add hR).add (hA.const_mul 2)) (hB.const_mul 2),
    integral_add (f := fun x => squares (trial.map diffLeft) x + squares (trial.map diffRight) x)
      (hL.add hR) (hA.const_mul 2), integral_add hL hR,
    integral_const_mul, integral_const_mul]
  have mom (g : Term → Term) := integral_amplitude_mul (trial.map g) (trial.map g)
  change ∀ g : Term → Term, (2 / 3 : ℝ) * (∫ x, squares (trial.map g) x ∂ν) = _ at mom
  have cert : 2 * (pairing (trial.map diffLeft) (trial.map diffLeft) +
    pairing (trial.map diffRight) (trial.map diffRight) +
    2 * pairing (trial.map lowerLeft) (trial.map lowerLeft) +
    2 * pairing (trial.map lowerRight) (trial.map lowerRight)) = 6313807 / 971504 := by decide +kernel
  have hc := congrArg (fun r : ℚ => (r : ℝ)) cert
  push_cast at hc
  linarith [mom diffLeft, mom diffRight, mom lowerLeft, mom lowerRight]

private noncomputable def cut (R t : ℝ) : ℝ := hydrogenCutoff R (t / 2)

private lemma smooth_cut (R : ℝ) : ContDiff ℝ 1 (cut R) :=
  (contDiff_hydrogenCutoff R).comp (contDiff_id.div_const 2)

/-- The cutoff takes physical radii as arguments, while the trial polynomial uses
twice those radii. -/
noncomputable def localizedRadialTrial (R : ℝ) (x : ℝ × ℝ) : ℝ :=
  cut R x.1 * cut R x.2 * amplitude trial x

private lemma continuous_amp (p : Poly) : Continuous (amplitude p) := by
  induction p with
  | nil => exact (continuous_const : Continuous (fun _ : ℝ × ℝ => (0 : ℝ) / denominator))
  | cons a p ih =>
    change Continuous (fun x => amplitude (a :: p) x)
    simp_rw [fun x => amplitude_cons a p x]
    exact (by unfold Term.value; fun_prop : Continuous (fun x => a.value x / denominator)).add ih

private lemma cut_partials (R : ℝ) (x : ℝ × ℝ) :
    deriv (fun u => localizedRadialTrial R (u,x.2)) x.1 =
      deriv (cut R) x.1 * cut R x.2 * amplitude trial x +
      cut R x.1 * cut R x.2 * amplitude (trial.map diffLeft) x ∧
    deriv (fun u => localizedRadialTrial R (x.1,u)) x.2 =
      cut R x.1 * deriv (cut R) x.2 * amplitude trial x +
      cut R x.1 * cut R x.2 * amplitude (trial.map diffRight) x := by
  have hc := (smooth_cut R).differentiable (by simp)
  obtain ⟨hl, hr⟩ := partials trial x.1 x.2
  exact ⟨(((hc x.1).hasDerivAt.mul_const (cut R x.2)).mul hl).deriv,
    (((hc x.2).hasDerivAt.const_mul (cut R x.1)).mul hr).deriv⟩

private lemma measurable_cut_density (R : ℝ) : Measurable (density (localizedRadialTrial R)) := by
  have hc := (smooth_cut R).continuous
  have hd := (smooth_cut R).continuous_deriv_one
  have hm (p : Poly) := (continuous_amp p).measurable
  change Measurable (fun x => density (localizedRadialTrial R) x)
  simp only [density, fun x => (cut_partials R x).1, fun x => (cut_partials R x).2]
  simp only [localizedRadialTrial, radialWeight]
  fun_prop

private lemma cut_abs (R t : ℝ) : |cut R t| ≤ 1 := by
  unfold cut hydrogenCutoff
  rw [abs_of_nonneg (QM.Schrodinger.Kato.cutoff_nonneg _)]
  exact QM.Schrodinger.Kato.cutoff_le_one _

private lemma cutoff_term_sq {a b d v u M : ℝ}
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hd : |d| ≤ M) :
    (d * b * v + a * b * u)^2 ≤ 2 * M^2 * v^2 + 2 * u^2 := by
  have hb' : b^2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg b) hb 2
  have ha' : a^2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg a) ha 2
  have hd' : d^2 ≤ M^2 := by simpa using pow_le_pow_left₀ (abs_nonneg d) hd 2
  have hv := mul_le_mul_of_nonneg_right
    (mul_le_mul hd' hb' (sq_nonneg _) (sq_nonneg _)) (sq_nonneg v)
  have hu := mul_le_mul_of_nonneg_right
    (mul_le_mul ha' hb' (sq_nonneg _) zero_le_one) (sq_nonneg u)
  nlinarith only [hv, hu, sq_nonneg (d*b*v-a*b*u)]

private lemma density_bound {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ R > 0, ∀ t, |deriv (hydrogenCutoff R) t| ≤ M / R)
    {R : ℝ} (hR : 1 ≤ R) (x : ℝ × ℝ) :
    ‖density (localizedRadialTrial R) x‖ ≤ 4 * M^2 * squares trial x + 2 * density (amplitude trial) x := by
  have hpos : 0 < R := by linarith
  have slope (t : ℝ) : |deriv (cut R) t| ≤ M := by
    have hh := (((contDiff_hydrogenCutoff R).differentiable (by simp) (t/2)).hasDerivAt.comp t
      ((hasDerivAt_id t).div_const 2)).deriv
    change |deriv (hydrogenCutoff R ∘ fun u : ℝ => u / 2) t| ≤ M
    simp only [id_eq] at hh
    rw [hh, abs_mul]
    have h := (hbound R hpos (t/2)).trans (div_le_self hM hR)
    norm_num
    linarith
  have hl := cutoff_term_sq (v := amplitude trial x) (u := amplitude (trial.map diffLeft) x)
    (cut_abs R x.1) (cut_abs R x.2) (slope x.1)
  have hr := cutoff_term_sq (v := amplitude trial x) (u := amplitude (trial.map diffRight) x)
    (cut_abs R x.2) (cut_abs R x.1) (slope x.2)
  have hab : |cut R x.1 * cut R x.2| ≤ 1 := by
    rw [abs_mul]; simpa using mul_le_mul (cut_abs R x.1) (cut_abs R x.2) (abs_nonneg _) zero_le_one
  have ang (t : ℝ) : (localizedRadialTrial R x / t)^2 ≤ (amplitude trial x / t)^2 := by
    rw [localizedRadialTrial, mul_div_assoc, mul_pow]
    exact (mul_le_mul_of_nonneg_right (by simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) hab 2)
      (sq_nonneg (amplitude trial x / t))).trans_eq (one_mul _)
  have hw : 0 ≤ radialWeight x.1 * radialWeight x.2 := by unfold radialWeight; positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (by unfold density; positivity)]
  unfold density squares
  rw [(cut_partials R x).1, (cut_partials R x).2,
    (partials trial x.1 x.2).1.deriv, (partials trial x.1 x.2).2.deriv]
  have h := mul_le_mul_of_nonneg_right (add_le_add (add_le_add hl hr)
    (add_le_add (mul_le_mul_of_nonneg_left (ang x.1) (by norm_num : (0:ℝ) ≤ 2))
      (mul_le_mul_of_nonneg_left (ang x.2) (by norm_num : (0:ℝ) ≤ 2)))) hw
  nlinarith only [h, mul_nonneg (sq_nonneg (amplitude trial x / x.1)) hw,
    mul_nonneg (sq_nonneg (amplitude trial x / x.2)) hw]

private lemma density_eq_inside {R : ℝ} (hR : 0 < R) (x : ℝ × ℝ)
    (ht : 4*x.1 < R) (hs : 4*x.2 < R) :
    density (localizedRadialTrial R) x = density (amplitude trial) x := by
  have eq1 (z : ℝ) (hz : 4*z < R) : cut R =ᶠ[𝓝 z] fun _ => 1 := by
    filter_upwards [eventually_lt_nhds (show z < R/4 by linarith)] with u hu
    exact hydrogenCutoff_one hR (by linarith : u / 2 ≤ R/8)
  have a := eq1 x.1 ht
  have b := eq1 x.2 hs
  unfold density
  rw [(cut_partials R x).1, (cut_partials R x).2,
    (partials trial x.1 x.2).1.deriv, (partials trial x.1 x.2).2.deriv]
  simp only [localizedRadialTrial,
    a.eq_of_nhds, b.eq_of_nhds, a.deriv_eq, b.deriv_eq, deriv_const, zero_mul,
    mul_zero, one_mul, zero_add]

/-- Both cutoff derivatives are included in the radial Dirichlet form.
Localization preserves the leading dipole-channel kinetic coefficient. -/
theorem tendsto_localized_radial_energy :
    Tendsto (fun R : ℝ => dipoleRadialEnergy (localizedRadialTrial R)) atTop
      (𝓝 (6313807 / 971504 : ℝ)) := by
  rw [← trial_radial_energy]
  change Tendsto (fun R : ℝ => (4/3 : ℝ) * ∫ x, density (localizedRadialTrial R) x ∂ν)
    atTop (𝓝 ((4/3 : ℝ) * ∫ x, density (amplitude trial) x ∂ν))
  apply Filter.Tendsto.const_mul
  obtain ⟨M, hM, hbound⟩ := hydrogenCutoff_slope_bound
  apply tendsto_integral_filter_of_dominated_convergence
    (fun x => 4 * M^2 * squares trial x + 2 * density (amplitude trial) x)
  · exact Eventually.of_forall fun R => (measurable_cut_density R).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    exact ae_of_all _ (density_bound hM hbound hR)
  · have ha : Integrable (squares trial) ν := by
      simpa using trial_sq_integrable id (by decide +kernel)
    have he : Integrable (density (amplitude trial)) ν := by
      apply Integrable.of_integral_ne_zero
      intro h
      have ht := trial_radial_energy
      change (4 / 3 : ℝ) * (∫ x, density (amplitude trial) x ∂ν) = _ at ht
      rw [h] at ht
      norm_num at ht
    exact (ha.const_mul _).add (he.const_mul _)
  · apply ae_of_all
    intro x
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_gt_atTop (4*x.1),
      eventually_gt_atTop (4*x.2)] with R hR ht hs
    exact (density_eq_inside hR x ht hs).symm

private lemma radial_first_moment (p : Poly) :
    Integrable (fun x : ℝ × ℝ => (x.1 + x.2) * squares p x) ν := by
  let m (i : ℕ) (r : ℝ) := r^i * radialWeight r
  have hm (i : ℕ) : IntegrableOn (m i) (Ioi 0) :=
    .of_integral_ne_zero ((hydrogenRadialMoment i).trans_ne (by positivity))
  let F (a b : Term) (x : ℝ × ℝ) := (x.1+x.2) *
    (a.value x * b.value x * (radialWeight x.1 * radialWeight x.2))
  have hi (a b : Term) : Integrable (F a b) ν := by
    let i := a.left + b.left
    let j := a.right + b.right
    apply ((((hm (i+1)).mul_prod (hm j)).add ((hm i).mul_prod (hm (j+1)))).const_mul
      ((a.coeff : ℝ)*b.coeff)).congr
    filter_upwards with x
    simp only [Pi.add_apply,F,m,i,j,Term.value,pow_succ,pow_add]; ring
  have hs (P : Poly) (f : Term → ℝ × ℝ → ℝ) (hf : ∀ a, Integrable (f a) ν) :
      Integrable (fun x => (P.map fun a => f a x).sum) ν := by
    induction P with
    | nil => simp
    | cons a P ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (hf a).add ih
  apply ((hs p _ fun a => hs p (F a) (hi a)).div_const ((denominator : ℝ)^2)).congr
  filter_upwards with x
  simp only [squares,amplitude,F,List.sum_map_mul_left,List.sum_map_mul_right]
  ring

/-- The error of the cutoff dipole Dirichlet energy is little-o of the inverse
separation. Multiplying the tail by R costs only one radial moment. -/
theorem tendsto_scaled_radial_energy_error :
    Tendsto (fun R : ℝ => R * (dipoleRadialEnergy (localizedRadialTrial R) -
      6313807/971504)) atTop (𝓝 0) := by
  obtain ⟨M,hM,hbound⟩ := hydrogenCutoff_slope_bound
  let d := density (amplitude trial)
  let c (R : ℝ) := density (localizedRadialTrial R)
  let w (x : ℝ × ℝ) := x.1 + x.2
  have hd : Integrable d ν := by
    apply Integrable.of_integral_ne_zero
    intro hz
    have H := trial_radial_energy
    change 4/3 * (∫ x, d x ∂ν) = _ at H
    rw [hz] at H; norm_num at H
  have ha : Integrable (squares trial) ν := by
    simpa using trial_sq_integrable id (by decide +kernel)
  have hc {R : ℝ} (hR : 1 ≤ R) : Integrable (c R) ν :=
    ((ha.const_mul (4*M^2)).add (hd.const_mul 2)).mono'
      (measurable_cut_density R).aestronglyMeasurable (ae_of_all _ (density_bound hM hbound hR))
  have hwd : Integrable (fun x => w x * d x) ν := by
    have derivatives := (radial_first_moment (trial.map diffLeft)).add (radial_first_moment (trial.map diffRight))
    have left := (radial_first_moment (trial.map lowerLeft)).const_mul 2
    have right := (radial_first_moment (trial.map lowerRight)).const_mul 2
    apply ((derivatives.add left).add right).congr
    filter_upwards [trial_density_eq] with x hx
    simp only [Pi.add_apply, d, w]; rw [hx]; ring
  let B (x : ℝ × ℝ) := 4 * (w x * squares trial x * (4*M^2) + 3 * (w x * d x))
  have hi : Integrable B ν :=
    (((radial_first_moment trial).mul_const _).add (hwd.const_mul _)).const_mul _
  have hlim : Tendsto (fun R : ℝ => ∫ x, R * (c R x - d x) ∂ν) atTop (𝓝 (∫ _ : ℝ × ℝ, (0:ℝ) ∂ν)) := by
    apply tendsto_integral_filter_of_dominated_convergence B
    · exact Eventually.of_forall fun R => ((measurable_cut_density R).aestronglyMeasurable.sub
        hd.aestronglyMeasurable).const_mul R
    · filter_upwards [eventually_ge_atTop (1:ℝ)] with R hR
      filter_upwards [positive_radii] with x hx
      have hw : 0 ≤ w x := add_nonneg hx.1.le hx.2.le
      have hdx : 0 ≤ d x := by dsimp [d,density,radialWeight]; positivity
      have hs : 0 ≤ squares trial x := by
        unfold squares
        exact mul_nonneg (mul_self_nonneg _) (by unfold radialWeight; positivity)
      by_cases inside : 4*x.1 < R ∧ 4*x.2 < R
      · rw [show c R x = d x from density_eq_inside (by linarith) x inside.1 inside.2,sub_self,mul_zero,norm_zero]
        dsimp only [B]; positivity
      · have tail : R ≤ 4*w x := by
          dsimp only [w]
          by_contra! h
          exact inside ⟨by linarith only [h, hx.2], by linarith only [h, hx.1]⟩
        have hcBound : ‖c R x‖ ≤ 4*M^2*squares trial x + 2*d x := density_bound hM hbound hR x
        have hnorm := (norm_sub_le (c R x) (d x)).trans (add_le_add hcBound (le_of_eq (show ‖d x‖ = d x from Real.norm_of_nonneg hdx)))
        rw [norm_mul, Real.norm_of_nonneg (zero_le_one.trans hR)]
        exact (mul_le_mul tail hnorm (norm_nonneg _) (by positivity)).trans_eq (by dsimp only [B]; ring)
    · exact hi
    · apply ae_of_all
      intro x
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop (0:ℝ),eventually_gt_atTop (4*x.1),eventually_gt_atTop (4*x.2)] with R hr hx hy
      simp only [c,d,density_eq_inside hr x hx hy,sub_self,mul_zero]
  rw [integral_zero] at hlim
  have H := hlim.const_mul (4/3 : ℝ)
  rw [mul_zero] at H
  apply H.congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with R hR
  rw [integral_const_mul, integral_sub (hc hR) hd, ← trial_radial_energy]
  dsimp only [dipoleRadialEnergy,c,d]; ring

end QM.Dispersion.HydrogenPair
