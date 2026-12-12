/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.MeasureTheory.Integral.Prod

/-!
# A radial variational certificate for the hydrogen pair

The angular factor is the dipole tensor on the two unit spheres. We retain it and
the normalized product of 1s orbitals in every basis function. The remaining
polynomial variables are twice the electron radii. Integer coefficients share
one denominator, including after applying the shifted radial Hamiltonian.

## Main results

* `hydrogenRadialMoment` evaluates all nonnegative moments of twice the 1s radius.
* `hydrogenPair_trial_certificate` checks the trial pairing and squared residual.
-/

namespace QM.Dispersion.HydrogenPair

open MeasureTheory Set Real

/-- Under the normalized 1s radial density, twice the radius has density
`t² exp(-t)/2` on the positive half-line. -/
theorem hydrogenRadialMoment (n : ℕ) :
    (∫ t in Ioi (0 : ℝ), t ^ n * (t ^ 2 * exp (-t) / 2)) =
      (n + 2).factorial / (2 : ℝ) := by
  have h := integral_rpow_mul_exp_neg_mul_Ioi (a := (n + 2 : ℕ) + 1) (r := 1)
    (by positivity) (by norm_num)
  simp only [add_sub_cancel_right, rpow_natCast, one_mul, div_one, one_rpow,
    Gamma_nat_eq_factorial] at h
  simp_rw [show ∀ t : ℝ, t ^ n * (t ^ 2 * exp (-t) / 2) =
    (t ^ (n + 2) * exp (-t)) / 2 from fun t => by rw [pow_add]; ring]
  rw [integral_div, h]

/-- A monomial in twice the two radii. -/
structure Term where
  left : ℕ
  right : ℕ
  coeff : ℤ
  deriving DecidableEq

abbrev Poly := List Term

/-- The angular mean of the squared dipole tensor is 2/3. Each radial
moment contributes a factorial divided by two, giving the overall factor 1/6. -/
def momentPair (p q : Poly) : ℤ :=
  (p.map fun a => (q.map fun b => a.coeff * b.coeff *
    ((a.left + b.left + 2).factorial : ℤ) * ((a.right + b.right + 2).factorial : ℤ)).sum).sum

/-- All polynomials below carry the same denominator. -/
def denominator : ℤ := 256 * 15301188

/-- The source is the radial factor `r s` of the dipole times the 1s product. -/
def source : Poly := [⟨1, 1, denominator / 4⟩]

private def numerators : Matrix (Fin 4) (Fin 4) ℤ :=
  !![5221734, 2005227, -243516, 12852;
     2005227, 1198071, -137088, 6426;
     -243516, -137088, 32312, -2044;
     12852, 6426, -2044, 146]

/-- Sixteen trial monomials, including one radial power from each dipole. -/
def trial : Poly :=
  (List.finRange 4).flatMap fun i => (List.finRange 4).map fun j =>
    ⟨i.val + 1, j.val + 1, numerators i j * 2 ^ (6 - (i.val + j.val))⟩

/-- Action on powers with both exponents positive, after removing the 1s
exponentials. In one variable the angular-momentum-one operator sends
`t^a` to `2a t^(a-1) - 2(a-1)(a+2)t^(a-2)`. -/
def shiftedTerm (a : Term) : Poly :=
  [⟨a.left - 1, a.right, 2 * a.left * a.coeff⟩,
   ⟨a.left - 2, a.right, -2 * (a.left - 1 : ℤ) * (a.left + 2) * a.coeff⟩,
   ⟨a.left, a.right - 1, 2 * a.right * a.coeff⟩,
   ⟨a.left, a.right - 2, -2 * (a.right - 1 : ℤ) * (a.right + 2) * a.coeff⟩]

def residual : Poly := source ++ ((trial.flatMap shiftedTerm).map fun a => { a with coeff := -a.coeff })

/-- Pairing including the angular and polynomial normalization. -/
def pairing (p q : Poly) : ℚ := (momentPair p q : ℚ) / (6 * (denominator : ℚ) ^ 2)

/-- Product of radial probability densities after the substitution `t=2r`. -/
noncomputable def radialWeight (t : ℝ) : ℝ := t ^ 2 * exp (-t) / 2

def Term.value (a : Term) (x : ℝ × ℝ) : ℝ :=
  a.coeff * x.1 ^ a.left * x.2 ^ a.right

noncomputable def amplitude (p : Poly) (x : ℝ × ℝ) : ℝ :=
  (p.map fun a => a.value x).sum / denominator

/-- Polynomial radial amplitudes are smooth on the entire plane. -/
theorem amplitude_smooth (p : Poly) : ContDiff ℝ ⊤ (amplitude p) := by
  unfold amplitude
  apply ContDiff.div_const
  induction p with
  | nil => exact contDiff_const
  | cons a p ih =>
    change ContDiff ℝ ⊤ (fun x => a.value x + (p.map fun b => b.value x).sum)
    apply ContDiff.add _ ih
    unfold Term.value; fun_prop

local notation "μ" => (volume.restrict (Ioi (0 : ℝ)))

private lemma monomial_integral (a b : Term) :
    let F := fun x : ℝ × ℝ => a.value x * b.value x * (radialWeight x.1 * radialWeight x.2)
    Integrable F ((μ).prod μ) ∧ (∫ x, F x ∂(μ).prod μ) =
      ((a.coeff * b.coeff * ((a.left + b.left + 2).factorial : ℤ) *
        (a.right + b.right + 2).factorial : ℤ) : ℝ) / 4 := by
  let m := fun (n : ℕ) (t : ℝ) => t ^ n * radialWeight t
  have hm (n : ℕ) : Integrable (m n) μ :=
    .of_integral_ne_zero ((hydrogenRadialMoment n).trans_ne (by positivity))
  let i := a.left + b.left
  let j := a.right + b.right
  have eqn : (fun x : ℝ × ℝ => a.value x * b.value x * (radialWeight x.1 * radialWeight x.2)) =
      fun x => (a.coeff * b.coeff : ℝ) * (m i x.1 * m j x.2) := by
    funext x; simp only [Term.value, m, i, j, pow_add]; ring
  dsimp only
  rw [eqn]
  refine ⟨((hm i).mul_prod (hm j)).const_mul _, ?_⟩
  rw [integral_const_mul, integral_prod_mul]
  change _ * ((∫ t, m i t ∂μ) * (∫ t, m j t ∂μ)) = _
  rw [show (∫ t, m i t ∂μ) = _ from hydrogenRadialMoment i,
    show (∫ t, m j t ∂μ) = _ from hydrogenRadialMoment j]
  push_cast
  dsimp only [i, j]
  ring

private lemma integral_terms {X : Type*} [MeasurableSpace X] {ν : Measure X}
    (l : Poly) (F : Term → X → ℝ) (h : ∀ a, Integrable (F a) ν) :
    Integrable (fun x => (l.map fun a => F a x).sum) ν ∧
    (∫ x, (l.map fun a => F a x).sum ∂ν) = (l.map fun a => ∫ x, F a x ∂ν).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact ⟨(h a).add ih.1, (integral_add (h a) ih.1).trans (congrArg (_ + ·) ih.2)⟩

private theorem amplitude_mul_integral_data (p q : Poly) :
    Integrable (fun x => amplitude p x * amplitude q x * (radialWeight x.1 * radialWeight x.2)) ((μ).prod μ) ∧
      (2 / 3 : ℝ) * (∫ x, amplitude p x * amplitude q x * (radialWeight x.1 * radialWeight x.2)
      ∂(μ).prod μ) = (pairing p q : ℝ) := by
  let F := fun (a b : Term) (x : ℝ × ℝ) => a.value x * b.value x * (radialWeight x.1 * radialWeight x.2)
  have heq (x : ℝ × ℝ) : amplitude p x * amplitude q x * (radialWeight x.1 * radialWeight x.2) =
      (p.map fun a => (q.map fun b => F a b x).sum).sum / (denominator : ℝ) ^ 2 := by
    simp only [amplitude, F, List.sum_map_mul_right, List.sum_map_mul_left]
    ring
  have row a := integral_terms (ν := (μ).prod μ) q (F a) fun b => (monomial_integral a b).1
  simp_rw [heq]
  refine ⟨((integral_terms p _ (fun a => (row a).1)).1).div_const _, ?_⟩
  rw [integral_div, (integral_terms p _ (fun a => (row a).1)).2]
  simp_rw [fun a => (row a).2]
  simp only [F]
  simp_rw [fun a b => (monomial_integral a b).2]
  simp only [div_eq_mul_inv, List.sum_map_mul_right, pairing, momentPair]
  push_cast
  simp only [List.map_map, Function.comp_def, Rat.cast_list_sum, Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast, Int.cast_list_sum, Int.cast_mul, Int.cast_natCast]
  ring

/-- Products of polynomial amplitudes are integrable for the product 1s radial law. -/
theorem integrable_amplitude_mul (p q : Poly) :
    Integrable (fun x => amplitude p x * amplitude q x * (radialWeight x.1 * radialWeight x.2)) ((μ).prod μ) :=
  (amplitude_mul_integral_data p q).1

/-- The arithmetic pairing is the actual product radial integral in the dipole channel. -/
theorem integral_amplitude_mul (p q : Poly) :
    (2 / 3 : ℝ) * (∫ x, amplitude p x * amplitude q x * (radialWeight x.1 * radialWeight x.2)
      ∂(μ).prod μ) = (pairing p q : ℝ) :=
  (amplitude_mul_integral_data p q).2

/-- One-electron shifted hydrogen operator in the dipole channel, conjugated
by the 1s exponential and written in the variable `t = 2 r`. -/
noncomputable def dipoleRadialOp (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  -2 * (deriv (deriv f) t + (2 / t - 1) * deriv f t - 2 / t ^ 2 * f t)

private theorem dipoleRadialOp_pow (a : ℕ) (ha : 0 < a) {t : ℝ} (ht : 0 < t) :
    dipoleRadialOp (fun s => s ^ a) t =
      2 * a * t ^ (a - 1) - 2 * (a - 1 : ℝ) * (a + 2) * t ^ (a - 2) := by
  unfold dipoleRadialOp
  rw [show deriv (fun s : ℝ => s ^ a) = fun s => (a : ℝ) * s ^ (a - 1) from
    funext fun _ => deriv_pow_field a, deriv_const_mul_field, deriv_pow_field]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  cases n with
  | zero => field_simp; ring
  | succ n =>
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
    push_cast
    field_simp
    simp [pow_succ]
    ring

private lemma dipoleRadialOp_const_mul (c : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    dipoleRadialOp (fun s => c * f s) t = c * dipoleRadialOp f t := by
  simp only [dipoleRadialOp, deriv_const_mul_field', deriv_const_mul_field]
  ring

private lemma dipoleRadialOp_add {f g : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f)
    (hg : ContDiff ℝ ⊤ g) (t : ℝ) :
    dipoleRadialOp (fun s => f s + g s) t = dipoleRadialOp f t + dipoleRadialOp g t := by
  have h : deriv (fun s => f s + g s) = fun s => deriv f s + deriv g s :=
    funext fun s => deriv_fun_add (hf.differentiable (by simp) s) (hg.differentiable (by simp) s)
  have hf' : ContDiff ℝ 1 (deriv f) := by apply ContDiff.deriv'; exact hf.of_le le_top
  have hg' : ContDiff ℝ 1 (deriv g) := by apply ContDiff.deriv'; exact hg.of_le le_top
  rw [dipoleRadialOp, h, deriv_fun_add (hf'.differentiable (by simp) t)
    (hg'.differentiable (by simp) t)]
  unfold dipoleRadialOp
  ring

/-- Two-electron sum of the conjugated radial operators. -/
noncomputable def pairRadialOp (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  dipoleRadialOp (fun t => f (t,x.2)) x.1 + dipoleRadialOp (fun s => f (x.1,s)) x.2

private theorem op_term (a : Term) (hl : 0 < a.left) (hr : 0 < a.right)
    {x : ℝ × ℝ} (hx : 0 < x.1) (hy : 0 < x.2) :
    pairRadialOp a.value x = ((shiftedTerm a).map fun b => b.value x).sum := by
  unfold pairRadialOp
  rw [show (fun t => a.value (t,x.2)) = fun t => (a.coeff * x.2 ^ a.right) * t ^ a.left from
    funext fun t => by unfold Term.value; ring]
  change _ + dipoleRadialOp (fun t => (a.coeff * x.1 ^ a.left) * t ^ a.right) _ = _
  rw [dipoleRadialOp_const_mul, dipoleRadialOp_const_mul, dipoleRadialOp_pow _ hl hx,
    dipoleRadialOp_pow _ hr hy]
  simp [shiftedTerm, Term.value]
  ring

private def raw (p : Poly) (x : ℝ × ℝ) : ℝ := (p.map fun a => a.value x).sum

private lemma smooth_raw (p : Poly) : ContDiff ℝ ⊤ (raw p) := by
  induction p with
  | nil => exact (contDiff_const : ContDiff ℝ ⊤ (fun _ : ℝ × ℝ => (0 : ℝ)))
  | cons a p ih =>
    change ContDiff ℝ ⊤ (fun x => a.value x + raw p x)
    exact (by unfold Term.value; fun_prop : ContDiff ℝ ⊤ a.value).add ih

private lemma op_raw (p : Poly) (hp : ∀ a ∈ p, 0 < a.left ∧ 0 < a.right)
    {x : ℝ × ℝ} (hx : 0 < x.1) (hy : 0 < x.2) :
    pairRadialOp (raw p) x = raw (p.flatMap shiftedTerm) x := by
  induction p with
  | nil => simp [pairRadialOp, dipoleRadialOp, raw]
  | cons a p ih =>
    have h := hp a (by simp)
    have h' := ih (fun b hb => hp b (by simp [hb]))
    have hs : ContDiff ℝ ⊤ a.value := by unfold Term.value; fun_prop
    have H := smooth_raw p
    have hl := dipoleRadialOp_add (f := fun t => a.value (t,x.2)) (g := fun t => raw p (t,x.2)) (hs.comp (contDiff_id.prodMk contDiff_const))
      (H.comp (contDiff_id.prodMk contDiff_const)) x.1
    have hr := dipoleRadialOp_add (f := fun s => a.value (x.1,s)) (g := fun s => raw p (x.1,s)) (hs.comp (contDiff_const.prodMk contDiff_id))
      (H.comp (contDiff_const.prodMk contDiff_id)) x.2
    change dipoleRadialOp (fun t => a.value (t,x.2) + raw p (t,x.2)) x.1 +
      dipoleRadialOp (fun s => a.value (x.1,s) + raw p (x.1,s)) x.2 = _
    rw [hl, hr]
    change _ = ((shiftedTerm a ++ p.flatMap shiftedTerm).map _).sum
    rw [List.map_append, List.sum_append, ← op_term a h.1 h.2 hx hy]
    change _ = _ + raw (p.flatMap shiftedTerm) x
    rw [← h']
    unfold pairRadialOp
    ring

/-- The arithmetic residual is the pointwise differential residual on the positive quadrant. -/
theorem residual_eq_source_sub_op {x : ℝ × ℝ} (hx : 0 < x.1) (hy : 0 < x.2) :
    amplitude residual x = amplitude source x - pairRadialOp (amplitude trial) x := by
  have h : ∀ a ∈ trial, 0 < a.left ∧ 0 < a.right := by
    intro a ha
    simp only [trial, List.mem_flatMap, List.mem_map] at ha
    obtain ⟨i, _, j, _, rfl⟩ := ha
    exact ⟨Nat.succ_pos _, Nat.succ_pos _⟩
  have hs : amplitude trial = fun x => (denominator : ℝ)⁻¹ * raw trial x := by
    funext y; simp [amplitude, raw, div_eq_mul_inv, mul_comm]
  rw [hs, pairRadialOp, dipoleRadialOp_const_mul, dipoleRadialOp_const_mul, ← mul_add]
  change _ = _ - (denominator : ℝ)⁻¹ * pairRadialOp (raw trial) x
  rw [op_raw trial h hx hy]
  have negsum (l : Poly) (f : Term → ℝ) : (l.map fun a => -f a).sum = -(l.map f).sum := by
    induction l with
    | nil => simp
    | cons a l ih => simp [ih, add_comm]
  simp [amplitude, residual, raw, Term.value, List.map_append, List.sum_append,
    List.map_map, Function.comp_def, div_eq_mul_inv, sub_eq_add_neg, mul_comm, negsum]
  ring

private theorem radialGap_of_flux_le {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f)
    (hflux : (a + a^2/4) * exp (-a) * f a^2 ≤ (b + b^2/4) * exp (-b) * f b^2) :
    (3 / 8 : ℝ) * (∫ t in a..b, f t ^ 2 * radialWeight t) ≤
      ∫ t in a..b, exp (-t) * (t ^ 2 * deriv f t ^ 2 + 2 * f t ^ 2) := by
  let flux := fun t : ℝ => (t + t ^ 2 / 4) * exp (-t) * f t ^ 2
  let density := fun t : ℝ => f t ^ 2 * radialWeight t
  let energy := fun t : ℝ => exp (-t) * (t ^ 2 * deriv f t ^ 2 + 2 * f t ^ 2)
  let square := fun t : ℝ => exp (-t) * (t * deriv f t - (1 + t / 4) * f t) ^ 2
  have hc := hf.continuous
  have hd := hf.continuous_deriv (by simp)
  have he : Continuous energy := by dsimp [energy]; fun_prop
  have hn : Continuous density := by dsimp [density, radialWeight]; fun_prop
  have hs : Continuous square := by dsimp [square]; fun_prop
  have de (t : ℝ) : HasDerivAt flux (energy t - 3 / 8 * density t - square t) t := by
    have d := (hf.differentiable (by simp) t).hasDerivAt
    have dp := (hasDerivAt_id t).add (((hasDerivAt_id t).pow 2).div_const 4)
    have h := (dp.mul ((hasDerivAt_id t).neg.exp)).mul (d.pow 2)
    convert h using 1
    · rfl
    · dsimp [energy, density, radialWeight, square, id]; ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => de t)
    (((he.sub (continuous_const.mul hn)).sub hs).intervalIntegrable a b)
  have hscaled : Continuous (fun t => (3/8 : ℝ) * density t) := continuous_const.mul hn
  have hdiff : Continuous (fun t => energy t - 3/8 * density t) := he.sub hscaled
  rw [intervalIntegral.integral_sub (hdiff.intervalIntegrable a b) (hs.intervalIntegrable a b),
    intervalIntegral.integral_sub (he.intervalIntegrable a b) (hscaled.intervalIntegrable a b),
    intervalIntegral.integral_const_mul] at h
  have hpos : 0 ≤ ∫ t in a..b, square t := intervalIntegral.integral_nonneg hab
    (fun t _ => by dsimp [square]; positivity)
  change 3 / 8 * (∫ t in a..b, density t) ≤ ∫ t in a..b, energy t
  change flux a ≤ flux b at hflux
  linarith

/-- Dirichlet gap on each bounded radial interval. -/
theorem dipoleRadialGap {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (ha : f a = 0) (hb : f b = 0) :
    (3 / 8 : ℝ) * (∫ t in a..b, f t ^ 2 * radialWeight t) ≤
      ∫ t in a..b, exp (-t) * (t ^ 2 * deriv f t ^ 2 + 2 * f t ^ 2) :=
  radialGap_of_flux_le hab hf (by simp [ha, hb])

/-- The gap holds on the entire positive half-line for finite mass and energy.
The endpoint flux at zero vanishes and the outer flux has favorable sign. -/
theorem dipoleRadialGap_Ioi {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hm : IntegrableOn (fun t => f t ^ 2 * radialWeight t) (Ioi 0))
    (he : IntegrableOn (fun t => exp (-t) * (t^2 * deriv f t^2 + 2 * f t^2)) (Ioi 0)) :
    (3 / 8 : ℝ) * (∫ t in Ioi 0, f t ^ 2 * radialWeight t) ≤
      ∫ t in Ioi 0, exp (-t) * (t^2 * deriv f t^2 + 2 * f t^2) := by
  apply le_of_tendsto_of_tendsto
    ((intervalIntegral_tendsto_integral_Ioi 0 hm Filter.tendsto_id).const_mul _)
    (intervalIntegral_tendsto_integral_Ioi 0 he Filter.tendsto_id)
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with b hb
  apply radialGap_of_flux_le hb hf
  simp only [zero_pow (by decide : 2 ≠ 0), zero_div, add_zero, zero_mul]
  positivity

/-- Exact trial value, residual orthogonality and outward-rounded bounds
obtained with the inverse-gap factor 8/3. -/
theorem hydrogenPair_trial_certificate :
    pairing source trial = 6313807 / 971504 ∧ pairing residual trial = 0 ∧
    pairing residual residual = 246989335 / 1858145668344 ∧
    (∀ i j : Fin 4, pairing residual [⟨i.val + 1, j.val + 1, 1⟩] = 0) ∧
    649900 / 100000 < pairing source trial ∧
    pairing source trial + 8 / 3 * pairing residual residual < 649936 / 100000 := by
  decide +kernel

/-- The gap estimate on a reduced operator controls the coefficient error by
the squared residual. The domain can be a proper subspace of the Hilbert space. -/
theorem reduced_resolvent_enclosure {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {S : Submodule ℝ H} (L : S →ₗ[ℝ] H)
    (hs : ∀ a b : S, inner ℝ (L a) (b : H) = inner ℝ (a : H) (L b))
    (hgap : ∀ a : S, (3 / 8 : ℝ) * ‖(a : H)‖ ^ 2 ≤ inner ℝ (L a) (a : H))
    (u v : S) (horth : inner ℝ (L (u - v)) (v : H) = 0) :
    inner ℝ (L u) (v : H) ≤ inner ℝ (L u) (u : H) ∧
    inner ℝ (L u) (u : H) ≤ inner ℝ (L u) (v : H) + 8 / 3 * ‖L (u - v)‖ ^ 2 := by
  let e := u - v
  have he : inner ℝ (L e) (e : H) = inner ℝ (L u) (u : H) - inner ℝ (L u) (v : H) := by
    have hz : inner ℝ (L v) (e : H) = 0 := by
      rw [hs, real_inner_comm]; exact horth
    simp only [e, Submodule.coe_sub, map_sub, inner_sub_left, inner_sub_right] at hz ⊢
    linarith
  have hpos := hgap e
  have hcs := real_inner_le_norm (L e) (e : H)
  have herr : ‖(e : H)‖ ≤ 8 / 3 * ‖L e‖ := by
    by_cases h : ‖(e : H)‖ = 0
    · rw [h]; positivity
    · have hlt := lt_of_le_of_ne (norm_nonneg (e : H)) (Ne.symm h)
      have hb : (3 / 8 : ℝ) * ‖(e : H)‖ ≤ ‖L e‖ :=
        le_of_mul_le_mul_right (by nlinarith only [hpos.trans hcs] :
          (3 / 8 * ‖(e : H)‖) * ‖(e : H)‖ ≤ ‖L e‖ * ‖(e : H)‖) hlt
      linarith
  have hub := hcs.trans (mul_le_mul_of_nonneg_left herr (norm_nonneg _))
  constructor
  · linarith [sq_nonneg ‖(e : H)‖]
  · change _ ≤ _ + 8 / 3 * ‖L e‖ ^ 2
    nlinarith only [he, hub]

end QM.Dispersion.HydrogenPair
