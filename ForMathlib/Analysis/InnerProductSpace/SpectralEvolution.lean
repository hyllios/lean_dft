/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Unitary evolution in a Hilbert basis

## Main results

Real energies define a strongly continuous one-parameter unitary group. Its generator
acts on the vectors whose energy-weighted coefficients are square summable.
All declarations are (statement pending approval).
-/

namespace HilbertBasis

open Complex Filter Topology
open scoped lp InnerProductSpace

variable {ι X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
variable (b : HilbertBasis ι ℂ X) (E : ι → ℝ)

private noncomputable def phase (e t : ℝ) := Complex.exp (-I * (t : ℂ) * (e : ℂ))

private theorem phase_norm (e t : ℝ) : ‖phase e t‖ = 1 := by
  rw [phase, Complex.norm_exp]
  simp [Complex.mul_re, Complex.mul_im]

private theorem phase_add (e s t : ℝ) : phase e (s + t) = phase e s * phase e t := by
  rw [phase, phase, phase, ← Complex.exp_add, Complex.ofReal_add]
  congr 1
  ring

private theorem phase_zero (e : ℝ) : phase e 0 = 1 := by simp [phase]

private theorem coeff_norm_sq (v : ℓ²(ι, ℂ)) : ‖v‖ ^ 2 = ∑' i, ‖v i‖ ^ 2 := by
  simpa using lp.norm_rpow_eq_tsum (p := 2) (by norm_num) v

private noncomputable def rotate (t : ℝ) (v : ℓ²(ι, ℂ)) : ℓ²(ι, ℂ) :=
  ⟨fun i => phase (E i) t * v i, by
    change Memℓp (fun i => phase (E i) t * v i) 2
    rw [memℓp_gen_iff (by norm_num)]
    simpa only [norm_mul, phase_norm, one_mul] using (memℓp_gen_iff (by norm_num)).1 v.prop⟩

private noncomputable def rotation (t : ℝ) : ℓ²(ι, ℂ) ≃ₗᵢ[ℂ] ℓ²(ι, ℂ) where
  toFun := rotate E t
  invFun := rotate E (-t)
  left_inv v := by
    apply lp.ext
    funext i
    change phase (E i) (-t) * (phase (E i) t * v i) = v i
    rw [← mul_assoc, ← phase_add, neg_add_cancel, phase_zero, one_mul]
  right_inv v := by
    apply lp.ext
    funext i
    change phase (E i) t * (phase (E i) (-t) * v i) = v i
    rw [← mul_assoc, ← phase_add, add_neg_cancel, phase_zero, one_mul]
  map_add' v w := by
    apply lp.ext
    funext i
    exact mul_add _ _ _
  map_smul' c v := by
    apply lp.ext
    funext i
    exact mul_left_comm _ _ _
  norm_map' v := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [coeff_norm_sq, coeff_norm_sq]
    apply tsum_congr
    intro i
    change ‖phase (E i) t * v i‖ ^ 2 = _
    rw [norm_mul, phase_norm, one_mul]

/-- The diagonal unitary evolution with phases `exp(-i t Eᵢ)`. -/
noncomputable def spectralEvolution (b : HilbertBasis ι ℂ X) (E : ι → ℝ) (t : ℝ) :
    X ≃ₗᵢ[ℂ] X := by
  exact b.repr.trans ((rotation E t).trans b.repr.symm)

/-- The coordinates of the evolution are scalar phase rotations. -/
theorem spectralEvolution_repr (t : ℝ) (x : X) (i : ι) :
    b.repr (b.spectralEvolution E t x) i =
      Complex.exp (-I * (t : ℂ) * (E i : ℂ)) * b.repr x i := by
  change b.repr (b.repr.symm (rotate E t (b.repr x))) i = _
  rw [b.repr.apply_symm_apply]
  rfl

/-- The evolution fixes the initial vector at time zero. -/
theorem spectralEvolution_zero (x : X) : b.spectralEvolution E 0 x = x := by
  apply b.repr.injective
  apply lp.ext
  funext i
  simp [b.spectralEvolution_repr]

/-- Evolution for the sum of two times composes the two evolutions. -/
theorem spectralEvolution_add (s t : ℝ) (x : X) :
    b.spectralEvolution E (s + t) x = b.spectralEvolution E s (b.spectralEvolution E t x) := by
  apply b.repr.injective
  apply lp.ext
  funext i
  simp only [b.spectralEvolution_repr]
  change phase (E i) (s + t) * _ = phase (E i) s * (phase (E i) t * _)
  rw [phase_add, mul_assoc]

private theorem phase_continuous (e : ℝ) : Continuous (phase e) := by
  unfold phase
  fun_prop

private theorem dominated_coefficients {α : Type*} {l : Filter α} {f : α → X} {v w : X}
    (hc : ∀ i, Tendsto (fun a => b.repr (f a) i) l (𝓝 (b.repr v i)))
    (hb : ∀ᶠ a in l, ∀ i, ‖b.repr (f a) i - b.repr v i‖ ≤ 2 * ‖b.repr w i‖) :
    Tendsto f l (𝓝 v) := by
  have hw : Summable fun i => ‖b.repr w i‖ ^ 2 := by
    simpa using (memℓp_gen_iff (p := 2) (by norm_num)).1 (b.repr w).prop
  let F (a : α) (i : ι) := ‖b.repr (f a) i - b.repr v i‖ ^ 2
  have hc' (i) : Tendsto (fun a => F a i) l (𝓝 0) := by
    simpa [F] using (((hc i).sub_const (b.repr v i)).norm.pow 2)
  have hsum := tendsto_tsum_of_dominated_convergence
    (f := F) (g := fun _ => 0) (hw.mul_left 4) hc' (by
      filter_upwards [hb] with a ha i
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h := pow_le_pow_left₀ (norm_nonneg _) (ha i) 2
      nlinarith only [h])
  have hnorm (a) : ‖f a - v‖ ^ 2 = ∑' i, F a i := by
    rw [← b.repr.norm_map (f a - v), coeff_norm_sq, map_sub]
    rfl
  have hlim : Tendsto (fun a => ‖f a - v‖ ^ 2) l (𝓝 0) := by
    simp_rw [hnorm]
    simpa only [tsum_zero] using hsum
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hlim.sqrt

private theorem orbit_continuous (x : X) : Continuous (fun t => b.spectralEvolution E t x) := by
  refine continuous_iff_continuousAt.2 fun t => dominated_coefficients b (w := x) ?_ ?_
  · intro i
    simp only [b.spectralEvolution_repr]
    exact ((phase_continuous (E i)).mul continuous_const).tendsto t
  · refine Eventually.of_forall fun s i => ?_
    rw [b.spectralEvolution_repr, b.spectralEvolution_repr]
    refine (norm_sub_le _ _).trans_eq ?_
    change ‖phase (E i) s * b.repr x i‖ + ‖phase (E i) t * b.repr x i‖ = _
    simp only [norm_mul, phase_norm, one_mul, two_mul]

/-- Strong continuity holds jointly in real time and in the initial Hilbert vector. -/
theorem continuous_spectralEvolution :
    Continuous (fun p : ℝ × X => b.spectralEvolution E p.1 p.2) := by
  refine continuous_iff_continuousAt.2 fun ⟨t, x⟩ => ?_
  apply tendsto_iff_dist_tendsto_zero.mpr
  have h1 : Tendsto (fun p : ℝ × X => dist p.2 x) (𝓝 (t, x)) (𝓝 0) := by
    simpa using (continuous_snd.dist (continuous_const (y := x))).tendsto (t, x)
  have h2 : Tendsto (fun p : ℝ × X => dist (b.spectralEvolution E p.1 x)
      (b.spectralEvolution E t x)) (𝓝 (t, x)) (𝓝 0) := by
    simpa using (((orbit_continuous b E x).comp continuous_fst).dist
      (continuous_const (y := b.spectralEvolution E t x))).tendsto (t, x)
  refine squeeze_zero (fun _ => dist_nonneg) (fun p => ?_) (by simpa using h1.add h2)
  have h := dist_triangle (b.spectralEvolution E p.1 p.2) (b.spectralEvolution E p.1 x)
    (b.spectralEvolution E t x)
  rwa [(b.spectralEvolution E p.1).isometry.dist_eq] at h

/-- For a fixed vector the evolved curve is continuous in Hilbert norm. -/
theorem continuous_spectralEvolution_apply (x : X) :
    Continuous (fun s : ℝ => b.spectralEvolution E s x) := by
  exact orbit_continuous b E x

private theorem phase_chord (e h : ℝ) : ‖phase e h - 1‖ ≤ |h| * |e| := by
  have heq : phase e h = Complex.exp (I * (((-h * e : ℝ) : ℂ))) := by
    unfold phase
    congr 1
    push_cast
    ring
  rw [heq]
  simpa only [Real.norm_eq_abs, abs_mul, abs_neg] using
    (Real.norm_exp_I_mul_ofReal_sub_one_le (x := -h * e))

private theorem phase_slope_bound (e t h : ℝ) (c : ℂ) (hh : h ≠ 0) :
    ‖h⁻¹ • (phase e (t + h) * c - phase e t * c)‖ ≤ |e| * ‖c‖ := by
  have heq : phase e (t + h) * c - phase e t * c =
      phase e t * (phase e h - 1) * c := by rw [phase_add]; ring
  rw [heq, norm_smul, Real.norm_eq_abs, abs_inv, norm_mul, norm_mul, phase_norm, one_mul]
  calc _ ≤ |h|⁻¹ * ((|h| * |e|) * ‖c‖) := by gcongr; exact phase_chord e h
    _ = _ := by rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hh), one_mul]

private theorem phase_deriv (e t : ℝ) (c : ℂ) :
    HasDerivAt (fun s => phase e s * c) (-I * (phase e t * ((e : ℂ) * c))) t := by
  have h : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
  refine (((h.const_mul (-I)).mul_const (e : ℂ)).cexp.mul_const c).congr_deriv ?_
  dsimp [phase]
  ring

/-- On the diagonal generator graph the strong derivative is the evolved generator. -/
theorem hasDerivAt_spectralEvolution {x y : X}
    (hxy : ∀ i, b.repr y i = (E i : ℂ) * b.repr x i) (t : ℝ) :
    HasDerivAt (fun s : ℝ => b.spectralEvolution E s x) (-I • b.spectralEvolution E t y) t := by
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  let f (h : ℝ) := h⁻¹ • (b.spectralEvolution E (t + h) x - b.spectralEvolution E t x)
  let v := -I • b.spectralEvolution E t y
  have ef (h : ℝ) (i : ι) : b.repr (f h) i =
      h⁻¹ • (phase (E i) (t + h) * b.repr x i - phase (E i) t * b.repr x i) := by
    let A := b.repr.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
    have hlin := A.map_smul h⁻¹ (b.spectralEvolution E (t + h) x - b.spectralEvolution E t x)
    change b.repr (f h) = h⁻¹ • b.repr _ at hlin
    rw [hlin, map_sub, lp.coeFn_smul, lp.coeFn_sub, Pi.smul_apply, Pi.sub_apply,
      b.spectralEvolution_repr, b.spectralEvolution_repr]
    rfl
  have ev (i : ι) : b.repr v i = -I * (phase (E i) t * b.repr y i) := by
    rw [show v = -I • b.spectralEvolution E t y from rfl, map_smul, lp.coeFn_smul,
      Pi.smul_apply, b.spectralEvolution_repr]
    rfl
  change Tendsto f _ (𝓝 v)
  refine dominated_coefficients b (w := y) ?_ ?_
  · intro i
    simp only [ef, ev, hxy]
    exact (phase_deriv (E i) t (b.repr x i)).tendsto_slope_zero
  · filter_upwards [self_mem_nhdsWithin] with h hh
    intro i
    rw [ef, ev]
    have h₁ := phase_slope_bound (E i) t h (b.repr x i) hh
    have hn : ‖b.repr y i‖ = |E i| * ‖b.repr x i‖ := by
      rw [hxy, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h₂ : ‖-I * (phase (E i) t * b.repr y i)‖ = ‖b.repr y i‖ := by
      rw [norm_mul, norm_neg, Complex.norm_I, one_mul, norm_mul, phase_norm, one_mul]
    exact (norm_sub_le _ _).trans (by rw [h₂, two_mul]; linarith [hn])

end HilbertBasis
