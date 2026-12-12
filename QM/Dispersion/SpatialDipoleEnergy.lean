/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.Dispersion.DipoleFormDomain
import QM.Dispersion.RadialKinetic

/-!
# Spatial reduction of the localized dipole energy

The angular factor for either electron is a first spherical harmonic. Its
radial derivative and tangential derivative give the two terms in the radial
Dirichlet form after conjugation by the hydrogen ground state.

## Main results

* `localized_dipole_atomic_energy` identifies the spatial diagonal with the radial form at each separation.
* `tendsto_spatial_dipole_atomic_energy` evaluates its large-separation limit.
-/

namespace QM.Dispersion

open MeasureTheory Set Real Metric Filter ForMathlib HydrogenPair
open scoped RealInnerProductSpace Topology
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "S" => sphere (0 : E) 1
local notation "σ" => sphereMeasure E
local notation "ν" => volume.restrict (Ioi (0 : ℝ))

private theorem polar_integral {F : E → ℝ} (hi : Integrable F) :
    (∫ x, F x) = 4 * π * ∫ r in Ioi (0 : ℝ), r^2 * ∫ w : S, F (r • (w : E)) ∂σ := by
  let m := (volume : Measure E)
  let e := homeomorphUnitSphereProd E
  let G := fun p : S × Ioi (0 : ℝ) => F ((e.symm p).val)
  have hc : G ∘ e = F ∘ Subtype.val := funext fun y => by simp [G]
  have h := (integrableOn_iff_comap_subtypeVal (measurableSet_singleton (0 : E)).compl).mp hi.integrableOn
  have hp := m.measurePreserving_homeomorphUnitSphereProd
  have hG := (hp.integrable_comp_emb (Homeomorph.measurableEmbedding _) (g := G)).mp (hc ▸ h)
  have he := hp.integral_comp (Homeomorph.measurableEmbedding _) G
  change (∫ y, (G ∘ e) y ∂m.comap Subtype.val) = _ at he
  rw [hc] at he
  change (∫ y : ({0}ᶜ : Set E), F y.val ∂m.comap Subtype.val) = _ at he
  rw [integral_subtype_comap (measurableSet_singleton _).compl F, restrict_compl_singleton] at he
  rw [show (∫ x, F x) = _ from he, integral_prod_symm G hG]
  simp only [finrank_euclideanSpace_fin, Nat.reduceSub, Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul (f := fun r : Ioi (0 : ℝ) => (r.val^2).toNNReal) (by fun_prop) _]
  simp only [G, e, homeomorphUnitSphereProd_symm_apply_coe, NNReal.smul_def, smul_eq_mul]
  rw [integral_subtype_comap (μ := (volume : Measure ℝ)) (measurableSet_Ioi (a := (0 : ℝ))) (fun r : ℝ => ((r^2).toNNReal : ℝ) *
    ∫ w : S, F (r • (w : E)) ∂m.toSphere)]
  have hm : m.toSphere.real univ = 4 * π := by
    rw [Measure.toSphere_real_apply_univ]
    simp [m, Measure.real, EuclideanSpace.volume_ball_fin_three]
    rw [ENNReal.toReal_ofReal (by positivity)]
    ring
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  simp only [sphereMeasure, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
    Real.coe_toNNReal _ (sq_nonneg r)]
  change _ = 4 * π * (r^2 * ((m.toSphere.real univ)⁻¹ * _))
  rw [hm]; field_simp; rfl

/-- Polar integration for the normalized 1s density, expressed in twice
the radius and the uniform probability measure on the sphere. -/
theorem slater_polar_integral (F : E → ℝ)
    (hi : Integrable fun x => slaterMoment 0 x * F x) :
    (∫ x, slaterMoment 0 x * F x) =
      ∫ t in Ioi (0 : ℝ), radialWeight t * ∫ u : S, F ((t/2) • (u : E)) ∂σ := by
  let G (t : ℝ) := radialWeight t * ∫ u : S, F ((t/2) • (u : E)) ∂σ
  have scale := integral_comp_mul_left_Ioi' G 0 (by norm_num : (0:ℝ) < 2)
  rw [mul_zero,smul_eq_mul] at scale
  rw [polar_integral hi,← scale,← integral_const_mul,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  change 0 < r at hr
  have shell (u : S) : slaterMoment 0 (r • (u : E)) = exp (-2*r)/π := by
    simp [slaterMoment,norm_smul,norm_eq_of_mem_sphere,abs_of_pos hr]
  simp_rw [shell]
  rw [integral_const_mul]
  simp only [G,radialWeight,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),neg_mul]
  field_simp [Real.pi_ne_zero]
  ring

private theorem angular_projection (a : E) :
    (∫ w : S, ⟪a,(w : E)⟫^2 ∂σ) = ‖a‖^2 / 3 := by
  let A := fun v : E => ∫ w : S, ⟪v,(w : E)⟫^2 ∂σ
  have inv (T : E ≃ₗᵢ[ℝ] E) (v : E) : A (T v) = A v := by
    have h := integral_sphereMap T (fun w : S => ⟪T v,(w : E)⟫^2)
    simpa [A, coe_sphereMap, T.inner_map_map] using h.symm
  have unit (v w : E) (h : ‖v‖ = ‖w‖) : A v = A w := by
    rw [← Submodule.reflection_sub h]; exact (inv _ _).symm
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hs : ∑ i, A (b i) = 1 := by
    unfold A
    rw [← integral_finsetSum _ (fun i _ => integrable_of_continuous_sphere (by fun_prop))]
    simp only [b.sum_sq_inner_right, norm_eq_of_mem_sphere, one_pow, integral_const,
      probReal_univ, smul_eq_mul, one_mul]
  have hu (v : E) (hv : ‖v‖ = 1) : A v = 1/3 := by
    simp_rw [fun i => unit (b i) v ((b.orthonormal.norm_eq_one i).trans hv.symm)] at hs
    simp at hs; linarith
  by_cases ha : a = 0
  · simp [ha]
  let v := ‖a‖⁻¹ • a
  have hv : ‖v‖ = 1 := by simp [v, norm_smul, norm_ne_zero_iff.mpr ha]
  have he : a = ‖a‖ • v := by simp [v, smul_smul, norm_ne_zero_iff.mpr ha]
  calc _ = ∫ w : S, ‖a‖^2 * ⟪v,(w : E)⟫^2 ∂σ := by
           apply integral_congr_ae; filter_upwards with w
           nth_rw 1 [he]; rw [real_inner_smul_left, mul_pow]
       _ = _ := by rw [integral_const_mul, show (∫ w : S, ⟪v,(w : E)⟫^2 ∂σ) = _ from hu v hv]; ring

private noncomputable def wave (a : E) (g : ℝ → ℝ) (x : E) : ℝ := g ‖x‖ / ‖x‖ * ⟪a,x⟫

private theorem wave_gradient_sq {g : ℝ → ℝ} {a x : E} (hx : x ≠ 0)
    (hg : DifferentiableAt ℝ g ‖x‖) :
    ‖gradient (wave a g) x‖^2 =
      (g ‖x‖ / ‖x‖)^2 * ‖a‖^2 +
      ((deriv g ‖x‖)^2 - (g ‖x‖ / ‖x‖)^2) * (⟪a,x⟫ / ‖x‖)^2 := by
  let r := ‖x‖
  let h := g r / r
  let k := (deriv g r * r - g r) / r^2 / r
  have hr : r ≠ 0 := norm_ne_zero_iff.mpr hx
  have dh := ForMathlib.hasFDerivAt_comp_norm_clm_sub (ContinuousLinearMap.id ℝ E) 0 hx
    (g := fun t => g t / t) (by simpa [r, Pi.div_def, Function.id_def] using hg.hasDerivAt.div (hasDerivAt_id r) hr)
  simp only [ContinuousLinearMap.id_apply, sub_zero, ContinuousLinearMap.comp_id] at dh
  have da := ((innerSL ℝ a).hasFDerivAt (x := x))
  have dg := (dh.mul da).fderiv
  have eqg : gradient (wave a g) x = (⟪a,x⟫ * k) • x + h • a := by
    apply ext_inner_right ℝ
    intro z
    rw [gradient, InnerProductSpace.toDual_symm_apply]
    change fderiv ℝ (fun y => g ‖y‖ / ‖y‖ * (innerSL ℝ a) y) x z = _
    rw [show fderiv ℝ (fun y => g ‖y‖ / ‖y‖ * (innerSL ℝ a) y) x = _ from dg]
    simp [h, k, r, real_inner_smul_left, inner_add_left, innerSL_apply_apply]
    ring
  rw [eqg, norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm x a]
  simp only [Real.norm_eq_abs, mul_pow, sq_abs]
  dsimp only [h, k, r]
  field_simp [norm_ne_zero_iff.mpr hx]
  ring

private noncomputable def atomicHalf (f : E → ℝ) (x : E) : ℝ :=
  ‖gradient f x‖^2 / 2 + (1/2 - ‖x‖⁻¹) * (f x)^2

private theorem angular_half {g : ℝ → ℝ} (a : E) {r : ℝ} (hr : 0 < r)
    (hg : DifferentiableAt ℝ g r) :
    (∫ w : S, atomicHalf (wave a g) (r • (w : E)) ∂σ) =
    ‖a‖^2/3 * ((deriv g r)^2/2 + (g r/r)^2 + (1/2-r⁻¹)*(g r)^2) := by
  let A := (g r/r)^2 * ‖a‖^2/2
  let B := ((deriv g r)^2 - (g r/r)^2)/2 + (1/2-r⁻¹)*(g r)^2
  have he (w : S) : atomicHalf (wave a g) (r • (w : E)) = A + B * ⟪a,(w : E)⟫^2 := by
    have hn : ‖r • (w : E)‖ = r := by simp [norm_smul, norm_eq_of_mem_sphere, abs_of_pos hr]
    have hx : r • (w : E) ≠ 0 := norm_ne_zero_iff.mp (hn.trans_ne hr.ne')
    unfold atomicHalf
    rw [wave_gradient_sq hx (by rw [hn]; exact hg)]
    simp only [wave, hn, real_inner_smul_right, A, B]
    field_simp [hr.ne']; ring
  simp_rw [he]
  rw [integral_add (integrable_const _) ((integrable_of_continuous_sphere (by fun_prop :
    Continuous (fun w : S => ⟪a,(w : E)⟫^2))).const_mul B), integral_const_mul, angular_projection]
  simp [A,B]; ring

private noncomputable def cost (h : ℝ → ℝ) (t : ℝ) : ℝ :=
  exp (-t) / 2 * (t^2 * (deriv h t)^2 + 2 * (h t)^2)

private lemma integrable_positive {f : ℝ → ℝ} (hf : Continuous f) {b : ℝ}
    (hout : ∀ t > b, f t = 0) : IntegrableOn f (Ioi 0) := by
  apply (hf.integrableOn_Icc (a := 0) (b := b)).of_forall_sdiff_eq_zero measurableSet_Ioi
  exact fun t ht => hout t (lt_of_not_ge fun h => ht.2 ⟨ht.1.le, h⟩)

private lemma zero_deriv {h : ℝ → ℝ} {b t : ℝ} (hz : ∀ z > b, h z = 0) (ht : b < t) :
    deriv h t = 0 := by
  have he : h =ᶠ[𝓝 t] fun _ => 0 := (eventually_gt_nhds ht).mono (fun z hf => hz z hf)
  rw [he.deriv_eq, deriv_const]

/-- Ground-state conjugation and angular integration for one Cartesian dipole
channel. The variable of the input profile is twice the physical radius. -/
private theorem half_integral (a : E) (h : ℝ → ℝ) (hh : ContDiff ℝ 1 h)
    {b : ℝ} (hz : ∀ t > b, h t = 0)
    (hi : Integrable (atomicHalf (wave a (fun r => exp (-r) * h (2*r))))) :
    (∫ x, atomicHalf (wave a (fun r => exp (-r) * h (2*r))) x) =
      (2 * π / 3) * ‖a‖^2 * ∫ t in Ioi (0 : ℝ), cost h t := by
  let g := fun r : ℝ => exp (-r) * h (2*r)
  let flux := fun r : ℝ => -(r^2/2) * (g r)^2
  have dg (r : ℝ) : HasDerivAt g (exp (-r) * (2 * deriv h (2*r) - h (2*r))) r := by
    have d := ((hasDerivAt_id r).neg.exp).mul (((hh.differentiable (by simp) _).hasDerivAt).comp r
      ((hasDerivAt_id r).const_mul 2))
    apply d.congr_deriv; simp; ring
  have df (r : ℝ) : HasDerivAt flux (deriv flux r) r :=
    (((((hasDerivAt_id r).pow 2).div_const 2).neg).mul ((dg r).pow 2)).differentiableAt.hasDerivAt
  have hf : ContDiff ℝ 1 flux := by dsimp [flux,g]; fun_prop
  have fz (r : ℝ) (hr : b/2 < r) : flux r = 0 := by simp [flux,g,hz _ (by linarith : b < 2*r)]
  have fi := integrable_positive (hf.continuous_deriv le_rfl) (fun _ hr => zero_deriv fz hr)
  have ftop : Tendsto flux atTop (𝓝 0) :=
    tendsto_const_nhds.congr' ((eventually_gt_atTop (b/2)).mono (fun _ hr => (fz _ hr).symm))
  have ft := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0) (fun t _ => df t) fi ftop
  rw [show flux 0 = 0 by simp [flux], sub_zero] at ft
  have ci : IntegrableOn (fun r : ℝ => cost h (2*r)) (Ioi 0) := by
    apply integrable_positive (b := b/2)
    · unfold cost; have := hh.continuous; have := hh.continuous_deriv le_rfl; fun_prop
    · intro t ht; have ht' : b < 2*t := by linarith
      simp [cost, hz _ ht', zero_deriv hz ht']
  have eqn (r : ℝ) (hr : 0 < r) :
      r^2 * ((deriv g r)^2/2 + (g r/r)^2 + (1/2-r⁻¹)*(g r)^2) =
      cost h (2*r) + deriv flux r := by
    have d := (((((hasDerivAt_id r).pow 2).div_const 2).neg).mul ((dg r).pow 2)).deriv
    change deriv flux r = _ at d
    have he : exp (-(2*r)) = exp (-r)^2 := by rw [← exp_nat_mul]; congr 1; push_cast; ring
    rw [d, (dg r).deriv]
    simp only [cost, he, g, id_eq, Pi.pow_apply, Pi.neg_apply]
    field_simp [hr.ne']; ring
  rw [polar_integral hi]
  change 4 * π * (∫ r in Ioi (0 : ℝ), r^2 * ∫ w : S, atomicHalf (wave a g) (r • (w : E)) ∂σ) = _
  rw [setIntegral_congr_fun measurableSet_Ioi (g := fun r => ‖a‖^2 / 3 * (cost h (2*r) + deriv flux r))
    (fun r hr => by dsimp only; rw [angular_half a hr (dg r).differentiableAt, ← eqn r hr]; ring),
    integral_const_mul, integral_add ci fi, ft, add_zero, integral_comp_mul_left_Ioi (cost h) 0 (by norm_num : (0:ℝ)<2)]
  simp only [mul_zero, smul_eq_mul]; ring

private noncomputable def tensor (n y : E) := y - (3 * ⟪n,y⟫) • n
private noncomputable def axis (n y : E) := (exp (-‖y‖) / π / ‖y‖) • tensor n y

private lemma axis_shell {n : E} (hn : ‖n‖ = 1) {r : ℝ} (hr : 0 < r) :
    (∫ w : S, ‖axis n (r • (w : E))‖^2 ∂σ) = 2 * (exp (-r) / π)^2 := by
  have he (w : S) : ‖axis n (r • (w : E))‖^2 =
      (exp (-r)/π)^2 * (1 + 3*⟪n,(w : E)⟫^2) := by
    have dt (y : E) : ‖tensor n y‖^2 = ‖y‖^2 + 3*⟪n,y⟫^2 := by
      simp [tensor, norm_sub_sq_real, norm_smul, real_inner_smul_right, real_inner_comm y n, hn]
      rw [mul_pow, sq_abs]; ring
    simp only [axis, norm_smul, mul_pow, dt, Real.norm_eq_abs, sq_abs, norm_eq_of_mem_sphere,
      abs_of_pos hr, mul_one, real_inner_smul_right]
    field_simp [hr.ne']
  simp_rw [he]
  rw [integral_const_mul, integral_add (integrable_const _) ((integrable_of_continuous_sphere
    (by fun_prop : Continuous (fun w : S => ⟪n,(w : E)⟫^2))).const_mul 3), integral_const_mul,
    angular_projection, hn]
  simp; ring

/-- The angular mean of the squared dipole flux at fixed radii. The
scalars are its radial and tangential amplitudes for one electron. -/
theorem dipole_flux_angular_average {n : E} (hn : ‖n‖ = 1) (a b : ℝ) :
    (∫ v : S, ∫ u : S,
      let p := (v : E) - (3*⟪n,(v : E)⟫) • n
      let d := ⟪p,(u : E)⟫
      ‖(a*d) • (u : E) + b • (p - d • (u : E))‖^2 ∂σ ∂σ) =
      (2/3:ℝ)*a^2 + (4/3:ℝ)*b^2 := by
  have first (p : E) : (∫ u : S,
      ‖(a*⟪p,(u : E)⟫) • (u : E) + b • (p - ⟪p,(u : E)⟫ • (u : E))‖^2 ∂σ) =
      (a^2/3+2*b^2/3)*‖p‖^2 := by
    have eq (u : S) :
        ‖(a*⟪p,(u : E)⟫) • (u : E) + b • (p - ⟪p,(u : E)⟫ • (u : E))‖^2 =
          b^2*‖p‖^2 + (a^2-b^2)*⟪p,(u : E)⟫^2 := by
      simp only [norm_add_sq_real,norm_sub_sq_real,norm_smul,real_inner_smul_left,
        real_inner_smul_right,inner_sub_right,real_inner_self_eq_norm_sq,
        real_inner_comm (u : E) p,mul_pow,Real.norm_eq_abs,sq_abs,norm_eq_of_mem_sphere]
      ring
    simp_rw [eq]
    rw [integral_add (integrable_const _) ((integrable_of_continuous_sphere
      (by fun_prop : Continuous (fun u : S => ⟪p,(u : E)⟫^2))).const_mul _),
      integral_const_mul (a^2-b^2),angular_projection]
    simp
    ring
  dsimp only
  simp_rw [first]
  have tensor_norm (v : S) : ‖(v : E) - (3*⟪n,(v : E)⟫) • n‖^2 = 1+3*⟪n,(v : E)⟫^2 := by
    simp [norm_sub_sq_real,norm_smul,real_inner_smul_right,real_inner_comm (v : E) n,
      hn,norm_eq_of_mem_sphere,mul_pow]
    ring
  simp_rw [tensor_norm]
  rw [integral_const_mul,integral_add (integrable_const _) ((integrable_of_continuous_sphere
    (by fun_prop : Continuous (fun v : S => ⟪n,(v : E)⟫^2))).const_mul _),
    integral_const_mul,angular_projection,hn]
  simp
  ring

private noncomputable def partialCost (P : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :=
  cost (fun t => P (t,p.2)) p.1 * radialWeight p.2

private lemma partialCost_int (P : ℝ × ℝ → ℝ) (hp : ContDiff ℝ 1 P) {b : ℝ}
    (hout : ∀ t s, b < t ∨ b < s → P (t,s) = 0) : Integrable (partialCost P) ((Measure.prod ν ν)) := by
  have hd (t s : ℝ) : deriv (fun z => P (z,s)) t = fderiv ℝ P (t,s) (1,0) := by
    have h := (hp.differentiable (by simp) (t,s)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t s))
    exact h.deriv
  have hc : Continuous (partialCost P) := by
    change Continuous (fun p : ℝ × ℝ => _)
    simp only [partialCost, cost, hd, radialWeight]
    have := hp.continuous
    have := (hp.continuous_fderiv (by simp)).clm_apply (continuous_const (y := ((1,0) : ℝ × ℝ)))
    fun_prop
  rw [Measure.prod_restrict]
  apply (hc.continuousOn.integrableOn_compact ((isCompact_Icc (a := 0) (b := b)).prod (isCompact_Icc (a := 0) (b := b)))).of_forall_sdiff_eq_zero
    (measurableSet_Ioi.prod measurableSet_Ioi)
  rintro ⟨t,s⟩ ⟨hs,hb⟩
  change 0 < t ∧ 0 < s at hs
  have hh : b < t ∨ b < s := by
    by_contra! h
    exact hb ⟨⟨hs.1.le, h.1⟩, ⟨hs.2.le,h.2⟩⟩
  have dz : deriv (fun z => P (z,s)) t = 0 := by
    rcases hh with ht | h
    · exact zero_deriv (fun z hz => hout z s (.inl hz)) ht
    · simp [fun z => hout z s (.inr h)]
  simp [partialCost, cost, hout t s hh, dz]

private lemma reduce_first (P : ℝ × ℝ → ℝ) (hp : ContDiff ℝ 1 P) {b : ℝ}
    (hout : ∀ t s, b < t ∨ b < s → P (t,s) = 0) {n : E} (hn : ‖n‖ = 1)
    (V : E → E → ℝ)
    (hV : ∀ y ≠ 0, (fun x => V x y) = wave (axis n y) (fun r => exp (-r) * P (2*r,2*‖y‖)))
    (hi : Integrable (fun p : E × E => atomicHalf (fun x => V x p.2) p.1)
      (Measure.prod volume volume)) :
    (∫ p : E × E, atomicHalf (fun x => V x p.2) p.1 ∂Measure.prod volume volume) =
      (4/3 : ℝ) * ∫ p, partialCost P p ∂(Measure.prod ν ν) := by
  let J := fun s : ℝ => ∫ t in Ioi 0, cost (fun z => P (z,s)) t
  let Y := fun y : E => (2*π/3) * ‖axis n y‖^2 * J (2*‖y‖)
  have he : (fun y => ∫ x, atomicHalf (fun z => V z y) x) =ᵐ[volume] Y := by
    filter_upwards [hi.prod_left_ae, Measure.ae_ne (volume : Measure E) 0] with y hy hne
    change Integrable (atomicHalf (fun z => V z y)) at hy
    rw [hV y hne] at hy ⊢
    change (∫ x, _) = (2*π/3) * ‖axis n y‖^2 * J (2*‖y‖)
    exact half_integral (axis n y) (fun z => P (z,2*‖y‖)) (hp.comp (contDiff_id.prodMk contDiff_const))
      (fun z hz => hout z _ (.inl hz)) hy
  have hY : Integrable Y := hi.integral_prod_right.congr he
  rw [integral_prod_symm _ hi, integral_congr_ae he, polar_integral hY,
    integral_prod_symm _ (partialCost_int P hp hout)]
  have hs (r : ℝ) (hr : 0 < r) : (∫ w : S, Y (r • (w : E)) ∂σ) =
      (2*π/3) * (2*(exp (-r)/π)^2) * J (2*r) := by
    simp only [Y, norm_smul, Real.norm_eq_abs, abs_of_pos hr, norm_eq_of_mem_sphere, mul_one]
    rw [integral_mul_const, integral_const_mul, axis_shell hn hr]
  have hrow (s : ℝ) : (∫ t in Ioi 0, partialCost P (t,s)) = J s * radialWeight s := by
    simp only [partialCost,J,integral_mul_const]
  simp_rw [hrow]
  rw [setIntegral_congr_fun measurableSet_Ioi (g := fun r => (2/(3*π)) *
      (J (2*r) * radialWeight (2*r))) (fun r hr => by
        rw [hs r hr]
        have he : exp (-(2*r)) = exp (-r)^2 := by rw [← exp_nat_mul]; congr 1; push_cast; ring
        dsimp only [radialWeight]; rw [he]; field_simp),
    integral_const_mul, integral_comp_mul_left_Ioi (fun s => J s * radialWeight s) 0 (by norm_num : (0:ℝ)<2)]
  simp only [mul_zero, smul_eq_mul]; field_simp

private lemma smooth_profile (R : ℝ) : ContDiff ℝ 1 (localizedRadialTrial R) := by
  have ha (P : Poly) : ContDiff ℝ 1 (amplitude P) := by
    unfold amplitude
    apply ContDiff.div_const
    induction P with
    | nil => exact contDiff_const
    | cons a P ih =>
      change ContDiff ℝ 1 (fun p => a.value p + (P.map fun b => b.value p).sum)
      apply ContDiff.add _ ih
      unfold Term.value; fun_prop
  change ContDiff ℝ 1 (fun p : ℝ × ℝ => hydrogenCutoff R (p.1/2) * hydrogenCutoff R (p.2/2) *
    amplitude trial p)
  have := contDiff_hydrogenCutoff R
  have := ha trial
  fun_prop

private lemma profile_support {R : ℝ} (hR : 0 < R) (t s : ℝ) (h : R/2 < t ∨ R/2 < s) :
    localizedRadialTrial R (t,s) = 0 := by
  change hydrogenCutoff R (t/2) * hydrogenCutoff R (s/2) * _ = 0
  rcases h with h | h
  · rw [hydrogenCutoff_zero hR (by linarith : R/4 ≤ t/2)]; ring
  · rw [hydrogenCutoff_zero hR (by linarith : R/4 ≤ s/2)]; ring

private lemma orbital_polar (R : ℝ) (n x y : E) :
    localizedDipoleOrbital R n x y =
      exp (-‖x‖) * exp (-‖y‖) / π * (hydrogenDipole n x y / (‖x‖ * ‖y‖)) *
      localizedRadialTrial R (2*‖x‖,2*‖y‖) := by
  by_cases hx : x = 0
  · subst x
    simp [localizedDipoleOrbital, relativeDipoleTrial, hydrogenDipole]
  by_cases hy : y = 0
  · subst y
    simp [localizedDipoleOrbital, relativeDipoleTrial, hydrogenDipole]
  unfold localizedDipoleOrbital hydrogenProduct localizedSlater
  rw [relativeDipoleTrial_eq_amplitude n x y hx hy]
  change _ = _ * (hydrogenCutoff R (2*‖x‖/2) * hydrogenCutoff R (2*‖y‖/2) * _)
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0), mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  ring

private lemma wave_formula (n x y : E) (P : ℝ × ℝ → ℝ) :
    wave (axis n y) (fun r => exp (-r) * P (2*r,2*‖y‖)) x =
      exp (-‖x‖) * exp (-‖y‖) / π * (hydrogenDipole n x y / (‖x‖*‖y‖)) *
        P (2*‖x‖,2*‖y‖) := by
  simp only [wave, axis, tensor, real_inner_smul_left, inner_sub_left, hydrogenDipole,
    real_inner_comm y x, div_eq_mul_inv, mul_inv_rev]
  ring

/-- Exact six-dimensional shifted atomic diagonal for the localized dipole
correction, including both nuclear potentials and both electron gradients. -/
theorem localized_dipole_atomic_energy {R : ℝ} (hR : 0 < R) {n : E} (hn : ‖n‖ = 1) :
    (∫ p, shiftedAtomicMixedDensity (localizedDipoleOrbital R n) (localizedDipoleOrbital R n) p) =
      dipoleRadialEnergy (localizedRadialTrial R) := by
  let V := localizedDipoleOrbital R n
  let P := localizedRadialTrial R
  let Q := fun p : ℝ × ℝ => P p.swap
  let L := fun p : E × E => atomicHalf (fun z => V z p.2) p.1
  let H := fun p : E × E => atomicHalf (V p.1) p.2
  obtain ⟨hl,hr⟩ := localizedDipoleOrbital_gradients hR n
  obtain ⟨vl,vr⟩ := localizedDipoleOrbital_nuclear_terms hR n
  have mass := (localizedDipoleOrbital_sobolev hR n).1
  have il : Integrable L := by
    apply ((hl.div_const 2).add ((mass.div_const 2).sub vl)).congr
    filter_upwards with p; dsimp [L, V, atomicHalf, Function.uncurry]; ring
  have ir : Integrable H := by
    apply ((hr.div_const 2).add ((mass.div_const 2).sub vr)).congr
    filter_upwards with p; dsimp [H, V, atomicHalf, Function.uncurry]; ring
  have split (p : E × E) : shiftedAtomicMixedDensity V V p = L p + H p := by
    simp only [L,H,atomicHalf,shiftedAtomicMixedDensity,real_inner_self_eq_norm_sq]; ring
  have hp := smooth_profile R
  have hq : ContDiff ℝ 1 Q := hp.comp (contDiff_snd.prodMk contDiff_fst)
  have hz := profile_support hR
  have hqz (t s : ℝ) (h : R/2 < t ∨ R/2 < s) : Q (t,s) = 0 := hz s t h.symm
  have left := reduce_first P hp hz hn V (fun y _ => funext (fun x =>
    (orbital_polar R n x y).trans (wave_formula n x y P).symm)) il
  have right := reduce_first Q hq hqz hn (fun x y => V y x) (fun y _ => funext (fun x => by
    rw [wave_formula, show V y x = _ from orbital_polar R n y x]
    simp only [Q, Prod.swap_prod_mk, hydrogenDipole, real_inner_comm y x]; ring)) ir.swap
  change (∫ p, H p.swap ∂Measure.prod volume volume) = _ at right
  rw [integral_prod_swap] at right
  change (∫ p, shiftedAtomicMixedDensity V V p ∂Measure.prod volume volume) = _
  simp_rw [split]
  change Integrable L (Measure.prod volume volume) at il
  change Integrable H (Measure.prod volume volume) at ir
  change (∫ p, L p ∂Measure.prod volume volume) = _ at left
  rw [integral_add il ir, left, right, ← mul_add, ← integral_prod_swap (partialCost Q),
    ← integral_add (g := fun z : ℝ × ℝ => partialCost Q z.swap) (partialCost_int P hp hz) (partialCost_int Q hq hqz).swap]
  unfold dipoleRadialEnergy
  congr 1
  apply integral_congr_ae
  have hm : MeasurableSet (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := measurableSet_Ioi.prod measurableSet_Ioi
  have hae : ∀ᵐ p : ℝ × ℝ ∂(Measure.prod ν ν), 0 < p.1 ∧ 0 < p.2 := by
    apply (Measure.ae_prod_iff_ae_ae (p := fun p : ℝ × ℝ => 0 < p.1 ∧ 0 < p.2) hm).2
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact ⟨ht,hs⟩
  filter_upwards [hae] with p hp'
  change partialCost P p + partialCost Q p.swap =
    ((deriv (fun t => P (t,p.2)) p.1)^2 + (deriv (fun s => P (p.1,s)) p.2)^2 +
      2*(P p / p.1)^2 + 2*(P p / p.2)^2) * (radialWeight p.1 * radialWeight p.2)
  simp only [partialCost,cost,Q,Prod.swap_prod_mk, Prod.fst_swap, Prod.snd_swap,radialWeight]
  field_simp [hp'.1.ne',hp'.2.ne']; ring

/-- The spatial correction costs exactly the certified trial coefficient in
the large-separation limit. -/
theorem tendsto_spatial_dipole_atomic_energy {n : E} (hn : ‖n‖ = 1) :
    Tendsto (fun R => ∫ p, shiftedAtomicMixedDensity (localizedDipoleOrbital R n) (localizedDipoleOrbital R n) p)
      atTop (𝓝 (6313807 / 971504 : ℝ)) := by
  apply tendsto_localized_radial_energy.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR using (localized_dipole_atomic_energy hR hn).symm

end QM.Dispersion
