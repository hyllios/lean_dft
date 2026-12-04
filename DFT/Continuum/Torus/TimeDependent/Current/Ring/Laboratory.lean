/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis, Codex
-/
import DFT.Continuum.Torus.TimeDependent.Current.Ring.Galerkin.MovingSolution
import DFT.Continuum.Torus.TimeDependent.Current.Ring.Flow.GaugeField

/-!
# Return from moving coordinates to laboratory coordinates on the ring

Translate back and remove the spatially constant quantum phase. This recovers the
physical current in the laboratory and the Hamiltonian with uniform vector potential.
-/

open QM.ManyBody.Torus QM.ManyBody.Torus.Ring

namespace DFT.Continuum.Torus.TimeDependent.Current.Ring

open DFT.Continuum.Torus.TDDFT QM.ManyBody.Torus
open DFT.Continuum.Torus.TDDFT.RingCurrent QM.ManyBody.Torus.Ring
open DFT.Continuum.Torus.TimeDependent.Density

open Complex Set Filter Topology ForMathlib UnitAddTorus MeasureTheory
open scoped ComplexConjugate lp ENNReal

variable {N : ℕ}

/-- Opposite displacements cancel on each Fourier mode. -/
theorem undo_displacement (d : ℝ) (f : Fn 1) :
    translateField (-d) (translateField d f) = f := by
  funext k
  simp [translateField, translationPhase, ← mul_assoc, ← exp_add]

private theorem rhoBil_phase [NeZero N] {z : ℂ} (hz : ‖z‖ = 1) (u v : Wf N 1) :
    rhoBil (z • u) (z • v) = rhoBil u v := by
  have e : conj z * z = 1 := by simp [Complex.conj_mul', hz]
  funext k
  apply congrArg ((N : ℂ) * ·)
  apply tsum_congr
  intro p
  simp only [Pi.smul_apply, smul_eq_mul, map_mul]
  linear_combination (conj (u p) * v (Function.update p 0 (p 0 + k))) * e

/-- The laboratory state from displacement d and spatially constant phase θ. -/
noncomputable def labState (d θ : ℝ) (φ : Wf N 1) : Wf N 1 :=
  exp ((-θ : ℝ) * I) • translateState (-d) φ

theorem labState_observables [NeZero N] (d θ : ℝ) (φ : Wf N 1) :
    density (labState d θ φ) = translateField (-d) (density φ) ∧
    paramagnetic (labState d θ φ) = translateField (-d) (paramagnetic φ) := by
  let z := exp ((-θ : ℝ) * I)
  have hz : ‖z‖ = 1 := norm_exp_ofReal_mul_I _
  have dg : derivCoeff (labState d θ φ) 0 = z • translateState (-d) (derivCoeff φ 0) := by
    ext p
    simp only [labState, z, derivCoeff, translateState, Pi.smul_apply, smul_eq_mul]
    ring
  constructor
  · exact (rhoBil_phase hz _ _).trans (rhoBil_translate ..)
  · funext k
    simp only [paramagnetic]
    rw [dg]
    simp only [labState, ← show z = exp ((-θ : ℝ) * I) from rfl,
      rhoBil_phase hz, rhoBil_translate, translateField, paramagnetic]
    ring

/-- The equation in the laboratory with scalar potential V translated back, uniform
vector potential a, drift −2aP and constant term Na². -/
theorem labState_equation {S : Set ℝ} {t a : ℝ} {d θ : ℝ → ℝ}
    (hd : HasDerivWithinAt d (-2*a) S t) (hθ : HasDerivWithinAt θ ((N : ℝ)*a^2) S t)
    (w V : Fn 1) (φ : ℝ → Wf N 1)
    (he : ∀ p, HasDerivWithinAt (fun s => φ s p) (-I * hamAct w V (φ t) p) S t)
    (p : Fin N → Mom 1) :
    let ψ s := labState (d s) (θ s) (φ s)
    HasDerivWithinAt (fun s => ψ s p) (-I * (hamAct w (translateField (-d t) V) (ψ t) p +
      ((-2*a*kComp (totalMom p) 0 + N*a^2 : ℝ) : ℂ) * ψ t p)) S t := by
  let K := kComp (totalMom p) 0
  have drift := ((hd.neg.mul_const K).ofReal_comp.mul_const I).cexp
  have phase := (hθ.neg.ofReal_comp.mul_const I).cexp
  apply (phase.mul (drift.mul (he p))).congr_deriv
  simp only [labState, hamAct_smul, hamAct_translate, Pi.smul_apply, smul_eq_mul,
    translateState, translationPhase, K, Pi.neg_apply, Pi.mul_apply]
  push_cast
  ring

/-- A strong state derivative gives the derivative of each momentum coefficient. -/
theorem state_mode_deriv {φ v : ℝ → Wf N 1} {T : ℝ} (hv : HasDerivL2N φ v T)
    (hφ : ∀ t ∈ Icc 0 T, MemL2N (φ t)) {t : ℝ} (ht : t ∈ Icc 0 T) (p : Fin N → Mom 1) :
    HasDerivWithinAt (fun s => φ s p) (v t p) (Icc 0 T) t := by
  rw [hasDerivWithinAt_iff_tendsto_slope, tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ (by simpa using (hv.2 t ht).sqrt)
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hm := ((MemL2N.smul (s-t)⁻¹ ((hφ s hs.1).sub (hφ t ht))).sub (hv.1 t ht))
  have le := hm.le_tsum p (fun k _ => sq_nonneg _)
  simpa only [normL2SqN, slope_def_module, Pi.smul_apply, Pi.sub_apply] using
    (le_abs_self _).trans (Real.abs_le_sqrt le)

/-- Translation and a uniform phase preserve the magnitude of each many-body mode. -/
theorem lab_norm (d θ : ℝ) (f : Wf N 1) (k : Fin N → Mom 1) :
    ‖labState d θ f k‖ = ‖f k‖ := by
  simp only [labState, translateState, translationPhase, Pi.smul_apply, smul_eq_mul, norm_mul,
    norm_exp_ofReal_mul_I, one_mul]

private theorem lab_increment (d θ : ℝ) (f g : Wf N 1) (k : Fin N → Mom 1) :
    ‖labState d θ f k - labState d θ g k‖ = ‖f k - g k‖ := by
  simpa only [labState, translateState, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, mul_sub] using
    lab_norm d θ (f-g) k

private theorem lab_fixed {T : ℝ} {d θ : ℝ → ℝ} (cd : ContinuousOn d (Icc 0 T))
    (cθ : ContinuousOn θ (Icc 0 T)) (w : (Fin N → Mom 1) → ℝ) (hw : ∀ k, 0 ≤ w k)
    (v : Wf N 1) (hm : Summable fun k => w k * ‖v k‖^2) (t : ℝ) (ht : t ∈ Icc 0 T) :
    Tendsto (fun s => ∑' k, w k * ‖(labState (d s) (θ s) v-labState (d t) (θ t) v) k‖^2)
      (𝓝[Icc 0 T] t) (𝓝 0) := by
  let u s := labState (d s) (θ s) v
  have hs s : Summable (fun k => w k * ‖u s k‖^2) := by simpa only [u,lab_norm] using hm
  apply rg_radon_riesz (x := u) (x₀ := u t) hw (Eventually.of_forall hs) (hs t)
  · intro k
    change ContinuousWithinAt (fun s => exp ((-θ s : ℝ) * I) *
      (exp ((-d s * kComp (totalMom k) 0 : ℝ) * I) * v k)) (Icc 0 T) t
    have h₁ (c : ℂ) : ContinuousOn (fun s => ((-θ s : ℝ) : ℂ)*c) (Icc 0 T) := (Complex.continuous_ofReal.comp_continuousOn cθ.neg).mul continuousOn_const
    have h₂ (c : ℂ) : ContinuousOn (fun s => ((-d s*kComp (totalMom k) 0 : ℝ) : ℂ)*c) (Icc 0 T) := (Complex.continuous_ofReal.comp_continuousOn
      (cd.neg.mul (continuousOn_const (c := kComp (totalMom k) 0)))).mul continuousOn_const
    exact ((Complex.continuous_exp.comp_continuousOn (h₁ (c := I))).mul
      ((Complex.continuous_exp.comp_continuousOn (h₂ (c := I))).mul continuousOn_const)) t ht
  · simp only [u, lab_norm]; exact tendsto_const_nhds

private theorem lab_weighted {T : ℝ} {d θ : ℝ → ℝ} (cd : ContinuousOn d (Icc 0 T))
    (cθ : ContinuousOn θ (Icc 0 T)) (w : (Fin N → Mom 1) → ℝ) (hw : ∀ k, 0 ≤ w k)
    (f : ℝ → Wf N 1) (hm : ∀ t ∈ Icc 0 T, Summable fun k => w k * ‖f t k‖^2)
    (hc : ∀ t ∈ Icc 0 T, Tendsto (fun s => ∑' k, w k * ‖(f s-f t) k‖^2)
      (𝓝[Icc 0 T] t) (𝓝 0)) (t : ℝ) (ht : t ∈ Icc 0 T) :
    Tendsto (fun s => ∑' k, w k * ‖(labState (d s) (θ s) (f s) -
      labState (d t) (θ t) (f t)) k‖^2) (𝓝[Icc 0 T] t) (𝓝 0) := by
  let L (s : ℝ) := labState (N := N) (d s) (θ s)
  let M (g : Wf N 1) := ∑' k, w k * ‖g k‖^2
  have mem s r (hr : r ∈ Icc 0 T) : Summable (fun k => w k * ‖L s (f r) k‖^2) := by
    simpa only [L, lab_norm] using hm r hr
  have fixed := lab_fixed cd cθ w hw (f t) (hm t ht) t ht
  have bound := ((hc t ht).const_mul 2).add (fixed.const_mul 2)
  simp only [mul_zero, add_zero] at bound
  apply squeeze_zero' (Eventually.of_forall fun _ => tsum_nonneg fun k =>
    mul_nonneg (hw k) (sq_nonneg _)) _ bound
  filter_upwards [self_mem_nhdsWithin] with s hs
  let x := L s (f s)
  let y := L s (f t)
  let z := L t (f t)
  have diff : (x-z)-(y-z) = x-y := by abel
  have hxy := summable_weighted_sub hw (mem s s hs) (mem s t ht)
  change Summable (fun k => w k * ‖(x-y) k‖^2) at hxy
  rw [← diff] at hxy
  have h := tsum_weighted_le (a := x-z) (b := y-z) hw
    (summable_weighted_sub hw (mem s s hs) (mem t t ht))
    (summable_weighted_sub hw (mem s t ht) (mem t t ht)) hxy
  rw [diff, add_comm] at h
  simpa only [x,y,z,L,Pi.sub_apply,lab_increment] using h

/-- Time-dependent rigid translation and a uniform phase preserve strong H² continuity. -/
theorem lab_h2 {T : ℝ} {d θ : ℝ → ℝ} {φ : ℝ → Wf N 1}
    (cd : ContinuousOn d (Icc 0 T)) (cθ : ContinuousOn θ (Icc 0 T)) (hf : ContHsN 2 φ T) :
    ContHsN 2 (fun t => labState (d t) (θ t) (φ t)) T := by
  refine ⟨fun t ht => ?_, lab_weighted cd cθ _ (fun k => add_nonneg zero_le_one (sq_nonneg _))
    φ hf.1 hf.2⟩
  simpa only [MemHsN, lab_norm] using hf.1 t ht

/-- Time-dependent rigid translation and a uniform phase preserve the mixed Sobolev class. -/
theorem lab_mixed {T : ℝ} {d θ : ℝ → ℝ} {φ : ℝ → Wf N 1}
    (cd : ContinuousOn d (Icc 0 T)) (cθ : ContinuousOn θ (Icc 0 T)) (hf : ContH12 φ T) :
    ContH12 (fun t => labState (d t) (θ t) (φ t)) T := by
  refine ⟨fun t ht => ?_, lab_weighted cd cθ _ (fun k => mul_nonneg
    (add_nonneg zero_le_one (sq_nonneg _)) (add_nonneg zero_le_one (kSqN_nonneg k))) φ hf.1 hf.2⟩
  simpa only [MemH12, lab_norm] using hf.1 t ht

private theorem lab_l2 {T : ℝ} {d θ : ℝ → ℝ} {φ : ℝ → Wf N 1}
    (cd : ContinuousOn d (Icc 0 T)) (cθ : ContinuousOn θ (Icc 0 T)) (hf : ContL2N φ T) :
    ContL2N (fun t => labState (d t) (θ t) (φ t)) T := by
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · simpa only [MemL2N, lab_norm] using hf.1 t ht
  · simpa only [one_mul, normL2SqN] using lab_weighted cd cθ (fun _ => 1) (fun _ => zero_le_one) φ
      (by simpa only [one_mul, MemL2N] using hf.1) (by simpa only [one_mul, normL2SqN] using hf.2) t ht

private theorem h2_controls_drift {T : ℝ} {ψ : ℝ → Wf N 1} (h : ContHsN 2 ψ T) :
    ContL2N ψ T ∧ ContL2N (fun t => momentum (ψ t)) T := by
  refine ⟨⟨fun t ht => (h.1 t ht).memL2N, fun t ht => ?_⟩,
    ⟨fun t ht => (momentum_bound (ne_memHsN_one (h.1 t ht)).1).1, fun t ht => ?_⟩⟩
  · apply squeeze_zero' (Eventually.of_forall fun _ => ne_normL2SqN_nonneg _) _ (h.2 t ht)
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact ne_normL2SqN_le_H2 (ne_memHsN_sub (h.1 s hs) (h.1 t ht))
  · have lim := ((h.2 t ht).const_mul 2).const_mul (N : ℝ)
    apply squeeze_zero' (Eventually.of_forall fun _ => ne_normL2SqN_nonneg _) _ (by simpa using lim)
    filter_upwards [self_mem_nhdsWithin] with s hs
    have lower := ne_memHsN_one (ne_memHsN_sub (h.1 s hs) (h.1 t ht))
    have e : momentum (ψ s-ψ t) = momentum (ψ s)-momentum (ψ t) := by
      ext k; simp [momentum, rgMul, mul_sub]
    rw [← e]
    exact (momentum_bound lower.1).2.trans (mul_le_mul_of_nonneg_left lower.2 (Nat.cast_nonneg _))

private noncomputable def vec (ψ : Wf N 1) : ℓ²(Fin N → Mom 1, ℂ) := by
  classical
  exact if h : Memℓp ψ 2 then ⟨ψ,h⟩ else 0

private lemma vec_apply {ψ : Wf N 1} (hm : MemL2N ψ) : ⇑(vec ψ) = ψ := by
  have h : Memℓp ψ 2 := by rw [memℓp_gen_iff (by norm_num)]; simpa [MemL2N] using hm
  simp only [vec, dite_eq_left h]

private lemma vec_norm (u : ℓ²(Fin N → Mom 1, ℂ)) :
    ‖u‖^2 = normL2SqN (u : Wf N 1) := by
  simpa only [normL2SqN, ENNReal.toReal_ofNat, Real.rpow_two] using
    lp.norm_rpow_eq_tsum (p := 2) (by norm_num) u

private lemma vec_cont {T : ℝ} {ψ : ℝ → Wf N 1} (hm : ∀ t ∈ Icc 0 T, MemL2N (ψ t)) :
    ContinuousOn (fun t => vec (ψ t)) (Icc 0 T) ↔ ContL2N ψ T := by
  have eqn t (ht : t ∈ Icc 0 T) : (fun s => ‖vec (ψ s)-vec (ψ t)‖^2)
      =ᶠ[𝓝[Icc 0 T] t] fun s => normL2SqN (ψ s-ψ t) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [vec_norm, lp.coeFn_sub, vec_apply (hm s hs), vec_apply (hm t ht)]
  refine ⟨fun hc => ⟨hm, fun t ht => ?_⟩, fun hc t ht => ?_⟩
  · exact (((tendsto_sq_zero_iff fun _ => norm_nonneg _).2
      (tendsto_iff_norm_sub_tendsto_zero.1 (hc t ht))).congr' (eqn t ht))
  · exact tendsto_iff_norm_sub_tendsto_zero.2 ((tendsto_sq_zero_iff fun _ => norm_nonneg _).1
      ((hc.2 t ht).congr' (eqn t ht).symm))

/-- Continuous drift and scalar phase rates give a strong L² derivative from mode derivatives. -/
theorem lab_deriv_trajectory {T : ℝ} {ψ q : ℝ → Wf N 1} {a d θ : ℝ → ℝ} {b : ℝ → ℂ}
    (cd : ContinuousOn d (Icc 0 T)) (cθ : ContinuousOn θ (Icc 0 T))
    (ca : ContinuousOn a (Icc 0 T)) (cb : ContinuousOn b (Icc 0 T))
    (hp : ContHsN 2 ψ T) (hq : ContL2N q T)
    (mode : ∀ t ∈ Icc 0 T, ∀ k, HasDerivWithinAt (fun s => ψ s k)
      (labState (d t) (θ t) (q t) k +
        (2*(a t : ℂ)*I) * momentum (ψ t) k - (I*N*b t) * ψ t k) (Icc 0 T) t) :
    ∃ r : ℝ → Wf N 1, HasDerivL2N ψ r T ∧ ContL2N r T := by
  have cp := h2_controls_drift hp
  let Q t := labState (d t) (θ t) (q t)
  have cq : ContL2N Q T := lab_l2 cd cθ hq
  let F t := vec (Q t) + (2*(a t : ℂ)*I) • vec (momentum (ψ t)) -
    (I*N*b t) • vec (ψ t)
  have ac := Complex.continuous_ofReal.comp_continuousOn ca
  have cF : ContinuousOn F (Icc 0 T) :=
    ((vec_cont cq.1).mpr cq |>.add (((continuousOn_const.mul ac).mul continuousOn_const).smul
      ((vec_cont cp.2.1).mpr cp.2))).sub ((continuousOn_const.mul cb).smul
      ((vec_cont cp.1.1).mpr cp.1))
  have hr t : MemL2N (F t : Wf N 1) := by
    have h : Memℓp (F t : Wf N 1) 2 := (F t).prop
    rw [memℓp_gen_iff (by norm_num)] at h
    simpa [MemL2N] using h
  have eqF t : vec (F t : Wf N 1) = F t := lp.ext (vec_apply (hr t))
  have deriv t (ht : t ∈ Icc 0 T) : HasDerivWithinAt (fun s => vec (ψ s)) (F t) (Icc 0 T) t := by
    apply lp.hasDerivWithinAt_of_apply cF _ ht
    intro k u hu
    have h := (mode u hu k).congr (fun s hs => congrFun (vec_apply (cp.1.1 s hs)) k)
      (congrFun (vec_apply (cp.1.1 u hu)) k)
    apply h.congr_deriv
    simp only [F, lp.coeFn_add, lp.coeFn_sub, lp.coeFn_smul, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, vec_apply (cq.1 u hu), vec_apply (cp.1.1 u hu),
      vec_apply (cp.2.1 u hu), Q]
  refine ⟨fun t => (F t : Wf N 1), ⟨fun t _ => hr t, fun t ht => ?_⟩,
    (vec_cont (fun t _ => hr t)).mp (by simpa only [eqF] using cF)⟩
  have limit := (tendsto_iff_norm_sub_tendsto_zero.1
    (hasDerivWithinAt_iff_tendsto_slope.mp (deriv t ht))).pow 2
  simp only [zero_pow (by decide : 2 ≠ 0)] at limit
  apply limit.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [vec_norm, slope_def_module, lp.coeFn_sub, lp.coeFn_smul, lp.coeFn_sub,
    vec_apply (cp.1.1 s hs.1), vec_apply (cp.1.1 t ht)]

/-- From a compatible initial state in the uniform gauge, the laboratory evolution
reproduces the prescribed density and full current and solves the minimally coupled
Schrödinger equation at every momentum. Its scalar and circulating potentials also
give an admissible temporal-gauge field with the specified initial coefficients. -/
theorem Data.laboratory_solution [NeZero N] {fermionic : Bool} {ψ₀ : State N} {J n n' n'' : ℝ → Field}
    {T c : ℝ} (hd : Data fermionic ψ₀ J n n' n'' T c) {w : Fn 1} (hw : VeeAssumption w)
    {A₀ : Fn 1} (hA₀ : MemHs 2 A₀) (r₀ : IsReal A₀)
    (x₀ : exchangeSector N 1 fermionic) (hx : MemH12 x₀.val) (hx₂ : MemHsN 2 x₀.val)
    (hunit : ‖x₀‖ = 1) (hden : density x₀.val = mFourierCoeff (n 0))
    (hcur : paramagnetic x₀.val = mFourierCoeff (J 0) + (2*(A₀ 0).re) • mFourierCoeff (n 0)) :
    ∃ τ ∈ Ioc 0 T, ∃ ψ : ℝ → Wf N 1, ∃ a : ℝ → ℝ, ∃ V χ : ℝ → Fn 1, ∃ A : ℝ → Field,
      ψ 0 = x₀.val ∧ a 0 = (A₀ 0).re ∧ AdmissiblePot V τ ∧ ContHs 2 χ τ ∧
      HasDerivHs 2 χ V τ ∧ (∀ t ∈ Icc 0 τ, IsReal (χ t)) ∧ χ 0 = primitive A₀ ∧
      Admissible A τ ∧ mFourierCoeff (A 0) = A₀ ∧ InClass ψ τ ∧ ContH12 ψ τ ∧
      ∀ t ∈ Icc 0 τ, mFourierCoeff (A t) = a t • uniformMode + dx (χ t) ∧
        IsSymm fermionic (ψ t) ∧ normL2SqN (ψ t) = 1 ∧ density (ψ t) = mFourierCoeff (n t) ∧
        paramagnetic (ψ t) - (2*a t) • density (ψ t) = mFourierCoeff (J t) ∧
        ∀ k, HasDerivWithinAt (fun s => ψ s k) (-I * (hamAct w (V t) (ψ t) k +
          ((-2*a t*kComp (totalMom k) 0 + N*(a t)^2 : ℝ) : ℂ) * ψ t k)) (Icc 0 τ) t := by
  obtain ⟨τ, hτ, x, p, U, init, ip, unit, ⟨α, cα, dp⟩, _, mixed, pot, sol, obs⟩ :=
    hd.moving_solution hw x₀ hx hx₂ hunit (A₀ 0).re hden hcur
  let a t := (p t).1
  let d t := (p t).2
  let φ t : Wf N 1 := (x t).val
  have da t (ht : t ∈ Icc 0 τ) : HasDerivWithinAt a (α t) (Icc 0 τ) t :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t (dp t ht)
  have dd t (ht : t ∈ Icc 0 τ) : HasDerivWithinAt d (-2*a t) (Icc 0 τ) t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t (dp t ht)
  have ca : ContinuousOn a (Icc 0 τ) := fun t ht => (da t ht).continuousWithinAt
  have cd : ContinuousOn d (Icc 0 τ) := fun t ht => (dd t ht).continuousWithinAt
  let V t := translateField (-d t) (U t)
  have vpot : AdmissiblePot V τ := ⟨translate_contHs pot.1 cd.neg, fun t ht =>
    ⟨translateField_real _ (pot.2 t ht).1, by simp [V, translateField, (pot.2 t ht).2]⟩⟩
  have ia : a 0 = (A₀ 0).re := congrArg Prod.fst ip
  obtain ⟨χ, A, cχ, dχ, rχ, iχ, adm, iA, form⟩ :=
    temporal_gauge_field hτ.1.le hA₀ r₀ da cα ia vpot
  let f t := (N : ℝ)*(a t)^2
  have cf : ContinuousOn f (Icc 0 τ) := continuousOn_const.mul (ca.pow 2)
  let g := IccExtend hτ.1.le ((Icc 0 τ).domRestrict f)
  have cg : Continuous g := continuous_IccExtend_iff.mpr (continuousOn_iff_continuous_domRestrict.mp cf)
  let θ t := ∫ s in (0 : ℝ)..t, g s
  have phase t (ht : t ∈ Icc 0 τ) : HasDerivWithinAt θ (f t) (Icc 0 τ) t := by
    have e : g t = f t := IccExtend_of_mem _ _ ht
    rw [← e]
    exact (cg.integral_hasStrictDerivAt 0 t).hasDerivAt.hasDerivWithinAt
  let ψ t := labState (d t) (θ t) (φ t)
  have iz : ψ 0 = x₀.val := by
    funext k
    simp [ψ, labState, d, θ, φ, translateState, translationPhase, ip, init]
  have cθ : ContinuousOn θ (Icc 0 τ) := fun t ht => (phase t ht).continuousWithinAt
  have h2 : ContHsN 2 ψ τ := lab_h2 cd cθ sol.1
  have h12 : ContH12 ψ τ := lab_mixed cd cθ mixed
  obtain ⟨q, dq, cq, eqn⟩ := sol.2.2
  have evolution t (ht : t ∈ Icc 0 τ) (k : Fin N → Mom 1) :
      HasDerivWithinAt (fun s => ψ s k) (-I * (hamAct w (V t) (ψ t) k +
        ((-2*a t*kComp (totalMom k) 0 + N*(a t)^2 : ℝ) : ℂ) * ψ t k)) (Icc 0 τ) t := by
    apply labState_equation (dd t ht) (phase t ht)
    intro k
    apply (state_mode_deriv dq (fun s hs => (sol.1.1 s hs).memL2N) ht k).congr_deriv
    have h := congrFun (eqn t ht) k
    change I * q t k = hamAct w (U t) (φ t) k at h
    rw [← h]
    simp [← mul_assoc]
  have strong := lab_deriv_trajectory cd cθ ca
    ((Complex.continuous_ofReal.comp_continuousOn ca).pow 2) h2 cq (fun t ht k =>
    (evolution t ht k).congr_deriv (by
      have e := congrFun (eqn t ht) k
      change I*q t k = hamAct w (U t) (φ t) k at e
      simp only [ψ,V,labState,hamAct_smul,hamAct_translate,Pi.smul_apply,smul_eq_mul,
        momentum,rgMul,translateState,← e]
      push_cast
      ring_nf
      all_goals simp [I_sq] <;> ring))
  refine ⟨τ, hτ, ψ, a, V, χ, A, iz, ia, vpot, cχ, dχ, rχ, iχ, adm, iA,
    ⟨h2, h12.bdd, strong⟩, h12, ?_⟩
  intro t ht
  have ⟨dens, curr⟩ := obs t ht
  have ⟨ld, lj⟩ := labState_observables (d t) (θ t) (φ t)
  change density (ψ t) = translateField (-d t) (density (φ t)) at ld
  change paramagnetic (ψ t) = translateField (-d t) (paramagnetic (φ t)) at lj
  refine ⟨form t ht, ?_, ?_, ld.trans ?_, ?_, evolution t ht⟩
  · intro σ k
    simp only [ψ, labState, translateState, Pi.smul_apply, smul_eq_mul, ne_totalMom_comp,
      φ, (x t).prop σ k]
    ring
  · have e := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (x t).val
    have eqnorm : ‖x t‖^2 = normL2SqN (φ t) := by simpa [normL2SqN,φ] using e
    simpa only [ψ, normL2SqN, lab_norm, unit t ht, one_pow] using eqnorm.symm
  · rw [dens]; exact undo_displacement ..
  · have e := congrArg (translateField (-d t)) curr
    rw [undo_displacement] at e
    rw [← e, ld, lj]
    funext k
    simp only [translateField, Pi.sub_apply, Pi.smul_apply, Complex.real_smul]
    ring

end DFT.Continuum.Torus.TimeDependent.Current.Ring
