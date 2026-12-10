/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import ForMathlib.MeasureTheory.Integral.HalfLineRiemann
import QM.Dispersion.RetardedMatsubara
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Zero-temperature limit for dielectric half-spaces

## Main results

* `DielectricSpectrum.absolute_integrability` controls the continuum integral.
* `DielectricSpectrum.zero_temperature_limit` takes the limit of the primed Matsubara free energy.
-/

open scoped NNReal
open Filter MeasureTheory Set Real Topology

namespace QM.Dispersion

/-- Temperature-independent imaginary-frequency response on the nonnegative axis. -/
structure DielectricSpectrum where
  left : ℝ≥0 → ℝ
  right : ℝ≥0 → ℝ
  left_cont : Continuous left
  right_cont : Continuous right
  left_ge : ∀ ξ, 1 ≤ left ξ
  right_ge : ∀ ξ, 1 ≤ right ξ
  D : ℝ
  c : ℝ
  ℏ : ℝ
  gap_pos : 0 < D
  speed_pos : 0 < c
  hbar_pos : 0 < ℏ

namespace DielectricSpectrum

variable (s : DielectricSpectrum)

/-- Continuum kernel with physical imaginary frequency and transverse momentum. -/
noncomputable def kernel (p : Polarization) (ξ q : ℝ) :=
  spectralLog p s.D (s.left ξ.toNNReal) (s.right ξ.toNNReal) (ξ / s.c) q

private noncomputable def envelope (D q : ℝ) := (q + D⁻¹) * exp (-(D * q))

private lemma envelope_int {D : ℝ} (hD : 0 < D) : IntegrableOn (envelope D) (Ioi 0) := by
  have he := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hD) 0).const_mul D⁻¹
  unfold envelope
  simpa [Pi.add_def, add_mul, neg_mul] using (Lifshitz.integrableOn_Ioi_mul_exp_neg_mul hD).add he

private lemma product_bounds (p : Polarization) {q u a b : ℝ} (hq : 0 < q) (hu : 0 ≤ u)
    (ha : 1 ≤ a) (hb : 1 ≤ b) :
    let r := fresnelAmplitude p a u q * fresnelAmplitude p b u q
    0 ≤ r ∧ r ≤ 1 := by
  let i (e : ℝ) (h : 1 ≤ e) : DielectricInterface := ⟨q, u,1, e, hq.le, hu, Or.inl hq.ne',
    one_pos, h⟩
  have H (e : ℝ) (h : 1 ≤ e) := (i e h).reflection_bounds
  simp only [i, DielectricInterface.teReflection, DielectricInterface.tmReflection,
    DielectricInterface.vacuumDecay, DielectricInterface.materialDecay, div_one] at H
  obtain ⟨⟨hl, hl'⟩,⟨hm, hm'⟩⟩ := H a ha
  obtain ⟨⟨hr, hr'⟩,⟨hn, hn'⟩⟩ := H b hb
  cases p with
  | te =>
    refine ⟨mul_nonneg_of_nonpos_of_nonpos hl' hr', ?_⟩
    have bound {x y : ℝ} (hx : -1 < x) (hy : -1 < y) (hy' : y ≤ 0) : x * y ≤ 1 := by
      nlinarith [mul_nonneg (by linarith : 0 ≤ 1 + x) (neg_nonneg.mpr hy')]
    exact bound hl hr hr'
  | tm => exact ⟨mul_nonneg hm hn, (mul_le_of_le_one_right hm hn'.le).trans hm'.le⟩

private lemma momentum_bound (p : Polarization) {ξ q : ℝ} (hξ : 0 ≤ ξ) (hq : 0 < q) :
    ‖s.kernel p ξ q‖ ≤ envelope s.D q * exp (-(s.D / s.c) * ξ) := by
  let u := ξ / s.c
  let k := √(q ^ 2 + u ^ 2)
  let r := fresnelAmplitude p (s.left ξ.toNNReal) u q * fresnelAmplitude p (s.right ξ.toNNReal) u q
  have hu : 0 ≤ u := div_nonneg hξ s.speed_pos.le
  obtain ⟨hr, hr'⟩ := product_bounds p hq hu (s.left_ge ξ.toNNReal) (s.right_ge ξ.toNNReal)
  have hkq : q ≤ k := le_sqrt_of_sq_le (by linarith [sq_nonneg u])
  have hku : u ≤ k := le_sqrt_of_sq_le (by linarith [sq_nonneg q])
  let x := r * exp (-(2 * s.D * k))
  have hx : 0 ≤ x := mul_nonneg hr (exp_pos _).le
  have hx1 : x ≤ exp (-(s.D * q)) * exp (-(s.D / s.c) * ξ) := by
    apply (mul_le_of_le_one_left (exp_pos _).le hr').trans
    rw [← exp_add, exp_le_exp]
    have h := mul_le_mul_of_nonneg_left (add_le_add hkq hku) s.gap_pos.le
    dsimp [u] at h
    simp only [div_eq_mul_inv] at h ⊢
    linarith only [h]
  let t := s.D * q
  have ht : 0 < t := mul_pos s.gap_pos hq
  have hcut : x ≤ exp (-t) := hx1.trans (mul_le_of_le_one_right (exp_pos _).le
    (exp_le_one_iff.mpr (by nlinarith [div_pos s.gap_pos s.speed_pos])))
  have hc : exp (-t) < 1 := exp_lt_one_iff.mpr (by linarith)
  have h1 : 0 < 1 - x := by linarith
  have hlog : -log (1 - x) ≤ x / (1 - exp (-t)) := by
    calc
      _ ≤ (1 - x)⁻¹ - 1 := by linarith [one_sub_inv_le_log_of_pos h1]
      _ = x / (1 - x) := by field_simp; ring
      _ ≤ _ := div_le_div_of_nonneg_left hx (by linarith) (by linarith)
  have hfrac : q / (1 - exp (-t)) ≤ q + s.D⁻¹ := by
    apply (div_le_iff₀ (by linarith)).2
    rw [exp_neg]
    have hD := s.gap_pos
    have he := exp_pos t
    field_simp
    dsimp [t] at *
    nlinarith [add_one_le_exp (s.D * q)]
  change ‖q * log (1 - x)‖ ≤ _
  rw [norm_mul, Real.norm_of_nonneg hq.le, Real.norm_eq_abs, abs_of_nonpos
    (log_nonpos h1.le (by linarith))]
  calc
    _ ≤ q * ((exp (-t) * exp (-(s.D / s.c) * ξ)) / (1 - exp (-t))) :=
      mul_le_mul_of_nonneg_left (hlog.trans (div_le_div_of_nonneg_right hx1 (by linarith))) hq.le
    _ = (q / (1 - exp (-t))) * (exp (-t) * exp (-(s.D / s.c) * ξ)) := by ring
    _ ≤ _ := by
      unfold envelope
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right hfrac (by positivity)

private lemma measurable_kernel (p : Polarization) :
    Measurable fun z : ℝ × ℝ => s.kernel p z.1 z.2 := by
  have hl := s.left_cont.measurable
  have hr := s.right_cont.measurable
  cases p <;> unfold kernel spectralLog fresnelAmplitude <;> dsimp only <;> fun_prop

private lemma kernel_int (p : Polarization) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    IntegrableOn (s.kernel p ξ) (Ioi 0) := by
  apply ((envelope_int s.gap_pos).mul_const (exp (-(s.D / s.c) * ξ))).mono'
    ((s.measurable_kernel p).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with q hq
  exact s.momentum_bound p hξ hq

theorem absolute_integrability (p : Polarization) :
    Integrable (fun z : ℝ × ℝ => s.kernel p z.1 z.2)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
  have hb := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (div_pos s.gap_pos s.speed_pos)) 0).mul_prod
    (envelope_int s.gap_pos)
  apply hb.mono' (s.measurable_kernel p).aestronglyMeasurable
  apply (Measure.ae_prod_iff_ae_ae (by
    apply measurableSet_le (s.measurable_kernel p).norm
    unfold envelope
    fun_prop)).2
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with ξ hξ
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with q hq
  exact (s.momentum_bound p (le_of_lt hξ) hq).trans_eq (mul_comm _ _)

private lemma kernel_cont (p : Polarization) {q ξ : ℝ} (hq : 0 < q) (hξ : 0 ≤ ξ) :
    ContinuousAt (fun x => s.kernel p x q) ξ := by
  let u := ξ / s.c
  let k := √(q ^ 2 + u ^ 2)
  have hk : 0 < k := sqrt_pos.2 (by dsimp [u]; positivity)
  have he (e : ℝ) (h : 1 ≤ e) : 0 < √(q ^ 2 + e * u ^ 2) := sqrt_pos.2 (by positivity)
  have amp (e : ℝ≥0 → ℝ) (hc : Continuous e) (h : ∀ x, 1 ≤ e x) :
      ContinuousAt (fun x : ℝ => fresnelAmplitude p (e x.toNNReal) (x / s.c) q) ξ := by
    have hep := lt_of_lt_of_le zero_lt_one (h ξ.toNNReal)
    have haux := he _ (h ξ.toNNReal)
    cases p <;> unfold fresnelAmplitude <;> dsimp only <;>
      fun_prop (disch := first
        | exact (add_pos hk haux).ne'
        | exact (add_pos (mul_pos hep hk) haux).ne')
  obtain ⟨_, hr⟩ := product_bounds p hq (div_nonneg hξ s.speed_pos.le) (s.left_ge _) (s.right_ge _)
  have small := (mul_le_of_le_one_left (exp_pos (-(2 * s.D * k))).le hr).trans_lt
    (exp_lt_one_iff.mpr (by nlinarith [mul_pos s.gap_pos hk]))
  have h₁ := amp _ s.left_cont s.left_ge
  have h₂ := amp _ s.right_cont s.right_ge
  unfold kernel spectralLog
  fun_prop (disch := exact (sub_pos.mpr small).ne')

private noncomputable def profile (p : Polarization) (ξ : ℝ) := ∫ q in Ioi (0 : ℝ), s.kernel p ξ q

private lemma profile_cont (p : Polarization) : ContinuousOn (s.profile p) (Ici 0) := by
  intro ξ hξ
  apply tendsto_integral_filter_of_dominated_convergence (envelope s.D)
  · exact Eventually.of_forall fun x => ((s.measurable_kernel p).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with x hx
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with q hq
    apply (s.momentum_bound p hx hq).trans
    apply mul_le_of_le_one_right
      (mul_nonneg (by linarith [inv_pos.mpr s.gap_pos, hq.out]) (exp_pos _).le)
    exact exp_le_one_iff.mpr (by nlinarith [div_pos s.gap_pos s.speed_pos, hx.out])
  · exact envelope_int s.gap_pos
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with q hq
    exact (s.kernel_cont p hq hξ).continuousWithinAt

private lemma profile_bound (p : Polarization) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    ‖s.profile p ξ‖ ≤ (∫ q in Ioi (0 : ℝ), envelope s.D q) * exp (-(s.D / s.c) * ξ) := by
  apply (norm_integral_le_integral_norm _).trans
  rw [← integral_mul_const]
  apply integral_mono_ae (s.kernel_int p hξ).norm ((envelope_int s.gap_pos).mul_const _)
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with q hq
  exact s.momentum_bound p hξ hq

/-- The Matsubara samples of a fixed dielectric response. -/
noncomputable def sample (θ : ℝ) (hθ : 0 < θ) : RetardedMatsubara where
  left n := s.left (n * (2 * π * θ / s.ℏ)).toNNReal
  right n := s.right (n * (2 * π * θ / s.ℏ)).toNNReal
  left_ge_one _ := s.left_ge _
  right_ge_one _ := s.right_ge _
  D := s.D
  c := s.c
  θ := θ
  ℏ := s.ℏ
  gap_pos := s.gap_pos
  speed_pos := s.speed_pos
  thermal_pos := hθ
  hbar_pos := s.hbar_pos

/-- Primed free energy per polarization, extended by zero off the positive temperature axis. -/
noncomputable def freeEnergy (p : Polarization) (θ : ℝ) :=
  if h : 0 < θ then ∑' n, (s.sample θ h).freeEnergyTerm p n else 0

theorem zero_temperature_limit (p : Polarization) :
    Tendsto (s.freeEnergy p) (𝓝[>] 0) (𝓝 (s.ℏ / (4 * π ^ 2) *
      ∫ ξ in Ioi (0 : ℝ), ∫ q in Ioi (0 : ℝ), s.kernel p ξ q)) := by
  let f := s.profile p
  let C := ∫ q in Ioi (0 : ℝ), envelope s.D q
  let a := s.D / s.c
  have ha : 0 < a := div_pos s.gap_pos s.speed_pos
  have hC : 0 ≤ C := integral_nonneg_of_ae ((ae_restrict_mem measurableSet_Ioi).mono fun q hq =>
    mul_nonneg (add_nonneg (le_of_lt hq) (inv_nonneg.mpr s.gap_pos.le)) (exp_pos _).le)
  let k := 2 * π / s.ℏ
  have hk : 0 < k := div_pos (by positivity) s.hbar_pos
  have step : Tendsto (fun θ : ℝ => k * θ) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨by simpa using (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds).const_mul k,
      (show ∀ᶠ θ : ℝ in 𝓝[>] 0, 0 < θ from self_mem_nhdsWithin).mono fun θ h => mul_pos hk h⟩
  have ht := (tendsto_halfLineRiemann (s.profile_cont p) hC ha
    (fun _ hx => s.profile_bound p hx)).comp step
  have hzero : Tendsto (fun θ : ℝ => k * θ * (f 0 / 2)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_iff.mp step).1.mul_const (f 0 / 2)
  have H := (ht.sub hzero).const_mul (s.ℏ / (4 * π ^ 2))
  simp only [sub_zero] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with θ hθ
  change 0 < θ at hθ
  have hh : 0 < k * θ := mul_pos hk hθ
  let g (n : ℕ) := f (k * θ * n)
  have hs : Summable g := by
    have hz : exp (-(a * (k * θ))) < 1 := exp_lt_one_iff.mpr (by nlinarith [mul_pos ha hh])
    apply Summable.of_norm_bounded ((summable_geometric_of_lt_one (exp_pos _).le hz).mul_left C)
    intro n
    rw [← exp_nat_mul]
    convert s.profile_bound p (ξ := k * θ * n) (mul_nonneg hh.le n.cast_nonneg) using 2
    dsimp [a]
    ring_nf
  have hw : (∑' n, HalfSpacePair.weight n * g n) = (∑' n, g n) - f 0 / 2 := by
    have hterm (n : ℕ) : HalfSpacePair.weight n * g n = g n - (if n=0 then f 0 / 2 else 0) := by
      by_cases h : n=0 <;> simp [h, HalfSpacePair.weight, g]
      ring
    simp_rw [hterm]
    rw [hs.tsum_sub ((hasSum_ite_eq (0 : ℕ) (f 0 / 2)).summable)]
    simp
  have term (n : ℕ) : (s.sample θ hθ).freeEnergyTerm p n =
      θ / (2 * π) * (HalfSpacePair.weight n * g n) := by
    have hg : k * θ * n = n * (2 * π * θ / s.ℏ) := by dsimp [k]; ring
    have hi : (∫ q in Ioi (0 : ℝ), (s.sample θ hθ).kernel p n q) = g n := by
      unfold g f profile
      rw [hg]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro q hq
      exact (s.sample θ hθ).kernel_eq_spectralLog p n hq
    unfold RetardedMatsubara.freeEnergyTerm
    rw [hi, mul_assoc]
    rfl
  simp only [freeEnergy, hθ, ↓reduceDIte, term, tsum_mul_left, hw, Function.comp_apply]
  change s.ℏ / (4 * π ^ 2) * (k * θ * (∑' n, g n) - k * θ * (f 0 / 2)) = _
  dsimp only [k]
  field_simp [s.hbar_pos.ne']
  ring

end DielectricSpectrum
end QM.Dispersion
