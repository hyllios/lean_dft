/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.Dispersion.RetardedMatsubara
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Repulsive Lifshitz pressure across a dielectric fluid

## Main results

* `OrderedFluid.hasDerivAt_freeEnergy` differentiates the complete primed free energy.
* `OrderedFluid.pressure_pos` proves strict repulsion.
-/

open Real MeasureTheory Set Filter Topology

namespace QM.Dispersion

/-- Finite nonmagnetic responses ordered across a fluid at all Matsubara frequencies. -/
structure OrderedFluid extends HalfSpacePair where
  middle : ℕ → ℝ
  below : ∀ n, left n < middle n
  above : ∀ n, middle n < right n
  θ : ℝ
  c : ℝ
  ℏ : ℝ
  thermal_pos : 0 < θ
  speed_pos : 0 < c
  hbar_pos : 0 < ℏ

namespace OrderedFluid

variable (s : OrderedFluid)

private noncomputable def spacing := 2 * π * s.θ / s.ℏ / s.c

private lemma spacing_pos : 0 < s.spacing :=
  div_pos (div_pos (mul_pos (by positivity) s.thermal_pos) s.hbar_pos) s.speed_pos

private noncomputable def kappa (e u q : ℝ) := √(q ^ 2 + e * u ^ 2)

/-- Fluid-side electric (TE) or magnetic (TM) reflection amplitude. -/
noncomputable def reflection (p : Polarization) (m e u q : ℝ) :=
  let k := kappa m u q
  let l := kappa e u q
  match p with
  | .te => (k - l) / (k + l)
  | .tm => (e * k - m * l) / (e * k + m * l)

private lemma kpos {e u q : ℝ} (he : 0 < e) (hq : 0 < q) : 0 < kappa e u q := by
  unfold kappa
  positivity

private lemma ordered_signs {a b u q : ℝ} (ha : 0 < a) (hab : a < b) (hq : 0 < q) :
    kappa a u q ≤ kappa b u q ∧ a * kappa b u q < b * kappa a u q := by
  have hb := ha.trans hab
  refine ⟨sqrt_le_sqrt (by nlinarith [mul_nonneg (sub_nonneg.mpr hab.le) (sq_nonneg u)]), ?_⟩
  apply (sq_lt_sq₀ (mul_pos ha (kpos hb hq)).le (mul_pos hb (kpos ha hq)).le).mp
  simp only [mul_pow, kappa, Real.sq_sqrt (show 0 ≤ q ^ 2 + b * u ^ 2 by positivity),
    Real.sq_sqrt (show 0 ≤ q ^ 2 + a * u ^ 2 by positivity)]
  have hs := (sq_lt_sq₀ ha.le hb.le).mpr hab
  nlinarith [mul_pos (sub_pos.mpr hs) (sq_pos_of_pos hq),
    mul_nonneg (mul_nonneg (mul_nonneg ha.le hb.le) (sub_nonneg.mpr hab.le)) (sq_nonneg u)]

private lemma abs_refl {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : |(x - y) / (x + y)| ≤ 1 := by
  rw [abs_le]
  exact ⟨(le_div_iff₀ (add_pos hx hy)).2 (by linarith),
    (div_le_one (add_pos hx hy)).2 (by linarith)⟩

private noncomputable def reflectProduct (p : Polarization) (n : ℕ) (q : ℝ) :=
  reflection p (s.middle n) (s.left n) (n * s.spacing) q *
  reflection p (s.middle n) (s.right n) (n * s.spacing) q

private lemma product_signs (n : ℕ) {q : ℝ} (hq : 0 < q) :
    s.reflectProduct .te n q ≤ 0 ∧ s.reflectProduct .tm n q < 0 := by
  have hl := lt_of_lt_of_le zero_lt_one (s.left_ge_one n)
  have hm := hl.trans (s.below n)
  have hr := hm.trans (s.above n)
  obtain ⟨hk₁, ht₁⟩ := ordered_signs (u := n * s.spacing) hl (s.below n) hq
  obtain ⟨hk₂, ht₂⟩ := ordered_signs (u := n * s.spacing) hm (s.above n) hq
  have hkl := kpos (u := n * s.spacing) hl hq
  have hkm := kpos (u := n * s.spacing) hm hq
  have hkr := kpos (u := n * s.spacing) hr hq
  unfold reflectProduct reflection
  dsimp only
  exact ⟨mul_nonpos_of_nonneg_of_nonpos (div_nonneg (sub_nonneg.mpr hk₁) (by positivity))
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hk₂) (by positivity)),
    mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (sub_neg.mpr ht₁) (by positivity))
      (div_pos (sub_pos.mpr ht₂) (by positivity))⟩

private lemma strength_bounds (p : Polarization) (n : ℕ) {q : ℝ} (hq : 0 < q) :
    0 ≤ -s.reflectProduct p n q ∧ -s.reflectProduct p n q ≤ 1 := by
  have hl := lt_of_lt_of_le zero_lt_one (s.left_ge_one n)
  have hm := hl.trans (s.below n)
  have H (e : ℝ) (he : 0 < e) : |reflection p (s.middle n) e (n * s.spacing) q| ≤ 1 := by
    have hkm := kpos (u := n * s.spacing) hm hq
    have hke := kpos (u := n * s.spacing) he hq
    cases p with
    | te => exact abs_refl hkm hke
    | tm => exact abs_refl (mul_pos he hkm) (mul_pos hm hke)
  have hs : s.reflectProduct p n q ≤ 0 := by
    cases p
    · exact (s.product_signs n hq).1
    · exact (s.product_signs n hq).2.le
  refine ⟨neg_nonneg.mpr hs, ?_⟩
  rw [← abs_of_nonpos hs, reflectProduct, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (H _ hl)).trans (H _ (hm.trans (s.above n)))

private noncomputable def decay (n : ℕ) (q : ℝ) := kappa (s.middle n) (n * s.spacing) q

private noncomputable def strength (p : Polarization) (D : ℝ) (n : ℕ) (q : ℝ) :=
  -s.reflectProduct p n q * exp (-(2 * D * s.decay n q))

/-- Weighted momentum density of free energy before its common thermal prefactor. -/
noncomputable def energyMode (p : Polarization) (D : ℝ) (z : ℕ × ℝ) :=
  HalfSpacePair.weight z.1 * z.2 * log (1 + s.strength p D z.1 z.2)

/-- Weighted momentum density of outward pressure before its common thermal prefactor. -/
noncomputable def pressureMode (p : Polarization) (D : ℝ) (z : ℕ × ℝ) :=
  HalfSpacePair.weight z.1 * z.2 * (2 * s.decay z.1 z.2) *
    s.strength p D z.1 z.2 / (1 + s.strength p D z.1 z.2)

private noncomputable abbrev modes := (Measure.count (α := ℕ)).prod (volume.restrict (Ioi (0 : ℝ)))

private lemma modes_pos : ∀ᵐ z ∂modes, 0 < z.2 := by
  apply (Measure.ae_prod_iff_ae_ae (p := fun z : ℕ × ℝ => 0 < z.2)
    (measurableSet_lt measurable_const measurable_snd)).2
  exact Eventually.of_forall fun _ => ae_restrict_mem measurableSet_Ioi

private lemma measurable_modes (p : Polarization) (D : ℝ) :
    Measurable (s.energyMode p D) ∧ Measurable (s.pressureMode p D) := by
  constructor <;> apply measurable_from_prod_countable_right <;> intro n <;> cases p <;>
    dsimp [energyMode, pressureMode, strength, reflectProduct, reflection, decay, kappa] <;>
    fun_prop

private lemma local_deriv (p : Polarization) (D : ℝ) (z : ℕ × ℝ) (hq : 0 < z.2) :
    HasDerivAt (fun d => s.energyMode p d z) (-s.pressureMode p D z) D := by
  let k := s.decay z.1 z.2
  let r := -s.reflectProduct p z.1 z.2
  have hr := (s.strength_bounds p z.1 hq).1
  have hx : 0 ≤ r * exp (-(2 * D * k)) := mul_nonneg hr (exp_pos _).le
  have h := (((((hasDerivAt_id' D).const_mul 2).mul_const k).neg.exp).const_mul r)
  apply (((h.const_add 1).log (by change 1 + r * exp (-(2 * D * k)) ≠ 0; linarith)).const_mul
    (HalfSpacePair.weight z.1 * z.2)).congr_deriv
  unfold pressureMode strength
  simp only [r, k, Pi.neg_apply]
  ring

private noncomputable def bound (d : ℝ) (z : ℕ × ℝ) :=
  exp (-(d * s.spacing)) ^ z.1 * ((1 + 2 / d) * (z.2 * exp (-(d * z.2))))

private lemma bound_int {d : ℝ} (hd : 0 < d) : Integrable (s.bound d) modes := by
  have hr := exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hd s.spacing_pos))
  have hi : Integrable (fun n : ℕ => exp (-(d * s.spacing)) ^ n) Measure.count :=
    integrable_count_iff.mpr (by simpa only [Real.norm_of_nonneg (pow_nonneg (exp_pos _).le _)]
      using summable_geometric_of_lt_one (exp_pos _).le hr)
  exact hi.mul_prod ((Lifshitz.integrableOn_Ioi_mul_exp_neg_mul hd).const_mul _)

private lemma mode_bounds (p : Polarization) {d D : ℝ} (hd : 0 < d) (hD : 2 * d ≤ D)
    (z : ℕ × ℝ) (hq : 0 < z.2) :
    ‖s.energyMode p D z‖ ≤ s.bound d z ∧ ‖s.pressureMode p D z‖ ≤ s.bound d z := by
  let n := z.1
  let q := z.2
  let u := (n : ℝ) * s.spacing
  let k := s.decay n q
  let y := s.strength p D n q
  have hq' : 0 < q := hq
  have hu : 0 ≤ u := mul_nonneg n.cast_nonneg s.spacing_pos.le
  have hm := (s.left_ge_one n).trans (s.below n).le
  have hkq : q ≤ k := le_sqrt_of_sq_le (by
    nlinarith [mul_nonneg (zero_le_one.trans hm) (sq_nonneg u)])
  have hku : u ≤ k := le_sqrt_of_sq_le (by
    nlinarith [mul_nonneg (sub_nonneg.mpr hm) (sq_nonneg u), sq_nonneg q])
  have hk := hq'.trans_le hkq
  obtain ⟨hr, hr'⟩ := s.strength_bounds p n hq'
  have hy : 0 ≤ y := mul_nonneg hr (exp_pos _).le
  let E := exp (-(d * q)) * exp (-(d * u))
  have he : 0 < E := mul_pos (exp_pos _) (exp_pos _)
  have damp : y ≤ exp (-(d * k)) * E := by
    apply (mul_le_of_le_one_left (exp_pos _).le hr').trans
    unfold E
    rw [← exp_add, ← exp_add, exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_right hD hk.le, mul_le_mul_of_nonneg_left hkq hd.le,
      mul_le_mul_of_nonneg_left hku hd.le, mul_pos hd hk]
  have hyE : y ≤ E := damp.trans (mul_le_of_le_one_left he.le (exp_le_one_iff.mpr (by nlinarith)))
  have hkE : k * y ≤ E / d := by
    have hke : k * exp (-(d * k)) ≤ 1 / d := by
      rw [exp_neg]
      have hp := exp_pos (d * k)
      field_simp
      linarith [add_one_le_exp (k * d)]
    calc
      _ ≤ k * (exp (-(d * k)) * E) := mul_le_mul_of_nonneg_left damp hk.le
      _ = (k * exp (-(d * k))) * E := by ring
      _ ≤ (1 / d) * E := mul_le_mul_of_nonneg_right hke he.le
      _ = _ := by ring
  have hw := HalfSpacePair.weight_bounds n
  let w := HalfSpacePair.weight n * q
  have hw0 : 0 ≤ w := mul_nonneg hw.1.le hq'.le
  have hwq : w ≤ q := mul_le_of_le_one_left hq'.le hw.2
  have ident : s.bound d z = (1 + 2 / d) * (q * E) := by
    unfold bound E u n q
    rw [← exp_nat_mul]
    ring_nf
  rw [ident]
  change ‖w * log (1 + y)‖ ≤ _ ∧ ‖w * (2 * k) * y / (1 + y)‖ ≤ _
  have log0 := log_nonneg (by linarith : 1 ≤ 1 + y)
  have log1 := log_le_sub_one_of_pos (by linarith : 0 < 1 + y)
  rw [Real.norm_of_nonneg (mul_nonneg hw0 log0), Real.norm_of_nonneg (by positivity)]
  constructor
  · have hl : log (1 + y) ≤ E := by linarith
    have h := mul_le_mul hwq hl log0 hq'.le
    nlinarith [mul_nonneg (div_nonneg (by norm_num : (0:ℝ) ≤ 2) hd.le) (mul_nonneg hq'.le he.le)]
  · apply (div_le_self (by positivity) (by linarith)).trans
    have h := mul_le_mul hwq hkE (mul_nonneg hk.le hy) hq'.le
    simp only [div_eq_mul_inv] at h ⊢
    nlinarith [mul_pos hq' he]

private lemma energy_int (p : Polarization) {D : ℝ} (hD : 0 < D) :
    Integrable (s.energyMode p D) modes :=
  (s.bound_int (show 0 < D / 2 by linarith)).mono' (s.measurable_modes p D).1.aestronglyMeasurable
    (modes_pos.mono fun z hz => (s.mode_bounds p (by linarith : 0 < D / 2) (by linarith) z hz).1)

private lemma differentiate (p : Polarization) {D : ℝ} (hD : 0 < D) :
    Integrable (s.pressureMode p D) modes ∧
    HasDerivAt (fun d => ∫ z, s.energyMode p d z ∂modes)
      (-(∫ z, s.pressureMode p D z ∂modes)) D := by
  let d := D / 4
  have hd : 0 < d := by dsimp [d]; linarith
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := modes)
    (F := fun D z => s.energyMode p D z) (F' := fun D z => -s.pressureMode p D z)
    (Ioi_mem_nhds (show 2 * d < D by dsimp [d]; linarith))
    (Eventually.of_forall fun x => (s.measurable_modes p x).1.aestronglyMeasurable)
    (s.energy_int p hD) (s.measurable_modes p D).2.neg.aestronglyMeasurable
    (modes_pos.mono fun z hz x hx => by
      rw [norm_neg]; exact (s.mode_bounds p hd (le_of_lt hx) z hz).2)
    (s.bound_int hd) (modes_pos.mono fun z hz x _ => s.local_deriv p x z hz)
  exact ⟨by simpa using h.1.neg, by simpa only [integral_neg] using h.2⟩

private noncomputable def modeSum (F : ℕ × ℝ → ℝ) :=
  ∑' n : ℕ, ∫ q in Ioi (0 : ℝ), F (n, q)

private lemma sum_eq {F : ℕ × ℝ → ℝ} (hi : Integrable F modes) :
    modeSum F = ∫ z, F z ∂modes := by
  rw [integral_prod _ hi, integral_countable hi.integral_prod_left]
  simp [modeSum, Measure.real]

/-- Thermal free energy per area with both polarizations and half-weight static mode. -/
noncomputable def freeEnergy (D : ℝ) := s.θ / (2 * π) *
  (modeSum (s.energyMode .te D) + modeSum (s.energyMode .tm D))

/-- Outward pressure expressed as the differentiated sum of momentum integrals. -/
noncomputable def pressure (D : ℝ) := s.θ / (2 * π) *
  (modeSum (s.pressureMode .te D) + modeSum (s.pressureMode .tm D))

theorem hasDerivAt_freeEnergy {D : ℝ} (hD : 0 < D) :
    HasDerivAt s.freeEnergy (-s.pressure D) D := by
  obtain ⟨hi, h⟩ := s.differentiate .te hD
  obtain ⟨hi', h'⟩ := s.differentiate .tm hD
  unfold pressure
  rw [sum_eq hi, sum_eq hi']
  convert ((h.add h').const_mul (s.θ / (2 * π))).congr_of_eventuallyEq
    (f₁ := s.freeEnergy) ?_ using 1
  · ring
  · filter_upwards [Ioi_mem_nhds hD] with x hx
    dsimp [freeEnergy]
    rw [sum_eq (s.energy_int .te hx), sum_eq (s.energy_int .tm hx)]

theorem static_te (D q : ℝ) : s.pressureMode .te D (0, q) = 0 ∧ s.energyMode .te D (0, q) = 0 := by
  simp [pressureMode, energyMode, strength, reflectProduct, reflection, kappa]

private lemma force_nonneg (p : Polarization) {D : ℝ} (z : ℕ × ℝ) (hq : 0 < z.2) :
    0 ≤ s.pressureMode p D z := by
  have hw := (HalfSpacePair.weight_bounds z.1).1
  have hk : 0 < s.decay z.1 z.2 :=
    kpos (zero_lt_one.trans_le ((s.left_ge_one _).trans (s.below _).le)) hq
  have hy : 0 ≤ s.strength p D z.1 z.2 :=
    mul_nonneg (s.strength_bounds p z.1 hq).1 (exp_pos _).le
  unfold pressureMode
  positivity

theorem pressure_pos {D : ℝ} (hD : 0 < D) : 0 < s.pressure D := by
  have intTM := (s.differentiate .tm hD).1
  have hs := (integrable_count_iff.mp intTM.integral_prod_left).of_norm
  have hnn (p : Polarization) (n : ℕ) :
      0 ≤ ∫ q in Ioi (0 : ℝ), s.pressureMode p D (n, q) :=
    integral_nonneg_of_ae
      ((ae_restrict_mem measurableSet_Ioi).mono fun q hq => s.force_nonneg p _ hq)
  have pos (q : ℝ) (hq : 0 < q) : 0 < s.pressureMode .tm D (0, q) := by
    have hw := (HalfSpacePair.weight_bounds 0).1
    have hk : 0 < s.decay 0 q :=
      kpos (zero_lt_one.trans_le ((s.left_ge_one _).trans (s.below _).le)) hq
    have hy : 0 < s.strength .tm D 0 q := mul_pos (neg_pos.mpr (s.product_signs 0 hq).2) (exp_pos _)
    change 0 < HalfSpacePair.weight 0 * q * (2 * s.decay 0 q) * s.strength .tm D 0 q /
      (1 + s.strength .tm D 0 q)
    positivity
  have hi := (integrable_prod_iff intTM.aestronglyMeasurable).mp intTM
  have hi0 := (Measure.ae_count_iff.mp hi.1) 0
  have hpos : 0 < ∫ q in Ioi (0 : ℝ), s.pressureMode .tm D (0, q) := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae _ hi0).2
    · have heq : Function.support (fun q => s.pressureMode .tm D (0, q)) ∩ Ioi 0 = Ioi 0 :=
        inter_eq_right.mpr fun x hx => (pos x hx).ne'
      simp only [heq, Real.volume_Ioi, ENNReal.zero_lt_top]
    · exact (ae_restrict_mem measurableSet_Ioi).mono fun q hq => (pos q hq).le
  exact mul_pos (div_pos s.thermal_pos (by positivity))
    (add_pos_of_nonneg_of_pos (tsum_nonneg (hnn .te)) (hs.tsum_pos (hnn .tm) 0 hpos))

theorem absolute_convergence (p : Polarization) {D : ℝ} (hD : 0 < D) :
    (Summable fun n : ℕ => ∫ q in Ioi (0 : ℝ), ‖s.energyMode p D (n, q)‖) ∧
    (Summable fun n : ℕ => ∫ q in Ioi (0 : ℝ), ‖s.pressureMode p D (n, q)‖) := by
  have H {F : ℕ × ℝ → ℝ} (hi : Integrable F modes) :
      Summable fun n : ℕ => ∫ q in Ioi (0 : ℝ), ‖F (n, q)‖ :=
    (integrable_count_iff.mp ((integrable_prod_iff hi.aestronglyMeasurable).mp hi).2).of_norm
  exact ⟨H (s.energy_int p hD), H (s.differentiate p hD).1⟩

end OrderedFluid
end QM.Dispersion
