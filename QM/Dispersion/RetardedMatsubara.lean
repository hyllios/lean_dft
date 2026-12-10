/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.Dispersion.DielectricInterface

/-!
# Retarded Matsubara free energy of dielectric half-spaces

## Main results

* `RetardedMatsubara.integrable_kernel` and `RetardedMatsubara.absolute_convergence`
  give absolute momentum and frequency convergence for either polarization.
* `RetardedMatsubara.static_freeEnergy` evaluates the half-weighted static terms.
-/

open Real Set MeasureTheory

namespace QM.Dispersion

inductive Polarization
  | te | tm

/-- The nonmagnetic imaginary-frequency Fresnel amplitude at wave number `u = ξ/c`. -/
noncomputable def fresnelAmplitude (p : Polarization) (ε u q : ℝ) :=
  let k := √(q ^ 2 + u ^ 2)
  let m := √(q ^ 2 + ε * u ^ 2)
  match p with
  | .te => (k-m)/(k+m)
  | .tm => (ε*k-m)/(ε*k+m)

/-- Momentum density at a continuous imaginary frequency; `u` is frequency divided by speed. -/
noncomputable def spectralLog (p : Polarization) (D ε₁ ε₂ u q : ℝ) :=
  q * log (1 - fresnelAmplitude p ε₁ u q * fresnelAmplitude p ε₂ u q *
    exp (-(2 * D * √(q^2+u^2))))

/-- Finite dielectric samples and positive physical scales for a vacuum gap. -/
structure RetardedMatsubara extends HalfSpacePair where
  D : ℝ
  c : ℝ
  θ : ℝ
  ℏ : ℝ
  gap_pos : 0 < D
  speed_pos : 0 < c
  thermal_pos : 0 < θ
  hbar_pos : 0 < ℏ

namespace RetardedMatsubara

variable (s : RetardedMatsubara)

private noncomputable def spacing := 2 * π * s.θ / s.ℏ

private lemma spacing_pos : 0 < s.spacing :=
  div_pos (mul_pos (mul_pos (by norm_num) pi_pos) s.thermal_pos) s.hbar_pos

-- Extend the momentum argument outside the integration domain to define a total interface.
private noncomputable def momentum (q : ℝ) := if 0 < q then q else 1

private lemma momentum_pos (q : ℝ) : 0 < momentum q := by unfold momentum; split <;> positivity

private noncomputable def interface (ε : ℝ) (he : 1 ≤ ε) (n : ℕ) (q : ℝ) : DielectricInterface :=
  ⟨momentum q, n * s.spacing, s.c, ε, (momentum_pos q).le,
    mul_nonneg n.cast_nonneg s.spacing_pos.le, Or.inl (momentum_pos q).ne', s.speed_pos, he⟩

private noncomputable def amplitude (p : Polarization) (i : DielectricInterface) : ℝ :=
  match p with
  | .te => i.teReflection
  | .tm => i.tmReflection

private noncomputable def product (p : Polarization) (n : ℕ) (q : ℝ) :=
  amplitude p (s.interface (s.left n) (s.left_ge_one n) n q) *
  amplitude p (s.interface (s.right n) (s.right_ge_one n) n q)

private noncomputable def decay (n : ℕ) (q : ℝ) :=
  Real.sqrt (q ^ 2 + (n * s.spacing / s.c) ^ 2)

/-- The momentum density of the retarded logarithmic free energy at one frequency. -/
noncomputable def kernel (p : Polarization) (n : ℕ) (q : ℝ) :=
  q * log (1 - s.product p n q * exp (-(2 * s.D * s.decay n q)))

theorem kernel_eq_spectralLog (p : Polarization) (n : ℕ) {q : ℝ} (hq : 0 < q) :
    s.kernel p n q = spectralLog p s.D (s.left n) (s.right n)
      (n * (2 * π * s.θ / s.ℏ) / s.c) q := by
  cases p <;> simp [kernel, spectralLog, product, amplitude, interface, momentum, hq,
    fresnelAmplitude, DielectricInterface.teReflection, DielectricInterface.tmReflection,
    DielectricInterface.vacuumDecay, DielectricInterface.materialDecay, spacing, decay]

/-- Contribution per unit area of one polarization and frequency with its Matsubara weight. -/
noncomputable def freeEnergyTerm (p : Polarization) (n : ℕ) :=
  s.θ / (2 * π) * HalfSpacePair.weight n * ∫ q in Ioi (0 : ℝ), s.kernel p n q

private lemma product_bounds (p : Polarization) (n : ℕ) (q : ℝ) :
    0 ≤ s.product p n q ∧ s.product p n q ≤ 1 := by
  let l := s.interface (s.left n) (s.left_ge_one n) n q
  let r := s.interface (s.right n) (s.right_ge_one n) n q
  obtain ⟨⟨hl, hl'⟩, ⟨hlm, hlm'⟩⟩ := l.reflection_bounds
  obtain ⟨⟨hr, hr'⟩, ⟨hrm, hrm'⟩⟩ := r.reflection_bounds
  cases p with
  | te =>
    change 0 ≤ l.teReflection * r.teReflection ∧ _
    refine ⟨mul_nonneg_of_nonpos_of_nonpos hl' hr', ?_⟩
    change l.teReflection * r.teReflection ≤ 1
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1 + l.teReflection) (neg_nonneg.mpr hr')]
  | tm => exact ⟨mul_nonneg hlm hrm, (mul_le_of_le_one_right hlm hrm'.le).trans hlm'.le⟩

private lemma static_product (p : Polarization) (q : ℝ) :
    s.product p 0 q = match p with
      | .te => 0
      | .tm => s.contrast 0 := by
  have hl := (s.interface (s.left 0) (s.left_ge_one 0) 0 q).static_reflections
    (by simp [interface])
  have hr := (s.interface (s.right 0) (s.right_ge_one 0) 0 q).static_reflections
    (by simp [interface])
  cases p with
  | te => simp only [product, amplitude, hl.1, zero_mul]
  | tm => simp only [product, amplitude, hl.2, hr.2]; rfl

private noncomputable def ratio := exp (-(s.D * (s.spacing / s.c)))

private lemma ratio_lt : s.ratio < 1 :=
  exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos s.gap_pos (div_pos s.spacing_pos s.speed_pos)))

private noncomputable def cutoff := max (s.contrast 0) s.ratio

private lemma cutoff_lt : s.cutoff < 1 := max_lt (s.contrast_bounds 0).2 s.ratio_lt

private lemma damping_bound (n : ℕ) {q : ℝ} (hq : 0 < q) :
    exp (-(2 * s.D * s.decay n q)) ≤ exp (-(s.D * q)) * s.ratio ^ n := by
  let v : ℝ := n * s.spacing / s.c
  have hv : 0 ≤ v := div_nonneg (mul_nonneg n.cast_nonneg s.spacing_pos.le) s.speed_pos.le
  have hk : s.decay n q ^ 2 = q ^ 2 + v ^ 2 := Real.sq_sqrt (by positivity)
  have hk0 : 0 ≤ s.decay n q := Real.sqrt_nonneg _
  have hqk : q ≤ s.decay n q := (sq_le_sq₀ hq.le hk0).mp (by linarith [sq_nonneg v])
  have hvk : v ≤ s.decay n q := (sq_le_sq₀ hv hk0).mp (by linarith [sq_nonneg q])
  unfold ratio
  rw [← exp_nat_mul, ← exp_add, exp_le_exp]
  have h := mul_le_mul_of_nonneg_left (add_le_add hqk hvk) s.gap_pos.le
  dsimp [v] at h
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [h]

private lemma kernel_measurable (p : Polarization) (n : ℕ) : Measurable (s.kernel p n) := by
  have hm : Measurable momentum := measurable_id.ite (measurableSet_Ioi (a := 0)) measurable_const
  change Measurable (fun q => s.kernel p n q)
  cases p <;> simp only [kernel, product, amplitude, DielectricInterface.teReflection,
    DielectricInterface.tmReflection, DielectricInterface.vacuumDecay,
    DielectricInterface.materialDecay, interface, decay] <;> fun_prop

private lemma log_bound {x u : ℝ} (hx : 0 ≤ x) (hxu : x ≤ u) (hu : u < 1) :
    ‖log (1 - x)‖ ≤ x / (1 - u) := by
  have hp : 0 < 1 - x := by linarith
  rw [Real.norm_eq_abs, abs_of_nonpos (log_nonpos hp.le (by linarith))]
  calc
    -log (1 - x) ≤ (1 - x)⁻¹ - 1 := by linarith [one_sub_inv_le_log_of_pos hp]
    _ = x / (1 - x) := by field_simp; ring
    _ ≤ _ := div_le_div_of_nonneg_left hx (by linarith) (by linarith)

private lemma kernel_bound (p : Polarization) (n : ℕ) {q : ℝ} (hq : 0 < q) :
    ‖s.kernel p n q‖ ≤ (s.ratio ^ n / (1 - s.cutoff)) * (q * exp (-(s.D * q))) := by
  let x := s.product p n q * exp (-(2 * s.D * s.decay n q))
  obtain ⟨ha, ha'⟩ := s.product_bounds p n q
  have hx : 0 ≤ x := mul_nonneg ha (exp_pos _).le
  have hx' : x ≤ exp (-(s.D * q)) * s.ratio ^ n :=
    (mul_le_of_le_one_left (exp_pos _).le ha').trans (s.damping_bound n hq)
  have hd : exp (-(s.D * q)) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [s.gap_pos])
  have hratio : 0 ≤ s.ratio := (exp_pos _).le
  have hu : x ≤ s.cutoff := by
    cases n with
    | zero =>
      have he : exp (-(2 * s.D * s.decay 0 q)) ≤ 1 := exp_le_one_iff.mpr
        (neg_nonpos.mpr (mul_nonneg (by linarith [s.gap_pos]) (Real.sqrt_nonneg _)))
      have hb := mul_le_of_le_one_right ha he
      dsimp [x]
      apply hb.trans
      rw [s.static_product]
      cases p with
      | te => exact (s.contrast_bounds 0).1.trans (le_max_left _ _)
      | tm => exact le_max_left _ _
    | succ k =>
      apply hx'.trans
      apply (mul_le_of_le_one_left (pow_nonneg hratio _) hd).trans
      rw [pow_succ]
      exact (mul_le_of_le_one_left hratio (pow_le_one₀ hratio s.ratio_lt.le)).trans
        (le_max_right _ _)
  change ‖q * log (1 - x)‖ ≤ _
  rw [norm_mul, Real.norm_eq_abs q, abs_of_pos hq]
  calc
    _ ≤ q * ((exp (-(s.D * q)) * s.ratio ^ n) / (1 - s.cutoff)) :=
      mul_le_mul_of_nonneg_left ((log_bound hx hu s.cutoff_lt).trans
        (div_le_div_of_nonneg_right hx' (by linarith [s.cutoff_lt]))) hq.le
    _ = _ := by ring

theorem integrable_kernel (p : Polarization) (n : ℕ) :
    IntegrableOn (s.kernel p n) (Ioi 0) := by
  apply ((Lifshitz.integrableOn_Ioi_mul_exp_neg_mul s.gap_pos).const_mul
    (s.ratio ^ n / (1 - s.cutoff))).mono' (s.kernel_measurable p n).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with q hq
  exact s.kernel_bound p n hq

theorem absolute_convergence (p : Polarization) :
    Summable fun n => HalfSpacePair.weight n * ∫ q in Ioi (0 : ℝ), ‖s.kernel p n q‖ := by
  have hs := ((summable_geometric_of_lt_one (show 0 ≤ s.ratio from (exp_pos _).le)
    s.ratio_lt).div_const (1 - s.cutoff)).mul_right (1 / s.D ^ 2)
  apply hs.of_nonneg_of_le
  · intro n
    exact mul_nonneg (HalfSpacePair.weight_bounds n).1.le (integral_nonneg fun _ => norm_nonneg _)
  · intro n
    apply (mul_le_of_le_one_left (integral_nonneg fun _ => norm_nonneg _)
      (HalfSpacePair.weight_bounds n).2).trans
    rw [← Lifshitz.integral_Ioi_mul_exp_neg_mul s.gap_pos, ← integral_const_mul]
    apply integral_mono_ae (s.integrable_kernel p n).norm
      ((Lifshitz.integrableOn_Ioi_mul_exp_neg_mul s.gap_pos).const_mul _)
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with q hq
    exact s.kernel_bound p n hq

theorem static_freeEnergy :
    s.freeEnergyTerm .te 0 = 0 ∧ s.freeEnergyTerm .tm 0 =
      -(s.θ * Lifshitz.trilog (s.contrast 0)) / (16 * π * s.D ^ 2) := by
  have hte (q : ℝ) : s.kernel .te 0 q = 0 := by simp [kernel, s.static_product]
  have htm (q : ℝ) (hq : q ∈ Ioi 0) : s.kernel .tm 0 q =
      q * log (1 - s.contrast 0 * exp (-(2 * s.D * q))) := by
    simp [kernel, s.static_product, decay, Real.sqrt_sq (le_of_lt hq)]
  constructor
  · simp [freeEnergyTerm, hte]
  · unfold freeEnergyTerm
    rw [setIntegral_congr_fun measurableSet_Ioi (fun q hq => htm q hq),
      Lifshitz.integral_Ioi_mul_log_one_sub_mul_exp (s.contrast_bounds 0).1
        (s.contrast_bounds 0).2 s.gap_pos]
    unfold HalfSpacePair.weight
    norm_num
    ring

end RetardedMatsubara
end QM.Dispersion
