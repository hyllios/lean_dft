/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis, Codex
-/
import DFT.Continuum.Torus.TDDFT.RingDrive
import DFT.Continuum.Torus.TDDFT.NLSExistsPot

/-!
# State-dependent scalar and uniform fields for ring current representability

The numerator uses only the target density, prescribed current and its time
derivative, the uniform vector potential, and the internal force of the trial state.
Its spatial average after division by the density evolves the circulation. The
remainder is a periodic gradient. Neither identity assumes that the trial state
already reproduces the prescribed observables.
-/

namespace DFT.Continuum.Torus.TDDFT.RingCurrent

open Complex Set ForMathlib
open scoped ComplexConjugate

/-- Spatial derivative of a periodic scalar field in Fourier coefficients. -/
noncomputable def dx (f : Fn 1) : Fn 1 := fun k => derivativeSymbol k * f k

theorem dx_bound (s : ℕ) {f : Fn 1} (hf : MemHs (s + 1) f) :
    MemHs s (dx f) ∧ normHsSq s (dx f) ≤ 2 * normHsSq (s+1) f := by
  have h (k : Mom 1) : (1 + kSq k ^ s) * ‖dx f k‖ ^ 2 ≤
      2 * ((1 + kSq k ^ (s+1)) * ‖f k‖ ^ 2) := by
    have hs : ‖derivativeSymbol k‖ ^ 2 = kSq k := by
      simp [derivativeSymbol, kSq, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_intCast, mul_pow, sq_abs]
    have hk : kSq k ≤ 1 + kSq k ^ (s+1) := by
      rcases le_total (kSq k) 1 with h | h
      · linarith [pow_nonneg (kSq_nonneg k) (s+1)]
      · have h' := pow_le_pow_right₀ h (show 1 ≤ s+1 by omega)
        simpa using h'.trans (by linarith : kSq k ^ (s+1) ≤ 1 + kSq k ^ (s+1))
    rw [dx, norm_mul, mul_pow, hs]
    have hw : (1 + kSq k ^ s) * kSq k ≤ 2 * (1 + kSq k ^ (s+1)) := by
      rw [pow_succ] at hk ⊢
      linarith
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hw (sq_nonneg ‖f k‖)
  have hm := Summable.of_nonneg_of_le (fun k => mul_nonneg
    (by have := kSq_nonneg k; positivity) (sq_nonneg _)) h (hf.mul_left 2)
  exact ⟨hm, (hm.tsum_le_tsum h (hf.mul_left 2)).trans_eq (tsum_mul_left ..)⟩

theorem dx_real {f : Fn 1} (hr : IsReal f) : IsReal (dx f) := by
  intro k
  simp [dx, derivativeSymbol, hr k, mul_assoc, map_ofNat]

private theorem real_add {f g : Fn 1} (hf : IsReal f) (hg : IsReal g) : IsReal (f + g) := by
  intro k
  simp [hf k, hg k]

private theorem real_scale (r : ℝ) {f : Fn 1} (hf : IsReal f) : IsReal (r • f) := by
  intro k
  simp [hf k, Complex.real_smul]

private theorem scale_norm (s : ℕ) (r : ℝ) (f : Fn 1) :
    normHsSq s (r • f) = r^2 * normHsSq s f := by
  rw [normHsSq, normHsSq, ← tsum_mul_left]
  apply tsum_congr
  intro k
  simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

variable {N : ℕ} [NeZero N]

/-- One half of n''' − q − Jₜ + 4a Jₓ + 4a² nₓ for kinetic energy −∂². -/
noncomputable def numerator (n J Jt w : Fn 1) (a : ℝ) (ψ : Wf N 1) : Fn 1 :=
  (1/2 : ℝ) • ((dx (dx (dx n)) - Jt - internalForce w ψ) +
    (4*a) • dx J + (4*a^2) • dx n)

noncomputable def feedback (n J Jt w : Fn 1) (a : ℝ) (ψ : Wf N 1) : Fn 1 :=
  divideForce n (numerator n J Jt w a ψ)

theorem numerator_real {n J Jt w : Fn 1} (hn : IsReal n) (hJ : IsReal J) (ht : IsReal Jt)
    (hw : VeeAssumption w) (a : ℝ) {ψ : Wf N 1} (hψ : MemH12 ψ) :
    IsReal (numerator n J Jt w a ψ) :=
  real_scale _ (real_add (real_add (((dx_real (dx_real (dx_real hn))).sub ht).sub
    (internalForce_real hw hψ)) (real_scale _ (dx_real hJ))) (real_scale _ (dx_real hn)))

private theorem add_norm {s : ℕ} {f g : Fn 1} (hf : MemHs s f) (hg : MemHs s g) :
    normHsSq s (f + g) ≤ 2 * normHsSq s f + 2 * normHsSq s g := by
  simpa [du_normHsSq_neg] using du_normHsSq_sub_le hf hg.neg

/-- Uniform quadratic energy bound on the force numerator. The only dependence on a
trial state is through the mixed energy, and on the vector field through a². -/
theorem numerator_bound {w : Fn 1} (hw : VeeAssumption w) {B : ℝ} (hB : 0 ≤ B) :
    ∃ C ≥ 0, ∀ n J Jt : Fn 1, MemHs 4 n → normHsSq 4 n ≤ B →
      MemHs 3 J → normHsSq 3 J ≤ B → MemHs 1 Jt → normHsSq 1 Jt ≤ B →
      ∀ (a : ℝ) (ψ : Wf N 1), MemH12 ψ → MemHs 1 (numerator n J Jt w a ψ) ∧
        normHsSq 1 (numerator n J Jt w a ψ) ≤ C * (1 + normH12Sq ψ + a^2)^2 := by
  obtain ⟨Q, hQ, qbound⟩ := nx_qPsi_bound (N := N) (by decide) hw
  refine ⟨512 * (1 + B + Q), by positivity, ?_⟩
  intro n J Jt hn hbn hJ hbJ ht hbt a ψ hψ
  obtain ⟨hq, he⟩ := qbound ψ hψ
  have hp := primitive_bound (qb_memHs_zero hq).1
  rw [(qb_memHs_zero hq).2] at hp
  change MemHs 1 (internalForce w ψ) ∧ normHsSq 1 (internalForce w ψ) ≤ _ at hp
  have n3 := dx_bound 3 hn
  have n2 := dx_bound 2 n3.1
  have n1 := dx_bound 1 n2.1
  have j := dx_bound 1 (memHs_mono (show 2 ≤ 3 by decide) hJ)
  have nb := dx_bound 1 (memHs_mono (show 2 ≤ 4 by decide) hn)
  have jB : normHsSq 1 (dx J) ≤ 4 * B := by
    linarith [j.2, du_normHsSq_le_of_le (show 2 ≤ 3 by decide) hJ]
  have nB : normHsSq 1 (dx n) ≤ 4 * B := by
    linarith [nb.2, du_normHsSq_le_of_le (show 2 ≤ 4 by decide) hn]
  have f := n1.1.sub ht
  have q := f.sub hp.1
  have s := q.add (j.1.smul (4*a))
  have t := s.add (nb.1.smul (4*a^2))
  refine ⟨t.smul _, ?_⟩
  have b1 := du_normHsSq_sub_le n1.1 ht
  have b2 := du_normHsSq_sub_le f hp.1
  have b3 := add_norm q (j.1.smul (4*a))
  have b4 := add_norm s (nb.1.smul (4*a^2))
  rw [scale_norm] at b3 b4
  rw [numerator, scale_norm]
  let Y := 1 + normH12Sq ψ + a^2
  have en : 0 ≤ normH12Sq ψ := normH12Sq_nonneg' hψ
  have eY : normH12Sq ψ ^ 2 ≤ Y ^ 2 := by
    apply pow_le_pow_left₀ en
    dsimp [Y]
    linarith [sq_nonneg a]
  have aY : (a^2)^2 ≤ Y^2 := by
    apply pow_le_pow_left₀ (sq_nonneg _)
    dsimp [Y]
    linarith
  have sY : 1 ≤ Y^2 := by dsimp [Y]; nlinarith [sq_nonneg a, sq_nonneg (normH12Sq ψ + a^2)]
  have a2Y : a^2 ≤ Y^2 := by nlinarith [sq_nonneg (a^2 - 1)]
  have qY := mul_le_mul_of_nonneg_left eY hQ
  have bnY := mul_le_mul_of_nonneg_left sY hB
  have bjY := (mul_le_mul_of_nonneg_left jB (sq_nonneg a)).trans
    (by nlinarith only [mul_le_mul_of_nonneg_left a2Y hB] : a^2 * (4*B) ≤ 4*(B*Y^2))
  have baY := (mul_le_mul_of_nonneg_left nB (sq_nonneg (a^2))).trans
    (by nlinarith only [mul_le_mul_of_nonneg_left aY hB] : (a^2)^2 * (4*B) ≤ 4*(B*Y^2))
  change _ ≤ 512 * (1 + B + Q) * Y^2
  nlinarith only [b1, b2, b3, b4, n1.2, n2.2, n3.2, hbn, hbt, hp.2, he,
    qY, bnY, bjY, baY, mul_nonneg hQ (sq_nonneg Y), mul_nonneg hB (sq_nonneg Y), sq_nonneg Y]

/-- The spatial average sets the rate of the uniform vector potential. -/
noncomputable def uniformRate (n J Jt w : Fn 1) (a : ℝ) (ψ : Wf N 1) : ℝ :=
  (feedback n J Jt w a ψ 0).re

/-- The zero-average scalar potential in the uniform-vector gauge. -/
noncomputable def scalarDrive (n J Jt w : Fn 1) (a : ℝ) (ψ : Wf N 1) : Fn 1 :=
  primitive (feedback n J Jt w a ψ)

/-- The bounded part B of the penalized field U=B−∂ₓj, evaluated on a trial state. -/
noncomputable def penaltyBase (n J Jt w : Fn 1) (a : ℝ) (ψ : Wf N 1) : Fn 1 :=
  scalarDrive n J Jt w a ψ + (dx J + (2*a) • dx n)

/-- The driving field has the prescribed product with n, and all its spatial modes
are accounted for by the real uniform rate and the periodic scalar potential. -/
theorem feedback_equations {w n J Jt : Fn 1} (hw : VeeAssumption w)
    {c : ℝ} (hc : 0 < c) (hp : ∀ x, c ≤ (pointValue n x).re)
    (hn : MemHs 4 n) (hJ : MemHs 3 J) (ht : MemHs 1 Jt)
    (rn : IsReal n) (rJ : IsReal J) (rt : IsReal Jt)
    (a : ℝ) {ψ : Wf N 1} (hψ : MemH12 ψ) :
    let g := feedback n J Jt w a ψ
    let V := scalarDrive n J Jt w a ψ
    IsReal g ∧ IsReal V ∧ V 0 = 0 ∧ product n g = numerator n J Jt w a ψ ∧
      ∀ k, g k = (if k = 0 then (uniformRate n J Jt w a ψ : ℂ) else 0) + dx V k := by
  let B := normHsSq 4 n + normHsSq 3 J + normHsSq 1 Jt
  have b0 := nx_normHsSq_nonneg 4 n
  have b1 := nx_normHsSq_nonneg 3 J
  have b2 := nx_normHsSq_nonneg 1 Jt
  obtain ⟨_, _, bound⟩ := numerator_bound (N := N) hw (B := B) (by dsimp [B]; linarith)
  have hF := (bound n J Jt hn (by dsimp [B]; linarith) hJ (by dsimp [B]; linarith)
    ht (by dsimp [B]; linarith) a ψ hψ).1
  have hn' := summable_of_memHs_two (by decide) (memHs_two_of_memHs_four hn)
  obtain ⟨_, he, _, real⟩ := divideForce_spec hn' hF hc hp
  have rg := real rn (numerator_real rn rJ rt hw a hψ)
  refine ⟨rg, primitive_real rg, primitive_zero_mode _, he, fun k => ?_⟩
  simp only [scalarDrive, dx, derivative_primitive]
  by_cases h : k = 0
  · subst k
    have h0 := rg 0
    simp only [neg_zero] at h0
    exact (by simpa only [ite_true, add_zero, uniformRate, feedback] using
      (Complex.conj_eq_iff_re.mp h0.symm).symm)
  · simp [h]

/-- The scalar multiplier added to the current penalty is real on a real target history. -/
theorem penaltyBase_real {w n J Jt : Fn 1} (hw : VeeAssumption w) {c : ℝ} (hc : 0 < c)
    (pos : ∀ x, c ≤ (pointValue n x).re) (hn : MemHs 4 n) (hj : MemHs 3 J) (ht : MemHs 1 Jt)
    (rn : IsReal n) (rj : IsReal J) (rt : IsReal Jt) (a : ℝ) {ψ : Wf N 1} (hm : MemH12 ψ) :
    IsReal (penaltyBase n J Jt w a ψ) := by
  have rv := (feedback_equations hw hc pos hn hj ht rn rj rt a hm).2.1
  exact real_add rv (real_add (dx_real rj) (real_scale _ (dx_real rn)))

/-- The uniform rate, scalar potential and penalty base satisfy a single bound uniform
in the spectral cutoff. The energy on the right uses the actual trial state. -/
theorem feedback_energy_bound {w : Fn 1} (hw : VeeAssumption w)
    {B c : ℝ} (hB : 0 ≤ B) (hc : 0 < c) :
    ∃ C ≥ 0, ∀ n J Jt : Fn 1, MemHs 4 n → normHsSq 4 n ≤ B →
      MemHs 3 J → normHsSq 3 J ≤ B → MemHs 1 Jt → normHsSq 1 Jt ≤ B →
      (∀ x, c ≤ (pointValue n x).re) → ∀ (a : ℝ) (ψ : Wf N 1), MemH12 ψ →
      let V := scalarDrive n J Jt w a ψ
      let U := penaltyBase n J Jt w a ψ
      MemHs 2 V ∧ MemHs 2 U ∧
        uniformRate n J Jt w a ψ ^ 2 + normHsSq 2 V + normHsSq 2 U ≤
          C * (1 + normH12Sq ψ + a ^ 2) ^ 2 := by
  obtain ⟨Q, hQ, num⟩ := numerator_bound (N := N) hw hB
  obtain ⟨D, hD, div⟩ := drive_bound hc hB
  refine ⟨3 * (D*Q) + 100 * B, by positivity, ?_⟩
  intro n J Jt hn bn hJ bJ ht bt hp a ψ hψ
  let Y := 1 + normH12Sq ψ + a^2
  let g := feedback n J Jt w a ψ
  let V := scalarDrive n J Jt w a ψ
  obtain ⟨hF, hb⟩ := num n J Jt hn bn hJ bJ ht bt a ψ hψ
  obtain ⟨_, hV, _, he⟩ := div n _ hn bn hp hF
  have hv : ‖g 0‖^2 + normHsSq 2 V ≤ D*Q*Y^2 := by
    calc _ ≤ ‖g 0‖^2 + normHsSq 2 V + normHsSq 1 g := by linarith [nx_normHsSq_nonneg 1 g]
      _ ≤ D * normHsSq 1 (numerator n J Jt w a ψ) := he
      _ ≤ D * (Q * Y^2) := mul_le_mul_of_nonneg_left hb hD
      _ = _ := by ring
  have j := dx_bound 2 hJ
  have d := dx_bound 2 (memHs_mono (show 3 ≤ 4 by decide) hn)
  have p := add_norm j.1 (d.1.smul (2*a))
  have q := add_norm hV (j.1.add (d.1.smul (2*a)))
  rw [scale_norm] at p
  have dn : normHsSq 2 (dx n) ≤ 4 * B := by
    linarith [d.2, du_normHsSq_le_of_le (show 3 ≤ 4 by decide) hn]
  have en : 0 ≤ normH12Sq ψ := normH12Sq_nonneg' hψ
  have e1 : 1 ≤ Y^2 := by dsimp [Y]; nlinarith [sq_nonneg a, sq_nonneg (normH12Sq ψ + a^2)]
  have ea : a^2 ≤ Y^2 := by
    have hb' : a^2 ≤ Y := by dsimp [Y]; linarith
    have h' : 1 ≤ Y := by dsimp [Y]; linarith [sq_nonneg a]
    nlinarith [mul_nonneg (by linarith : 0 ≤ Y) (sub_nonneg.mpr h'), sq_nonneg (Y-1)]
  have ha := (mul_le_mul_of_nonneg_left dn (sq_nonneg a)).trans
    (by nlinarith only [mul_le_mul_of_nonneg_left ea hB] : a^2 * (4*B) ≤ 4*(B*Y^2))
  have hr : (g 0).re ^ 2 ≤ ‖g 0‖ ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm (g 0)) 2
  refine ⟨hV, hV.add (j.1.add (d.1.smul _)), ?_⟩
  change (g 0).re ^ 2 + normHsSq 2 V + normHsSq 2 (V + _) ≤ _ * Y^2
  change normHsSq 2 (V + _) ≤ 2 * normHsSq 2 V + _ at q
  nlinarith only [hr, hv, p, q, ha, j.2, bJ, mul_le_mul_of_nonneg_left e1 hB,
    mul_nonneg hB (sq_nonneg Y), sq_nonneg ‖g 0‖]

end DFT.Continuum.Torus.TDDFT.RingCurrent
