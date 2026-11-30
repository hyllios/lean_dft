/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis, Codex
-/
import ForMathlib.Analysis.Fourier.TorusFrequency
import ForMathlib.Analysis.Fourier.TorusSobolevBounds
import ForMathlib.Analysis.Fourier.TorusDeriv

/-!
# The mean-zero periodic primitive on the unit circle

A weak derivative and the spatial mean determine a periodic function.
Dividing each nonconstant Fourier mode by its physical wave number gains one full
Sobolev derivative. The mean gives the constant term in the decomposition.
-/

namespace DFT.Continuum.Torus.TDDFT.RingCurrent

open ForMathlib UnitAddTorus MeasureTheory Filter Set Topology
open scoped ComplexConjugate

/-- On the ring a weak spatial derivative and the spatial average determine the field.
For each nonzero Fourier mode the single momentum component is nonzero. -/
theorem eq_of_derivative_and_mean {f g d : TorusL2 (Fin 1)}
    (hf : HasWeakDerivMulti (Pi.single 0 1) f d)
    (hg : HasWeakDerivMulti (Pi.single 0 1) g d)
    (hm : (∫ x, f x ∂torusMeasure (Fin 1)) = ∫ x, g x ∂torusMeasure (Fin 1)) : f = g := by
  apply eq_of_mFourierCoeff_eq
  intro k
  by_cases hk : k = 0
  · subst k
    simpa only [mFourierCoeff_zero_eq_integral] using hm
  · have hk0 : k 0 ≠ 0 := by
      intro h
      apply hk
      funext i
      rw [Subsingleton.elim i 0]
      exact h
    have hc : (2 * (Real.pi : ℂ) * Complex.I * (k 0 : ℂ)) ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero) (by exact_mod_cast hk0)
    have h₁ := (hasWeakDeriv_iff _ _ _).mp ((hasWeakDerivMulti_single _ _ _).mp hf) k
    have h₂ := (hasWeakDeriv_iff _ _ _).mp ((hasWeakDerivMulti_single _ _ _).mp hg) k
    exact mul_left_cancel₀ hc (h₁.symm.trans h₂)

/-- Fourier symbol of differentiation on the unit ring. -/
noncomputable def derivativeSymbol (k : Mom 1) : ℂ := 2 * Real.pi * Complex.I * (k 0 : ℂ)

/-- Fourier coefficients of the periodic mean-zero primitive, discarding the constant mode. -/
noncomputable def primitive (f : Fn 1) : Fn 1 := fun k => f k / derivativeSymbol k

theorem symbol_norm_sq (k : Mom 1) : ‖derivativeSymbol k‖ ^ 2 = kSq k := by
  simp [derivativeSymbol, kSq, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_intCast, mul_pow, sq_abs]

private theorem symbol_ne_zero {k : Mom 1} (hk : k ≠ 0) : derivativeSymbol k ≠ 0 := by
  intro h
  have hz := symbol_norm_sq k
  rw [h, norm_zero, zero_pow (by decide : 2 ≠ 0)] at hz
  exact (kSq_pos_of_ne_zero hk).ne' hz.symm

/-- Differentiation of the primitive recovers every nonconstant mode. -/
theorem derivative_primitive (f : Fn 1) (k : Mom 1) :
    derivativeSymbol k * primitive f k = if k = 0 then 0 else f k := by
  by_cases h : k = 0
  · simp [h, primitive, derivativeSymbol]
  · simp only [h, ↓reduceIte, primitive]
    rw [mul_comm, div_mul_cancel₀ _ (symbol_ne_zero h)]

@[simp] theorem primitive_zero_mode (f : Fn 1) : primitive f 0 = 0 := by
  simp [primitive, derivativeSymbol]

/-- Spatial derivative of a periodic scalar field in Fourier coefficients. -/
noncomputable def dx (f : Fn 1) : Fn 1 := fun k => derivativeSymbol k * f k

theorem dx_bound (s : ℕ) {f : Fn 1} (hf : MemHs (s + 1) f) :
    MemHs s (dx f) ∧ normHsSq s (dx f) ≤ 2 * normHsSq (s+1) f := by
  have h (k : Mom 1) : (1 + kSq k ^ s) * ‖dx f k‖ ^ 2 ≤
      2 * ((1 + kSq k ^ (s+1)) * ‖f k‖ ^ 2) := by
    have hs := symbol_norm_sq k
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

/-- In one spatial dimension an H¹ function has absolutely summable Fourier coefficients. -/
theorem summable_norm_H1 {V : Fn 1} (h : MemHs 1 V) : Summable fun q => ‖V q‖ := by
  have hw : Summable fun q : Mom 1 => (1 + kSq q)⁻¹ := by
    simpa only [Real.rpow_neg_one] using
      (summable_bracket_rpow_neg (D := 1) (σ := 1) (by norm_num))
  have hh : Summable fun q => (1 + kSq q) * ‖V q‖ ^ 2 := by simpa [MemHs] using h
  apply Summable.of_nonneg_of_le (fun q => norm_nonneg (V q)) _ (hh.add hw)
  intro q
  change ‖V q‖ ≤ (1 + kSq q) * ‖V q‖ ^ 2 + (1 + kSq q)⁻¹
  simpa only [mul_one, one_pow, one_div] using
    (mul_le_weighted (bracket_pos q) (norm_nonneg (V q)) (zero_le_one : (0:ℝ) ≤ 1))

/-- The primitive of a real force is a real potential. -/
theorem primitive_real {f : Fn 1} (hf : IsReal f) : IsReal (primitive f) := by
  intro k
  simp [primitive, derivativeSymbol, hf k, mul_assoc, map_ofNat]

private theorem primitive_weight_le (s : ℕ) (f : Fn 1) (k : Mom 1) :
    (1 + kSq k ^ (s + 1)) * ‖primitive f k‖ ^ 2 ≤ (1 + kSq k ^ s) * ‖f k‖ ^ 2 := by
  by_cases h : k = 0
  · simp only [h, primitive_zero_mode, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero]
    exact mul_nonneg (by have := kSq_nonneg (0 : Mom 1); positivity) (sq_nonneg _)
  have hk : 1 ≤ kSq k := by nlinarith [ke_four_pi_sq_le_kSq h, Real.two_le_pi]
  rw [primitive, norm_div, div_pow, symbol_norm_sq, ← mul_div_assoc,
    div_le_iff₀ (by linarith : 0 < kSq k), pow_succ]
  nlinarith [mul_le_mul_of_nonneg_right hk (sq_nonneg ‖f k‖)]

/-- The mean-zero primitive maps Hˢ into Hˢ⁺¹ with operator norm at most one for the
Fourier norms of the scalar theorem. -/
theorem primitive_bound {s : ℕ} {f : Fn 1} (hf : MemHs s f) :
    MemHs (s + 1) (primitive f) ∧ normHsSq (s + 1) (primitive f) ≤ normHsSq s f := by
  have h := primitive_weight_le s f
  have hm : MemHs (s + 1) (primitive f) :=
    Summable.of_nonneg_of_le (fun k => mul_nonneg (by have := kSq_nonneg k; positivity)
      (sq_nonneg _)) h hf
  exact ⟨hm, hm.tsum_le_tsum h hf⟩

theorem primitive_sub (f g : Fn 1) : primitive (f - g) = primitive f - primitive g := by
  funext k
  exact sub_div _ _ _

private theorem primitive_smul (r : ℝ) (f : Fn 1) : primitive (r • f) = r • primitive f := by
  funext k
  simp [primitive, Complex.real_smul, mul_div_assoc]

/-- Taking a ring primitive preserves continuity in time and gains one spatial derivative. -/
theorem primitive_cont {s : ℕ} {f : ℝ → Fn 1} {T : ℝ} (hf : ContHs s f T) :
    ContHs (s + 1) (fun t => primitive (f t)) T := by
  refine ⟨fun t ht => (primitive_bound (hf.1 t ht)).1, fun t ht => ?_⟩
  apply squeeze_zero' (Eventually.of_forall fun _ => nx_normHsSq_nonneg _ _) _ (hf.2 t ht)
  filter_upwards [self_mem_nhdsWithin] with u hu
  rw [← primitive_sub]
  exact (primitive_bound ((hf.1 u hu).sub (hf.1 t ht))).2

/-- The time derivative commutes with the periodic mean-zero primitive. -/
theorem primitive_hasDeriv {s : ℕ} {f f' : ℝ → Fn 1} {T : ℝ}
    (hf : ContHs s f T) (hd : HasDerivHs s f f' T) :
    HasDerivHs (s + 1) (fun t => primitive (f t)) (fun t => primitive (f' t)) T := by
  refine ⟨fun t ht => (primitive_bound (hd.1 t ht)).1, fun t ht => ?_⟩
  apply squeeze_zero' (Eventually.of_forall fun _ => nx_normHsSq_nonneg _ _) _ (hd.2 t ht)
  filter_upwards [self_mem_nhdsWithin] with u hu
  rw [← primitive_sub, ← primitive_smul, ← primitive_sub]
  exact (primitive_bound ((((hf.1 u hu.1).sub (hf.1 t ht)).smul _).sub (hd.1 t ht))).2

/-- The weak endpoint of the same inversion. The left side is the H⁻¹ norm squared of
the primitive and the right side uses the H⁻² Bessel weight of the internal force. -/
theorem primitive_dual_bound (f : Fn 1)
    (hf : Summable fun k => ((1 + kSq k) ^ 2)⁻¹ * ‖f k‖ ^ 2) :
    Summable (fun k => (1 + kSq k)⁻¹ * ‖primitive f k‖ ^ 2) ∧
    (∑' k, (1 + kSq k)⁻¹ * ‖primitive f k‖ ^ 2) ≤
      2 * ∑' k, ((1 + kSq k) ^ 2)⁻¹ * ‖f k‖ ^ 2 := by
  have h (k : Mom 1) : (1 + kSq k)⁻¹ * ‖primitive f k‖ ^ 2 ≤
      2 * (((1 + kSq k) ^ 2)⁻¹ * ‖f k‖ ^ 2) := by
    by_cases hz : k = 0
    · rw [hz, primitive_zero_mode, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero]
      have := bracket_pos (0 : Mom 1)
      positivity
    have hk : 1 ≤ kSq k := by nlinarith [ke_four_pi_sq_le_kSq hz, Real.two_le_pi]
    have hp : 0 < kSq k := by linarith
    have hb := bracket_pos k
    rw [primitive, norm_div, div_pow, symbol_norm_sq]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hk (sq_nonneg ‖f k‖)]
  have hm := Summable.of_nonneg_of_le (fun k => mul_nonneg (inv_nonneg.mpr (bracket_pos k).le)
    (sq_nonneg _)) h (hf.mul_left 2)
  exact ⟨hm, (hm.tsum_le_tsum h (hf.mul_left 2)).trans_eq (tsum_mul_left ..)⟩

/-- A ring force splits uniquely into a constant and the derivative of a mean-zero
periodic potential. The decomposition retains the constant mode even when the force
has a nonzero spatial average. -/
theorem existsUnique_force_split {s : ℕ} {f : Fn 1} (hf : MemHs s f) (hr : IsReal f) :
    ∃! pair : ℝ × Fn 1, MemHs (s + 1) pair.2 ∧ IsReal pair.2 ∧ pair.2 0 = 0 ∧
      ∀ k, f k = (if k = 0 then (pair.1 : ℂ) else 0) + derivativeSymbol k * pair.2 k := by
  have hzero : (↑(f 0).re : ℂ) = f 0 := by
    have h := hr 0
    simp only [neg_zero] at h
    exact Complex.conj_eq_iff_re.mp h.symm
  refine ⟨⟨(f 0).re, primitive f⟩, ⟨(primitive_bound hf).1, primitive_real hr,
    primitive_zero_mode f, fun k => ?_⟩, ?_⟩
  · change f k = (if k = 0 then (↑(f 0).re : ℂ) else 0) + derivativeSymbol k * primitive f k
    rw [derivative_primitive]
    split_ifs with hk
    · simpa [hk] using hzero.symm
    · simp
  · rintro ⟨a, V⟩ ⟨_, _, hV, he⟩
    apply Prod.ext
    · have hz := he 0
      simp only [ite_true, derivativeSymbol, Pi.zero_apply, Int.cast_zero, mul_zero, zero_mul,
        add_zero] at hz
      exact_mod_cast (congrArg Complex.re hz).symm
    · funext k
      by_cases hk : k = 0
      · simpa [hk] using hV
      · apply mul_left_cancel₀ (symbol_ne_zero hk)
        rw [derivative_primitive]
        simpa [hk] using (he k).symm

/-- Existence and uniqueness of the zero-average primitive in position space for a
zero-average force. Its weak derivative equals the force and it gains one Sobolev order. -/
theorem existsUnique_primitive {s : ℕ} (f : TorusL2 (Fin 1)) (hf : MemHs s (mFourierCoeff f))
    (hzero : (∫ x, f x ∂torusMeasure (Fin 1)) = 0) :
    ∃! V : TorusL2 (Fin 1), MemHs (s + 1) (mFourierCoeff V) ∧
      (∫ x, V x ∂torusMeasure (Fin 1)) = 0 ∧ HasWeakDerivMulti (Pi.single 0 1) V f := by
  let c := primitive (mFourierCoeff f)
  have hc := (primitive_bound hf).1
  let V : TorusL2 (Fin 1) := ofCoeff c hc.memL2
  have hV (k : Mom 1) : mFourierCoeff V k = c k := mFourierCoeff_ofCoeff _ _ _
  have hm : (∫ x, V x ∂torusMeasure (Fin 1)) = 0 := by
    rw [← mFourierCoeff_zero_eq_integral, hV]
    exact primitive_zero_mode _
  have hd : HasWeakDerivMulti (Pi.single 0 1) V f := by
    apply (hasWeakDerivMulti_single _ _ _).mpr
    apply (hasWeakDeriv_iff _ _ _).mpr
    intro k
    rw [hV]
    change _ = derivativeSymbol k * primitive (mFourierCoeff f) k
    rw [derivative_primitive]
    split_ifs with hk
    · simpa [hk, mFourierCoeff_zero_eq_integral] using hzero
    · rfl
  exact ⟨V, ⟨by rwa [funext hV], hm, hd⟩, fun W hW =>
    eq_of_derivative_and_mean hW.2.2 hd (hW.2.1.trans hm.symm)⟩

end DFT.Continuum.Torus.TDDFT.RingCurrent
