/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis, Codex
-/
import DFT.Continuum.Torus.TDDFT.RingCurrent

/-!
# Recovering the periodic primitive of a ring force

The scalar part of the force determines a potential up to its spatial average.
Dividing each nonconstant Fourier mode by its physical wave number gains one full
Sobolev derivative. The constant mode is retained separately as the uniform drive.
-/

namespace DFT.Continuum.Torus.TDDFT.RingCurrent

open ForMathlib UnitAddTorus MeasureTheory Filter Set Topology
open scoped ComplexConjugate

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
theorem existsUnique_primitive {s : ℕ} (f : Field) (hf : MemHs s (mFourierCoeff f))
    (hzero : (∫ x, f x ∂torusMeasure (Fin 1)) = 0) :
    ∃! V : Field, MemHs (s + 1) (mFourierCoeff V) ∧
      (∫ x, V x ∂torusMeasure (Fin 1)) = 0 ∧ HasWeakDerivMulti (Pi.single 0 1) V f := by
  let c := primitive (mFourierCoeff f)
  have hc := (primitive_bound hf).1
  let V : Field := ofCoeff c hc.memL2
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
