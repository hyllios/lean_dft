/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis, Codex
-/
import DFT.Continuum.Torus.TimeDependent.Current.Ring.Flow.Drive

/-!
# Weak stability of the reconstructed drive

By duality, the uniform H¹ estimate for division by a real positive density
also controls H⁻¹ differences. Taking a spatial primitive then controls the
scalar potential in L². The constant Fourier mode separately controls the uniform
vector potential rate in the uniqueness argument.
-/

open QM.ManyBody.Torus QM.ManyBody.Torus.Ring

namespace DFT.Continuum.Torus.TimeDependent.Current.Ring

open DFT.Continuum.Torus.TDDFT QM.ManyBody.Torus
open DFT.Continuum.Torus.TDDFT.RingCurrent QM.ManyBody.Torus.Ring
open DFT.Continuum.Torus.TimeDependent.Density

open Complex Set UnitAddTorus ForMathlib MeasureTheory
open scoped ComplexConjugate

/-- The squared inhomogeneous H⁻¹ norm, including the spatial average. -/
noncomputable def weakNormSq (f : Fn 1) : ℝ := ∑' k, (1 + kSq k)⁻¹ * ‖f k‖ ^ 2

private theorem weak_summable {f : Fn 1} (hf : MemL2 f) :
    Summable fun k => (1 + kSq k)⁻¹ * ‖f k‖ ^ 2 :=
  Summable.of_nonneg_of_le (fun k => mul_nonneg (inv_nonneg.mpr (bracket_pos k).le) (sq_nonneg _))
    (fun k => mul_le_of_le_one_left (sq_nonneg _) (inv_le_one_of_one_le₀ (one_le_bracket k))) hf

private theorem weak_nonneg (f : Fn 1) : 0 ≤ weakNormSq f :=
  tsum_nonneg fun k => mul_nonneg (inv_nonneg.mpr (bracket_pos k).le) (sq_nonneg _)

private theorem product_ae {n g F : Fn 1} (hn : Summable n) (hg : MemL2 g) (hF : MemL2 F)
    (he : product n g = F) :
    fnToL2 F hF =ᵐ[torusMeasure (Fin 1)] fun x => contOfCoeff n hn x * fnToL2 g hg x := by
  apply ae_eq_of_mFourierCoeff_eq (integrable_torusL2 _)
    (integrable_cont_mul _ (integrable_torusL2 _))
  intro k
  rw [mFourierCoeff_fnToL2, ← product_position hn hg, he]

/-- A real density can be moved across the L² pairing, including for complex tests. -/
theorem product_pair {n g F w r : Fn 1} (hn : Summable n) (hr : IsReal n)
    (hg : MemL2 g) (hF : MemL2 F) (hw : MemL2 w) (ht : MemL2 r)
    (he : product n g = F) (hv : product n w = r) :
    (∑' k, conj (F k) * w k) = ∑' k, conj (g k) * r k := by
  have hn2 : MemL2 n := summable_sq_of_summable hn
  have real := (isReal_iff_ae n hn2).mp hr
  rw [fnToL2_eq_toLp n hn hn2] at real
  rw [← integral_conj_mul_ofCoeff F w hF hw, ← integral_conj_mul_ofCoeff g r hg ht]
  apply integral_congr_ae
  filter_upwards [product_ae hn hg hF he, product_ae hn hw ht hv, real,
    ContinuousMap.coeFn_toLp (p := 2) (μ := torusMeasure (Fin 1)) (𝕜 := ℂ) (contOfCoeff n hn)]
      with x hx hy hi hc
  change conj (fnToL2 F hF x) * fnToL2 w hw x = conj (fnToL2 g hg x) * fnToL2 r ht x
  rw [hx, hy, map_mul, Complex.conj_eq_iff_im.mpr (hc ▸ hi)]
  ring

/-- The same operator bound holds for the negative Sobolev norm by testing against
the Bessel potential of the actual force, divided by the prescribed density. -/
theorem weak_divide_bound {c : ℝ} (hc : 0 < c) {B : ℝ} (hB : 0 ≤ B) :
    ∃ C ≥ 0, ∀ n F : Fn 1, MemHs 4 n → normHsSq 4 n ≤ B → IsReal n →
      (∀ x, c ≤ (pointValue n x).re) → MemHs 1 F →
      weakNormSq (divideForce n F) ≤ C * weakNormSq F := by
  obtain ⟨C, hC, strong⟩ := drive_bound hc hB
  refine ⟨C, hC, ?_⟩
  intro n F hn hB' hr hp hF
  let g := divideForce n F
  have ns := summable_of_memHs_two (by decide) (memHs_two_of_memHs_four hn)
  have hg := divideForce_spec ns hF hc hp
  let r (k : Mom 1) := (((1 + kSq k)⁻¹ : ℝ) : ℂ) * g k
  have eqn (k : Mom 1) : (1 + kSq k ^ 1) * ‖r k‖ ^ 2 = (1 + kSq k)⁻¹ * ‖g k‖ ^ 2 := by
    rw [pow_one, show ‖r k‖ = (1 + kSq k)⁻¹ * ‖g k‖ by
      simp only [r, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (bracket_pos k))]]
    field_simp [(bracket_pos k).ne']
  have ht : MemHs 1 r := (weak_summable hg.1).congr fun k => (eqn k).symm
  have htE : normHsSq 1 r = weakNormSq g := tsum_congr eqn
  let w := divideForce n r
  obtain ⟨hw, hV, hprod, hest⟩ := strong n r hn hB' hp ht
  have hwE : normHsSq 1 w ≤ C * weakNormSq g := by
    rw [← htE]
    exact le_trans (le_add_of_nonneg_left (add_nonneg (sq_nonneg _) (nx_normHsSq_nonneg _ _))) hest
  have wpos (k : Mom 1) : 0 < (1 + kSq k)⁻¹ := inv_pos.mpr (bracket_pos k)
  have hs : Summable fun k => ((1 + kSq k)⁻¹)⁻¹ * ‖w k‖ ^ 2 := by
    simpa [MemHs] using hw
  have hcs := (vo_cs wpos (weak_summable hF.memL2) hs).2
  have hpairs := product_pair ns hr hg.1 hF.memL2 hw.memL2 ht.memL2 hg.2.1 hprod
  rw [hpairs] at hcs
  have pair : (∑' k, conj (g k) * r k) = ((weakNormSq g : ℝ) : ℂ) := by
    rw [weakNormSq, ofReal_tsum]
    apply tsum_congr
    intro k
    rw [show conj (g k) * r k = (((1 + kSq k)⁻¹ : ℝ) : ℂ) * (conj (g k) * g k) by dsimp [r]; ring,
      Complex.conj_mul', Complex.ofReal_mul, Complex.ofReal_pow]
  rw [pair, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (weak_nonneg g)] at hcs
  have sw : (∑' k, ((1 + kSq k)⁻¹)⁻¹ * ‖w k‖ ^ 2) = normHsSq 1 w := by
    simp [normHsSq]
  rw [sw] at hcs
  apply vo_le_of_sq_le (weak_nonneg g) hC (weak_nonneg F)
  exact hcs.trans ((mul_le_mul_of_nonneg_left hwE (weak_nonneg F)).trans_eq (by ring))

/-- Taking the mean and the primitive of an H⁻¹ force controls the rate of the
uniform vector potential and the L² scalar potential together. -/
theorem weak_split_bound {g : Fn 1} (hg : MemL2 g) :
    ‖g 0‖ ^ 2 + normL2Sq (primitive g) ≤ 3 * weakNormSq g := by
  have hs := weak_summable hg
  have h0 := hs.le_tsum 0 (fun k _ => mul_nonneg (inv_nonneg.mpr (bracket_pos k).le) (sq_nonneg _))
  have hz : ‖g 0‖ ^ 2 ≤ weakNormSq g := by simpa [weakNormSq, kSq] using h0
  have hp (k : Mom 1) : ‖primitive g k‖ ^ 2 ≤ 2 * ((1 + kSq k)⁻¹ * ‖g k‖ ^ 2) := by
    by_cases h : k = 0
    · simp [h, kSq]
    have hk : 1 ≤ kSq k := by nlinarith [ke_four_pi_sq_le_kSq h, Real.two_le_pi]
    have hs' : ‖derivativeSymbol k‖ ^ 2 = kSq k := by
      simp [derivativeSymbol, kSq, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_intCast, mul_pow, sq_abs]
    rw [primitive, norm_div, div_pow, hs']
    field_simp [(bracket_pos k).ne', (kSq_pos_of_ne_zero h).ne']
    nlinarith [mul_le_mul_of_nonneg_right hk (sq_nonneg ‖g k‖)]
  have hm := (primitive_bound (qb_memHs_zero hg).1).1.memL2
  have hb := hm.tsum_le_tsum hp (hs.mul_left 2)
  rw [tsum_mul_left] at hb
  change normL2Sq (primitive g) ≤ 2 * weakNormSq g at hb
  linarith

/-- For the same density, a difference in numerators measured in H⁻¹ controls
the difference of the uniform rates and that of the scalar potentials in L². -/
theorem weak_drive_difference {c B : ℝ} (hc : 0 < c) (hB : 0 ≤ B) :
    ∃ C ≥ 0, ∀ n F H : Fn 1, MemHs 4 n → normHsSq 4 n ≤ B → IsReal n →
      (∀ x, c ≤ (pointValue n x).re) → MemHs 1 F → MemHs 1 H →
      let g := divideForce n F
      let h := divideForce n H
      ((g 0).re - (h 0).re)^2 + normL2Sq (primitive g - primitive h) ≤ C * weakNormSq (F-H) := by
  obtain ⟨C, hC, bound⟩ := weak_divide_bound hc hB
  refine ⟨3*C, by positivity, ?_⟩
  intro n F H hn bn rn hp hf hh g h
  have ns := summable_of_memHs_two (by decide) (memHs_two_of_memHs_four hn)
  have hq := (divideForce_spec ns (hf.sub hh) hc hp).1
  have d := weak_split_bound hq
  have est := bound n (F-H) hn bn rn hp (hf.sub hh)
  have p := d.trans (mul_le_mul_of_nonneg_left est (by norm_num))
  rw [divideForce_sub ns hc hp hf hh, primitive_sub] at p
  have q := pow_le_pow_left₀ (abs_nonneg _) (abs_re_le_norm (g 0 - h 0)) 2
  rw [sq_abs, Complex.sub_re] at q
  change ‖g 0 - h 0‖^2 + normL2Sq (primitive g - primitive h) ≤ _ at p
  linarith

end DFT.Continuum.Torus.TimeDependent.Current.Ring
