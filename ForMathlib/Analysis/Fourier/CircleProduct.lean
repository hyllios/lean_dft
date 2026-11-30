/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis, Codex
-/
import ForMathlib.Analysis.Fourier.CircleProfile
import ForMathlib.Analysis.Fourier.TorusConvolution

/-!
# Multiplication in H¹ on the circle

Fourier convolution represents pointwise multiplication. Absolute summability of H¹ coefficients and Young’s inequality control the product and its weak derivative.
-/

namespace DFT.Continuum.Torus.TDDFT.RingCurrent

open Complex ForMathlib UnitAddTorus MeasureTheory Filter Set Topology

/-- Fourier coefficients of the product of a bounded density and a force. -/
noncomputable def product (n g : Fn 1) : Fn 1 := fun k => ∑' l, n (k - l) * g l

theorem product_conv (n f : Fn 1) : product n f = keConv n f := by
  funext k
  rw [product, keConv, ← (Equiv.subLeft k).tsum_eq]
  simp only [Equiv.subLeft_apply, sub_sub_cancel]

/-- Subtracting two multipliers subtracts the corresponding products. -/
theorem product_sub_left {n m g : Fn 1} (hn : Summable n) (hm : Summable m)
    (hg : MemL2 g) : product (n - m) g = product n g - product m g := by
  simp only [product_conv]
  funext k
  simp only [keConv, Pi.sub_apply, sub_mul, (summable_mul_sub hn hg k).tsum_sub
    (summable_mul_sub hm hg k)]

theorem continuous_coeff_l2 (f : C(UnitAddTorus (Fin 1), ℂ)) :
    MemL2 (mFourierCoeff f) := by
  have h := summable_sq_mFourierCoeff (f.toLp 2 (torusMeasure (Fin 1)) ℂ)
  exact h.congr fun k => congrArg (fun z : ℂ => ‖z‖ ^ 2) (mFourierCoeff_toLp f k)

/-- Fourier multiplication by a continuous density is pointwise multiplication in L². -/
theorem product_position {n f : Fn 1} (hn : Summable n) (hf : MemL2 f) :
    product n f = mFourierCoeff (fun x => contOfCoeff n hn x * fnToL2 f hf x) := by
  funext k
  rw [mFourierCoeff_contOfCoeff_mul, product, ← (Equiv.subLeft k).tsum_eq]
  simp only [Equiv.subLeft_apply, sub_sub_cancel, mFourierCoeff_fnToL2]

theorem product_continuous {n : Fn 1} (hn : Summable n)
    (g : C(UnitAddTorus (Fin 1), ℂ)) :
    product n (mFourierCoeff g) = mFourierCoeff (contOfCoeff n hn * g) := by
  let L : (TorusL2 (Fin 1)) := g.toLp 2 (torusMeasure (Fin 1)) ℂ
  have co : mFourierCoeff L = mFourierCoeff g := funext (mFourierCoeff_toLp g)
  rw [← co, product_position hn (summable_sq_mFourierCoeff L)]
  have hL : fnToL2 (mFourierCoeff L) (summable_sq_mFourierCoeff L) = L := ofCoeff_mFourierCoeff L
  rw [hL]
  have he : ∀ᵐ x ∂torusMeasure (Fin 1), L x = g x :=
    ContinuousMap.coeFn_toLp (p := 2) (μ := torusMeasure (Fin 1)) (𝕜 := ℂ) g
  exact funext (mFourierCoeff_congr_ae (he.mono fun x hx => congrArg (contOfCoeff n hn x * ·) hx))

theorem product_sub {n g h : Fn 1} (hn : Summable n) (hg : MemL2 g) (hh : MemL2 h) :
    product n (g - h) = product n g - product n h := by
  have sm {f : Fn 1} (hf : MemL2 f) k : Summable fun l => n (k - l) * f l :=
    ((Equiv.subLeft k).summable_iff.mpr (summable_mul_sub hn hf k)).congr fun l => by
      simp only [Function.comp_apply, Equiv.subLeft_apply, sub_sub_cancel]
  funext k
  simp only [product, Pi.sub_apply, mul_sub, (sm hg k).tsum_sub (sm hh k)]

private theorem conv_summable {v g : Fn 1} (hv : Summable v) (hg : MemL2 g) (k : Mom 1) :
    Summable (fun l => v (k-l) * g l) :=
  ((Equiv.subLeft k).summable_iff.mpr (summable_mul_sub hv hg k)).congr
    fun l => by simp only [Function.comp_apply, Equiv.subLeft_apply, sub_sub_cancel]

/-- The Fourier product rule when the multiplier and its derivative have
absolutely convergent series. -/
theorem dx_product_of_summable {n g : Fn 1} (ns : Summable n) (ds : Summable (dx n))
    (hg : MemHs 1 g) : dx (product n g) = product (dx n) g + product n (dx g) := by
  funext k
  rw [Pi.add_apply, product, product, ← (conv_summable ds hg.memL2 k).tsum_add
    (conv_summable ns (dx_bound 0 hg).1.memL2 k)]
  change derivativeSymbol k * (∑' l, n (k-l)*g l) = _
  rw [← tsum_mul_left]
  apply tsum_congr
  intro l
  simp only [dx, derivativeSymbol, Pi.sub_apply, Int.cast_sub]
  ring

/-- The distributional product rule for a smooth density multiplier and an H¹ field. -/
theorem dx_product {n g : Fn 1} (hn : MemHs 4 n) (hg : MemHs 1 g) :
    dx (product n g) = product (dx n) g + product n (dx g) :=
  dx_product_of_summable (summable_of_memHs_two (by decide) (memHs_mono (by decide) hn))
    (summable_of_memHs_two (by decide) (memHs_mono (by decide) (dx_bound 3 hn).1)) hg

/-- An H¹ derivative and an L² function give H². -/
theorem memHs_two_of_dx {g : Fn 1} (hg : MemL2 g) (hd : MemHs 1 (dx g)) : MemHs 2 g := by
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (add_nonneg zero_le_one (sq_nonneg _))
    (sq_nonneg _)) (fun k => ?_) (hg.add hd)
  have sym : ‖derivativeSymbol k‖^2 = kSq k := by
    simp [derivativeSymbol, kSq, Complex.norm_real, Real.norm_eq_abs, Complex.norm_intCast, mul_pow, sq_abs]
  simp only [dx, norm_mul, mul_pow, sym, pow_one]
  nlinarith only [mul_nonneg (kSq_nonneg k) (sq_nonneg ‖g k‖)]

private theorem coeff_l1_bound : ∃ C ≥ (0 : ℝ), ∀ f : Fn 1, MemHs 1 f →
    (∑' k, ‖f k‖)^2 ≤ C * normHsSq 1 f := by
  let w (k : Mom 1) := 1 + kSq k
  have pos k : 0 < w k := bracket_pos k
  have sw : Summable fun k => (w k)⁻¹ := by
    simpa only [w,Real.rpow_neg_one] using summable_bracket_rpow_neg (D := 1) (σ := 1) (by norm_num)
  refine ⟨∑' k, (w k)⁻¹,tsum_nonneg (fun k => (inv_pos.mpr (pos k)).le),fun f hf => ?_⟩
  have s1 : Summable fun k => (1 / √(w k))^2 := sw.congr fun k => by
    rw [div_pow,Real.sq_sqrt (pos k).le,one_pow,one_div]
  have s2 : Summable fun k => (√(w k)*‖f k‖)^2 := hf.congr fun k => by
    simp only [mul_pow,Real.sq_sqrt (pos k).le,w,pow_one]
  have cs := (ForMathlib.summable_mul_and_tsum_mul_sq_le (f := fun k => 1 / √(w k))
    (g := fun k => √(w k)*‖f k‖) (fun k => by positivity) (fun k => by positivity) s1 s2).2
  have cancel k : 1 / √(w k) * (√(w k)*‖f k‖) = ‖f k‖ := by
    field_simp [(Real.sqrt_pos.mpr (pos k)).ne']
  simp only [cancel] at cs
  have ea k : (1 / √(w k))^2 = (w k)⁻¹ := by rw [div_pow,Real.sq_sqrt (pos k).le,one_pow,one_div]
  have eb k : (√(w k)*‖f k‖)^2 = (1+kSq k^1)*‖f k‖^2 := by
    rw [mul_pow,Real.sq_sqrt (pos k).le,pow_one]
  rw [tsum_congr ea,tsum_congr eb] at cs
  exact cs

private theorem H1_norm_split (f : Fn 1) (hf : MemL2 f) (hd : MemL2 (dx f)) :
    MemHs 1 f ∧ normHsSq 1 f = normL2Sq f + normL2Sq (dx f) := by
  have weight (k : Mom 1) : (1 + kSq k ^ 1) * ‖f k‖ ^ 2 =
      ‖f k‖ ^ 2 + ‖dx f k‖ ^ 2 := by
    simp only [dx, norm_mul, mul_pow, symbol_norm_sq, pow_one, add_mul, one_mul]
  refine ⟨(hf.add hd).congr (fun k => (weight k).symm), ?_⟩
  exact (tsum_congr weight).trans (hf.tsum_add hd)

/-- Pointwise multiplication is bounded on H¹ of the circle. Apply Young's
inequality to the Fourier product and to the two terms of its derivative. -/
theorem product_bound :
    ∃ C ≥ 0, ∀ n g : Fn 1, MemHs 1 n → MemHs 1 g → MemHs 1 (product n g) ∧
      normHsSq 1 (product n g) ≤ C * normHsSq 1 n * normHsSq 1 g := by
  obtain ⟨C,hC,embed⟩ := coeff_l1_bound
  refine ⟨5*C, by positivity, fun f g hf hg => ?_⟩
  have df := (dx_bound 0 hf).1.memL2
  have dg := (dx_bound 0 hg).1.memL2
  have young (a b : Fn 1) (ha : MemHs 1 a) (hb : MemL2 b) :
      MemL2 (product a b) ∧ normL2Sq (product a b) ≤ C * normHsSq 1 a * normL2Sq b := by
    rw [product_conv]
    obtain ⟨mem,bound⟩ := ke_young (summable_norm_H1 ha).of_norm hb
    exact ⟨mem,bound.trans (mul_le_mul_of_nonneg_right (embed a ha) (tsum_nonneg fun _ => sq_nonneg _))⟩
  have p := young f g hf hg.memL2
  have u := young f (dx g) hf dg
  have v := young g (dx f) hg df
  have law : dx (product f g) = product f (dx g) + product g (dx f) := by
    funext k
    have sv := summable_mul_sub (summable_norm_H1 hg).of_norm df k
    change derivativeSymbol k * (∑' j, f (k-j) * g j) =
      (∑' j, f (k-j) * dx g j) + product g (dx f) k
    rw [product_conv, keConv, ← (conv_summable (summable_norm_H1 hf).of_norm dg k).tsum_add sv,
      ← tsum_mul_left]
    apply tsum_congr
    intro j
    simp only [dx, derivativeSymbol, Pi.sub_apply, Int.cast_sub]
    ring
  have hd : MemL2 (dx (product f g)) := law ▸ qb_memL2_add u.1 v.1
  obtain ⟨mem,split⟩ := H1_norm_split _ p.1 hd
  refine ⟨mem, ?_⟩
  have addBound (a b : Fn 1) (ha : MemL2 a) (hb : MemL2 b) :
      normL2Sq (a+b) ≤ 2*normL2Sq a + 2*normL2Sq b := by
    have hn : MemL2 (-b) := by simpa [MemL2] using hb
    simpa [normL2Sq] using nx_normL2Sq_sub_le2 ha hn
  have bd := addBound _ _ u.1 v.1
  rw [split,law]
  have sf := (H1_norm_split f hf.memL2 df).2
  have sg := (H1_norm_split g hg.memL2 dg).2
  have nonneg (b : Fn 1) : 0 ≤ normL2Sq b := tsum_nonneg fun _ => sq_nonneg _
  have Cf := mul_nonneg hC (nx_normHsSq_nonneg 1 f)
  have Cg := mul_nonneg hC (nx_normHsSq_nonneg 1 g)
  calc
    _ ≤ C * normHsSq 1 f * normL2Sq g +
        (2*(C * normHsSq 1 f * normL2Sq (dx g)) + 2*(C * normHsSq 1 g * normL2Sq (dx f))) := by
          linarith [p.2,u.2,v.2]
    _ ≤ C * normHsSq 1 f * normHsSq 1 g +
        (2*(C * normHsSq 1 f * normHsSq 1 g) + 2*(C * normHsSq 1 g * normHsSq 1 f)) := by
          gcongr
          · linarith [nonneg (dx g)]
          · linarith [nonneg g]
          · linarith [nonneg f]
    _ = _ := by ring

private theorem profile_bound_one : ∃ C : ℝ, ∀ f : Fn 1, MemHs 1 f →
    ‖gaugeProfile f‖^2 ≤ C * normHsSq 1 f := by
  obtain ⟨C,_,h⟩ := coeff_l1_bound
  refine ⟨C,fun f hf => ?_⟩
  have le : ‖gaugeProfile f‖ ≤ ∑' k, ‖f k‖ :=
    (gaugeProfile f).norm_le (tsum_nonneg fun _ => norm_nonneg _) |>.mpr
      (ke_norm_contOfCoeff_le (summable_norm_H1 hf).of_norm)
  exact (pow_le_pow_left₀ (norm_nonneg _) le 2).trans (h f hf)

theorem gaugeProfile_cont_one {f : ℝ → Fn 1} {T : ℝ} (hf : ContHs 1 f T) :
    ContinuousOn (fun t => gaugeProfile (f t)) (Icc 0 T) := by
  obtain ⟨C,b⟩ := profile_bound_one
  intro t ht
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply (tendsto_sq_zero_iff fun _ => norm_nonneg _).mp
  apply squeeze_zero' (Eventually.of_forall fun _ => sq_nonneg _) _
    (by simpa using (hf.2 t ht).const_mul C)
  filter_upwards [self_mem_nhdsWithin] with u hu
  rw [← gaugeProfile_sub (summable_norm_H1 (hf.1 u hu)).of_norm (summable_norm_H1 (hf.1 t ht)).of_norm]
  exact b _ ((hf.1 u hu).sub (hf.1 t ht))

end DFT.Continuum.Torus.TDDFT.RingCurrent
