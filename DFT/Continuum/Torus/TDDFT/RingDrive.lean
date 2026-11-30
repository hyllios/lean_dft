/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis, Codex
-/
import DFT.Continuum.Torus.TDDFT.RingCirculation
import DFT.Continuum.Torus.TDDFT.KrhoExist

/-!
# The force divided by the density on the ring

For the quotient g = F/n the spatially varying scalar potential is its mean-zero
primitive V. It satisfies the scalar elliptic equation KₙV = (mean g) n′ − F′.
This gives two derivatives of V from one derivative of F, with a uniform bound
from the elliptic estimate already used for the scalar density theorem.
-/

namespace DFT.Continuum.Torus.TDDFT.RingCurrent

open Complex Set UnitAddTorus ForMathlib MeasureTheory

/-- Fourier coefficients of the product of a bounded density and a force. -/
noncomputable def product (n g : Fn 1) : Fn 1 := fun k => ∑' l, n (k - l) * g l

/-- Multiplying the derivative of the primitive subtracts the constant part of the force. -/
theorem appliedForce_primitive {n g : Fn 1} (hn : Summable n) (hg : MemL2 g) (k : Mom 1) :
    appliedForce n (primitive g) k = product n g k - n k * g 0 := by
  classical
  have hs : Summable fun l => n (k - l) * g l := by
    exact ((Equiv.subLeft k).summable_iff.mpr (summable_mul_sub hn hg k)).congr
      fun l => by simp only [Function.comp_apply, Equiv.subLeft_apply, sub_sub_cancel]
  let z (l : Mom 1) : ℂ := if l = 0 then n k * g 0 else 0
  have hz : Summable z := summable_of_ne_finset_zero (s := {0}) fun l h => by
    simp only [Finset.mem_singleton] at h
    simp [z, h]
  have ez : ∑' l, z l = n k * g 0 := by simp [z]
  rw [appliedForce, product, ← ez, ← hs.tsum_sub hz]
  apply tsum_congr
  intro l
  rw [derivative_primitive]
  by_cases h : l = 0 <;> simp [h, z]

/-- The scalar elliptic equation for the primitive of the quotient F/n. -/
theorem kAct_primitive {n g F : Fn 1} (hn : Summable n) (hg : MemL2 g)
    (he : product n g = F) (k : Mom 1) :
    kAct n (primitive g) k = derivativeSymbol k * (n k * g 0 - F k) := by
  have h := derivative_appliedForce n (primitive g) k
  rw [appliedForce_primitive hn hg, he] at h
  linear_combination h

/-- On the unit ring, the H¹ norm bounds the L² norm of the spatial derivative. -/
theorem derivative_bound {f : Fn 1} (h : MemHs 1 f) :
    MemL2 (fun k => derivativeSymbol k * f k) ∧
    normL2Sq (fun k => derivativeSymbol k * f k) ≤ normHsSq 1 f := by
  have hb k : ‖derivativeSymbol k * f k‖ ^ 2 ≤ (1 + kSq k ^ 1) * ‖f k‖ ^ 2 := by
    have e : ‖derivativeSymbol k‖ ^ 2 = kSq k := by
      simp [derivativeSymbol, kSq, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_intCast, mul_pow, sq_abs]
    rw [norm_mul, mul_pow, e, pow_one]
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have hm := Summable.of_nonneg_of_le (fun k => sq_nonneg _) hb h
  exact ⟨hm, hm.tsum_le_tsum hb h⟩

/-- Uniform H² control of the scalar part of a drive whose product with n is F.
Only the zeroth Fourier coefficient of the quotient enters the right-hand side. -/
theorem primitive_quotient_bound {c : ℝ} (hc : 0 < c) (A : ℝ) :
    ∃ C ≥ 0, ∀ (n g F : Fn 1), (Summable fun k => (1 + kSq k) * ‖n k‖) →
      (∑' k, (1 + kSq k) * ‖n k‖) ≤ A → (∀ x, c ≤ (pointValue n x).re) →
      MemHs 1 n → MemL2 g → MemHs 1 F → product n g = F →
      MemHs 2 (primitive g) ∧ normHsSq 2 (primitive g) ≤
        C * (‖g 0‖ ^ 2 * normHsSq 1 n + normHsSq 1 F) := by
  obtain ⟨C, hC, sol⟩ := kAct_exists (D := 1) hc A
  refine ⟨2 * C, by positivity, ?_⟩
  intro n g F hn hA hpos hn1 hg hF he
  let R (k : Mom 1) := derivativeSymbol k * (n k * g 0 - F k)
  have hr (k : Mom 1) : ‖R k‖ ^ 2 ≤ 2 * (‖g 0‖ ^ 2 * ‖derivativeSymbol k * n k‖ ^ 2 +
      ‖derivativeSymbol k * F k‖ ^ 2) := by
    have hh := norm_add_sq_le ((g 0) * (derivativeSymbol k * n k)) (-(derivativeSymbol k * F k))
    have e : R k = g 0 * (derivativeSymbol k * n k) + -(derivativeSymbol k * F k) := by
      dsimp only [R]
      ring
    rw [e]
    simpa only [norm_neg, norm_mul, mul_pow, mul_add] using hh
  have hL := derivative_bound hn1
  have hM := derivative_bound hF
  have hsum := ((hL.1.mul_left (‖g 0‖ ^ 2)).add hM.1).mul_left 2
  have hR : MemL2 R := Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hr hsum
  have hest : normL2Sq R ≤ 2 * (‖g 0‖ ^ 2 * normHsSq 1 n + normHsSq 1 F) := by
    have hh := hR.tsum_le_tsum hr hsum
    simp only [tsum_mul_left, (hL.1.mul_left _).tsum_add hM.1] at hh
    exact hh.trans (by gcongr <;> first | exact hL.2 | exact hM.2)
  obtain ⟨V, hV, hz, hK, hb⟩ := sol n hn hA hpos R hR (by simp [R, derivativeSymbol])
  have hprim := (primitive_bound (qb_memHs_zero hg).1).1
  have eq : primitive g = V := kAct_injective (ke_summable_of_l1 hn) hc hpos hprim
    (memHs_mono (by decide) hV) (primitive_zero_mode g) hz
    (hK ▸ funext (kAct_primitive (ke_summable_of_l1 hn) hg he))
  rw [eq]
  exact ⟨hV, hb.trans ((mul_le_mul_of_nonneg_left hest hC).trans_eq (by ring))⟩

theorem continuous_coeff_l2 (f : C(UnitAddTorus (Fin 1), ℂ)) :
    MemL2 (mFourierCoeff f) := by
  have h := summable_sq_mFourierCoeff (f.toLp 2 (torusMeasure (Fin 1)) ℂ)
  exact h.congr fun k => congrArg (fun z : ℂ => ‖z‖ ^ 2) (mFourierCoeff_toLp f k)

private theorem continuous_parseval (f : C(UnitAddTorus (Fin 1), ℂ)) :
    normL2Sq (mFourierCoeff f) = ∫ x, ‖f x‖ ^ 2 ∂torusMeasure (Fin 1) := by
  let L : Field := f.toLp 2 (torusMeasure (Fin 1)) ℂ
  have he : mFourierCoeff L = mFourierCoeff f := funext (mFourierCoeff_toLp f)
  rw [← he, normL2Sq_eq_integral _ (summable_sq_mFourierCoeff L)]
  have hL : fnToL2 (mFourierCoeff L) (summable_sq_mFourierCoeff L) = L := ofCoeff_mFourierCoeff L
  rw [hL]
  exact integral_congr_ae ((ContinuousMap.coeFn_toLp (p := 2) (μ := torusMeasure (Fin 1))
    (𝕜 := ℂ) f).mono fun x hx => congrArg (fun z : ℂ => ‖z‖ ^ 2) hx)

/-- Fourier multiplication by a continuous density is pointwise multiplication in L². -/
theorem product_position {n f : Fn 1} (hn : Summable n) (hf : MemL2 f) :
    product n f = mFourierCoeff (fun x => contOfCoeff n hn x * fnToL2 f hf x) := by
  funext k
  rw [mFourierCoeff_contOfCoeff_mul, product, ← (Equiv.subLeft k).tsum_eq]
  simp only [Equiv.subLeft_apply, sub_sub_cancel, mFourierCoeff_fnToL2]

/-- A strictly positive density distinguishes all square-integrable forces. -/
theorem product_injective {n : Fn 1} (hn : Summable n) {c : ℝ} (hc : 0 < c)
    (hp : ∀ x, c ≤ (pointValue n x).re) {g h : Fn 1} (hg : MemL2 g) (hh : MemL2 h)
    (he : product n g = product n h) : g = h := by
  let N := contOfCoeff n hn
  have nz (y : UnitAddTorus (Fin 1)) : N y ≠ 0 := by
    obtain ⟨x, rfl⟩ := exists_coe_eq y
    have h := hp x
    rw [pointValue_eq_contOfCoeff n hn] at h
    exact norm_pos_iff.mp ((hc.trans_le h).trans_le (Complex.re_le_norm _))
  rw [product_position hn hg, product_position hn hh] at he
  have ae := ae_eq_of_mFourierCoeff_eq (integrable_cont_mul N (integrable_torusL2 (fnToL2 g hg)))
    (integrable_cont_mul N (integrable_torusL2 (fnToL2 h hh))) (congrFun he)
  have heq : fnToL2 g hg =ᵐ[torusMeasure (Fin 1)] fnToL2 h hh :=
    ae.mono fun y hy => mul_left_cancel₀ (nz y) hy
  funext k
  rw [← mFourierCoeff_fnToL2 g hg k, ← mFourierCoeff_fnToL2 h hh k, mFourierCoeff_congr_ae heq]

/-- Differentiating an H² primitive controls the full H¹ force after its spatial
average is added back. -/
theorem quotient_bound_of_primitive {g : Fn 1} (hg : MemHs 2 (primitive g)) :
    MemHs 1 g ∧ normHsSq 1 g ≤ ‖g 0‖ ^ 2 + 2 * normHsSq 2 (primitive g) := by
  classical
  let m (k : Mom 1) : ℝ := if k = 0 then ‖g 0‖ ^ 2 else 0
  have hm : Summable m := summable_of_ne_finset_zero (s := {0}) fun k hk => by
    simp only [Finset.mem_singleton] at hk
    simp [m, hk]
  have hb (k : Mom 1) : (1 + kSq k ^ 1) * ‖g k‖ ^ 2 ≤
      m k + 2 * ((1 + kSq k ^ 2) * ‖primitive g k‖ ^ 2) := by
    by_cases h : k = 0
    · simp [h, m, kSq]
    have e : derivativeSymbol k * primitive g k = g k := by simpa [h] using derivative_primitive g k
    have hs : ‖derivativeSymbol k‖ ^ 2 = kSq k := by
      simp [derivativeSymbol, kSq, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_intCast, mul_pow, sq_abs]
    rw [← e, norm_mul, mul_pow, hs, pow_one]
    simp only [m, h, ↓reduceIte, zero_add]
    have hw : (1 + kSq k) * kSq k ≤ 2 * (1 + kSq k ^ 2) := by
      nlinarith [sq_nonneg (kSq k - 1)]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hw (sq_nonneg ‖primitive g k‖)
  have hs := hm.add (hg.mul_left (2 : ℝ))
  have hh := Summable.of_nonneg_of_le (fun k => mul_nonneg
    (by have := kSq_nonneg k; positivity) (sq_nonneg _)) hb hs
  refine ⟨hh, (hh.tsum_le_tsum hb hs).trans_eq ?_⟩
  rw [hm.tsum_add (hg.mul_left (2 : ℝ)), tsum_mul_left]
  simp [m, normHsSq]

theorem product_continuous {n : Fn 1} (hn : Summable n)
    (g : C(UnitAddTorus (Fin 1), ℂ)) :
    product n (mFourierCoeff g) = mFourierCoeff (contOfCoeff n hn * g) := by
  let L : Field := g.toLp 2 (torusMeasure (Fin 1)) ℂ
  have co : mFourierCoeff L = mFourierCoeff g := funext (mFourierCoeff_toLp g)
  rw [← co, product_position hn (summable_sq_mFourierCoeff L)]
  have hL : fnToL2 (mFourierCoeff L) (summable_sq_mFourierCoeff L) = L := ofCoeff_mFourierCoeff L
  rw [hL]
  have he : ∀ᵐ x ∂torusMeasure (Fin 1), L x = g x :=
    ContinuousMap.coeFn_toLp (p := 2) (μ := torusMeasure (Fin 1)) (𝕜 := ℂ) g
  exact funext (mFourierCoeff_congr_ae (he.mono fun x hx => congrArg (contOfCoeff n hn x * ·) hx))

/-- Division by the positive density produces an actual L² field. Its squared norm is
bounded by the squared norm of the numerator divided by the squared density floor. -/
theorem exists_quotient {n F : Fn 1} (hn : Summable n) (hF : MemHs 1 F)
    {c : ℝ} (hc : 0 < c) (hpos : ∀ x, c ≤ (pointValue n x).re) :
    ∃ g : Fn 1, MemL2 g ∧ product n g = F ∧ normL2Sq g ≤ c⁻¹ ^ 2 * normL2Sq F ∧
      (IsReal n → IsReal F → IsReal g) := by
  let N := contOfCoeff n hn
  have hs := (summable_norm_H1 hF).of_norm
  let f := contOfCoeff F hs
  have low (y : UnitAddTorus (Fin 1)) : c ≤ ‖N y‖ := by
    obtain ⟨x, rfl⟩ := exists_coe_eq y
    have lower := hpos x
    rw [pointValue_eq_contOfCoeff n hn] at lower
    exact lower.trans (Complex.re_le_norm _)
  have nz y : N y ≠ 0 := norm_pos_iff.mp (hc.trans_le (low y))
  let G : C(UnitAddTorus (Fin 1), ℂ) := ⟨fun y => f y / N y, f.continuous.div N.continuous nz⟩
  have eqn : N * G = f := by
    ext x
    change N x * (f x / N x) = f x
    field_simp [nz x]
  have coef : mFourierCoeff f = F := funext (mFourierCoeff_contOfCoeff F hs)
  refine ⟨mFourierCoeff G, continuous_coeff_l2 G, ?_, ?_, ?_⟩
  · rw [product_continuous hn G]
    exact (congrArg (fun r : C(UnitAddTorus (Fin 1), ℂ) => mFourierCoeff r) eqn).trans coef
  · rw [← coef, continuous_parseval, continuous_parseval, ← integral_const_mul]
    apply integral_mono
    · exact (G.continuous.norm.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    · exact ((f.continuous.norm.pow 2).const_mul _).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    intro x
    change ‖f x / N x‖ ^ 2 ≤ _
    rw [norm_div, div_eq_mul_inv, mul_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (inv_anti₀ hc (low x)) 2) (sq_nonneg _)
  · intro nr fr
    have re (a : Fn 1) (ha : Summable a) (hr : IsReal a) :
        ∀ᵐ y ∂torusMeasure (Fin 1), (contOfCoeff a ha y).im = 0 := by
      let L : Field := (contOfCoeff a ha).toLp 2 (torusMeasure (Fin 1)) ℂ
      have hL : ∀ k, mFourierCoeff L k = a k := fun k =>
        (mFourierCoeff_toLp _ k).trans (mFourierCoeff_contOfCoeff a ha k)
      have hR := (forall_mFourierCoeff_neg_iff_ae_im L).mp (fun k => by rw [hL, hL]; exact hr k)
      filter_upwards [hR, ContinuousMap.coeFn_toLp (p := 2) (μ := torusMeasure (Fin 1))
        (𝕜 := ℂ) (contOfCoeff a ha)] with y hy he
      exact he ▸ hy
    let L : Field := G.toLp 2 (torusMeasure (Fin 1)) ℂ
    have hr : ∀ᵐ y ∂torusMeasure (Fin 1), (L y).im = 0 := by
      filter_upwards [re n hn nr, re F hs fr, ContinuousMap.coeFn_toLp (p := 2)
        (μ := torusMeasure (Fin 1)) (𝕜 := ℂ) G] with y hy hz he
      change ((G.toLp 2 (torusMeasure (Fin 1)) ℂ) y).im = 0
      rw [he]
      change (f y / N y).im = 0
      simp [div_im, f, N, hy, hz]
    intro k
    have hcoeff : mFourierCoeff L = mFourierCoeff G := funext (mFourierCoeff_toLp G)
    exact hcoeff ▸ (forall_mFourierCoeff_neg_iff_ae_im L).mpr hr k

/-- The quotient used in the drive is uniquely specified by its product with the
prescribed density on the square-integrable domain. -/
noncomputable def divideForce (n F : Fn 1) : Fn 1 :=
  open Classical in
  if h : ∃ g : Fn 1, MemL2 g ∧ product n g = F then h.choose else 0

theorem divideForce_spec {n F : Fn 1} (hn : Summable n) (hF : MemHs 1 F)
    {c : ℝ} (hc : 0 < c) (hp : ∀ x, c ≤ (pointValue n x).re) :
    MemL2 (divideForce n F) ∧ product n (divideForce n F) = F ∧
    normL2Sq (divideForce n F) ≤ c⁻¹ ^ 2 * normL2Sq F ∧
    (IsReal n → IsReal F → IsReal (divideForce n F)) := by
  obtain ⟨g, hg, he, hb, hr⟩ := exists_quotient hn hF hc hp
  have h : ∃ r : Fn 1, MemL2 r ∧ product n r = F := ⟨g, hg, he⟩
  have eq : h.choose = g := product_injective hn hc hp h.choose_spec.1 hg
    (h.choose_spec.2.trans he.symm)
  simpa only [divideForce, dite_eq_left h, eq] using And.intro hg ⟨he, hb, hr⟩

/-- On densities with a common positive floor and H⁴ bound, the uniform field rate,
the scalar H² potential, and the H¹ force are bounded by one data-dependent constant
times the H¹ norm of the force numerator. All norms in this statement are squared. -/
theorem drive_bound {c : ℝ} (hc : 0 < c) {B : ℝ} (hB : 0 ≤ B) :
    ∃ C ≥ 0, ∀ n F : Fn 1, MemHs 4 n → normHsSq 4 n ≤ B →
      (∀ x, c ≤ (pointValue n x).re) → MemHs 1 F →
      let g := divideForce n F
      MemHs 1 g ∧ MemHs 2 (primitive g) ∧ product n g = F ∧
        ‖g 0‖ ^ 2 + normHsSq 2 (primitive g) + normHsSq 1 g ≤ C * normHsSq 1 F := by
  obtain ⟨K, hK, weight⟩ := ke_l1_le_H4 (D := 1) (by decide)
  obtain ⟨C, hC, solve⟩ := primitive_quotient_bound hc (Real.sqrt (K * B))
  let L := C * (c⁻¹ ^ 2 * (2 * B) + 1)
  refine ⟨2 * c⁻¹ ^ 2 + 3 * L, by dsimp [L]; positivity, ?_⟩
  intro n F hn hBn hp hF
  let g := divideForce n F
  have hw := weight n hn
  have hA := Real.le_sqrt_of_sq_le (hw.2.trans (mul_le_mul_of_nonneg_left hBn hK))
  obtain ⟨hg, he, hL, _⟩ := divideForce_spec (ke_summable_of_l1 hw.1) hF hc hp
  have hz : ‖g 0‖ ^ 2 ≤ c⁻¹ ^ 2 * normHsSq 1 F := by
    exact ((show Summable fun q => ‖g q‖ ^ 2 from hg).le_tsum 0 (fun _ _ => sq_nonneg _)).trans
      (hL.trans (mul_le_mul_of_nonneg_left (nx_normL2Sq_le_H1 hF) (sq_nonneg _)))
  have hn1 := memHs_mono (show 1 ≤ 4 by decide) hn
  have hnB := (du_normHsSq_le_of_le (show 1 ≤ 4 by decide) hn).trans (by linarith : _ ≤ 2 * B)
  obtain ⟨hV, hE⟩ := solve n g F hw.1 hA hp hn1 hg hF he
  have hVb : normHsSq 2 (primitive g) ≤ L * normHsSq 1 F := by
    calc _ ≤ C * (‖g 0‖ ^ 2 * normHsSq 1 n + normHsSq 1 F) := hE
      _ ≤ C * ((c⁻¹ ^ 2 * normHsSq 1 F) * (2 * B) + normHsSq 1 F) := by
        exact mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul hz hnB (nx_normHsSq_nonneg _ _)
            (mul_nonneg (sq_nonneg _) (nx_normHsSq_nonneg _ _))) le_rfl) hC
      _ = _ := by dsimp [L]; ring
  obtain ⟨h1, h1b⟩ := quotient_bound_of_primitive hV
  exact ⟨h1, hV, he, by change ‖g 0‖ ^ 2 + _ + _ ≤ _; nlinarith only [hz, hVb, h1b]⟩

theorem product_sub {n g h : Fn 1} (hn : Summable n) (hg : MemL2 g) (hh : MemL2 h) :
    product n (g - h) = product n g - product n h := by
  have sm {f : Fn 1} (hf : MemL2 f) k : Summable fun l => n (k - l) * f l :=
    ((Equiv.subLeft k).summable_iff.mpr (summable_mul_sub hn hf k)).congr fun l => by
      simp only [Function.comp_apply, Equiv.subLeft_apply, sub_sub_cancel]
  funext k
  simp only [product, Pi.sub_apply, mul_sub, (sm hg k).tsum_sub (sm hh k)]

/-- For a fixed positive density, subtracting two numerators subtracts their forces. -/
theorem divideForce_sub {n F H : Fn 1} (hn : Summable n) {c : ℝ} (hc : 0 < c)
    (hp : ∀ x, c ≤ (pointValue n x).re) (hF : MemHs 1 F) (hH : MemHs 1 H) :
    divideForce n (F - H) = divideForce n F - divideForce n H := by
  have f := divideForce_spec hn hF hc hp
  have h := divideForce_spec hn hH hc hp
  have d := divideForce_spec hn (hF.sub hH) hc hp
  exact product_injective hn hc hp d.1 (qb_memL2_sub f.1 h.1)
    (by rw [product_sub hn f.1 h.1, f.2.1, h.2.1, d.2.1])

end DFT.Continuum.Torus.TDDFT.RingCurrent
