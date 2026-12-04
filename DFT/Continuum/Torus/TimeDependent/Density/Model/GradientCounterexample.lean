/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Model.Gradient
import QM.ManyBody.Torus.OneParticle.Kinetic
import ForMathlib.Analysis.Fourier.TorusReflect
import Mathlib.Data.Int.Interval
import Mathlib.Analysis.Real.Pi.Bounds

/-! # Failure of the kinetic-energy bound for the squared gradient in TeX 546 -/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus
open MeasureTheory ForMathlib UnitAddTorus Complex
open scoped ComplexConjugate

private abbrev Z := ℤ
private abbrev P := Fin 1 → Mom 1
private def coord : P ≃ Z := (Equiv.funUnique (Fin 1) (Mom 1)).trans (Equiv.funUnique (Fin 1) ℤ)
private def singleCoord : Mom 1 ≃ Z := Equiv.funUnique (Fin 1) ℤ
private noncomputable def block (n : ℕ) := Finset.Icc (1 : Z) (2*n)
private noncomputable def amp (n : ℕ) := (√(2*(n : ℝ)))⁻¹
private noncomputable def wave (j : Z) := 2*Real.pi*j

private noncomputable def polynomial (n : ℕ) (c : ℝ) (p : P) : ℂ :=
  ↑(c * (if coord p = 0 then 1 else if coord p ∈ block n then amp n / wave (coord p) else 0) : ℝ)

private theorem card_block (n : ℕ) : ((block n).card : ℝ) = 2*n := by
  exact_mod_cast (by simp [block] : ((block n).card : ℤ) = 2 * ↑n)

private theorem wave_sq (p : P) : kSqN p = wave (coord p)^2 := by
  rw [show kSqN p = kSq (p 0) from Fin.sum_univ_one _,kSq, Fin.sum_univ_one]
  change _ = (2 * Real.pi * ((p 0 0 : ℤ) : ℝ))^2
  ring

private theorem polynomial_finite (n : ℕ) (c : ℝ) :
    (Function.support (polynomial n c)).Finite := by
  classical
  refine ((insert 0 (block n)).finite_toSet.preimage coord.injective.injOn).subset ?_
  intro p hp
  contrapose hp
  have h : coord p ∉ insert 0 (block n) := hp
  simp only [Finset.mem_insert,not_or] at h
  simp [Function.mem_support,polynomial,h.1,h.2]

private theorem polynomial_mem (n : ℕ) (c : ℝ) (s : ℕ) : MemHsN s (polynomial n c) := by
  let F := (polynomial_finite n c).toFinset
  apply summable_of_ne_finset_zero (s := F)
  intro p hp
  have hz : polynomial n c p = 0 := by simpa [F,Function.mem_support] using hp
  simp [hz]

private theorem polynomial_low {n : ℕ} (hn : 0 < n) (c : ℝ) :
    normHsSqN 1 (polynomial n c) ≤ 3*c^2 := by
  classical
  have h0 : (0 : ℤ) ∉ block n := by simp [block]
  let f (j : Z) := if j = 0 then c else if j ∈ block n then c * (amp n / wave j) else 0
  have eqf p : polynomial n c p = (f (coord p) : ℂ) := by
    by_cases h : coord p = 0 <;> by_cases h' : coord p ∈ block n <;> simp [f,polynomial,h,h']
  have he (j : Z) (hj : j ∈ block n) : (1+(wave j)^2)*(f j)^2 ≤ 2*c^2*(amp n)^2 := by
    have h1 : (1 : ℤ) ≤ j := (Finset.mem_Icc.mp hj).1
    have hz : j ≠ 0 := ne_of_gt (zero_lt_one.trans_le h1)
    have hw : 1 ≤ wave j := by
      have hjr : (1 : ℝ) ≤ j := by exact_mod_cast h1
      dsimp [wave]
      nlinarith [Real.pi_gt_three,mul_nonneg (by positivity : 0 ≤ 2*Real.pi) (sub_nonneg.mpr hjr)]
    have hp : 0 < wave j := by linarith
    rw [show f j = c*(amp n/wave j) by simp [f,hj,hz]]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (wave j-1)] : 1 ≤ wave j ^ 2)
      (mul_nonneg (sq_nonneg c) (sq_nonneg (amp n)))]
  unfold normHsSqN
  simp only [pow_one, wave_sq,eqf,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rw [coord.tsum_eq (fun j => (1+wave j^2)*(f j)^2)]
  rw [tsum_eq_sum (s := insert 0 (block n)) fun j hj => by
    have h' : j ≠ 0 ∧ j ∉ block n := by simpa using hj
    simp [f,h'.1,h'.2],Finset.sum_insert h0]
  simp only [f,ite_eq_left rfl,wave,Int.cast_zero,mul_zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,add_zero,one_mul]
  calc c^2 + _ ≤ c^2 + ∑ _j ∈ block n, 2*c^2*(amp n)^2 :=
         add_le_add_right (Finset.sum_le_sum fun j hj => he j hj) _
       _ = _ := by
         simp only [Finset.sum_const,nsmul_eq_mul,card_block,amp,inv_pow,
           Real.sq_sqrt (by positivity : 0 ≤ 2*(n:ℝ))]
         field_simp
         ring

private theorem grad_formula (n : ℕ) (c : ℝ) (p : P) :
    derivCoeff (polynomial n c) 0 p =
      if coord p ∈ block n then I * ((c * amp n : ℝ) : ℂ) else 0 := by
  change 2 * Real.pi * I * ((coord p : ℤ) : ℂ) * polynomial n c p = _
  by_cases h : coord p ∈ block n
  · have h1 : (1 : ℤ) ≤ coord p := (Finset.mem_Icc.mp h).1
    have hz : coord p ≠ 0 := ne_of_gt (zero_lt_one.trans_le h1)
    simp [polynomial,h,hz,wave]
    have hh : ((coord p : ℤ) : ℂ) ≠ 0 := by exact_mod_cast hz
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero,hh]
  · rw [ite_eq_right h]
    by_cases hz : coord p = 0 <;> simp [polynomial,h,hz]

private theorem gradient_large {n : ℕ} (hn : 0 < n) {c : ℝ} (hc : 0 < c) (m : Mom 1)
    (hm : m 0 ∈ Finset.Icc (1 : ℤ) n) :
    c^2/2 ≤ (modelGradSq (polynomial n c) m).re := by
  let J := Finset.Icc (1 : ℤ) n
  let f (z : ℤ) : ℂ := if z ∈ block n then I * ((c * amp n : ℝ) : ℂ) else 0
  let t (z : ℤ) := conj (f z) * f (z+m 0)
  have eq : modelGradSq (polynomial n c) m = ∑' z, t z := by
    simp only [modelGradSq,Fin.sum_univ_one,density,rhoBil,Nat.cast_one,one_mul,grad_formula]
    rw [← coord.tsum_eq t]
    exact tsum_congr fun p => by simp [t,f,coord,Function.update_self]
  have ht : Summable t := summable_of_ne_finset_zero (s := block n) fun z hz => by simp [t,f,hz]
  have hpos z : 0 ≤ (t z).re := by
    by_cases hz : z ∈ block n <;> by_cases hs : z + m 0 ∈ block n <;>
      simp [t,f,hz,hs,Complex.mul_re,Complex.mul_im]
    nlinarith [sq_nonneg (c*amp n)]
  have hflat z (hz : z ∈ J) : (t z).re = (c*amp n)^2 := by
    have hz' := Finset.mem_Icc.mp hz
    have hm' := Finset.mem_Icc.mp hm
    have h1 : z ∈ block n := Finset.mem_Icc.mpr ⟨hz'.1,by omega⟩
    have h2 : z + m 0 ∈ block n := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
    simp [t,f,h1,h2,Complex.mul_re,Complex.mul_im]
    ring
  rw [eq,Complex.re_tsum ht]
  have hs : Summable (fun z => (t z).re) := ht.mapL Complex.reCLM
  refine le_trans ?_ (hs.sum_le_tsum J fun z _ => hpos z)
  rw [Finset.sum_congr rfl hflat,Finset.sum_const,nsmul_eq_mul]
  have hJ : (J.card : ℝ) = n := by
    exact_mod_cast (by simp [J,Int.card_Icc] : J.card = n)
  rw [hJ,mul_pow,amp,inv_pow,Real.sq_sqrt (by positivity)]
  field_simp
  norm_num

/-- The squared-gradient density is unbounded in L² even on a fixed H¹ ball
of normalized trigonometric polynomials. -/
theorem modelGradSq_unbounded_on_H1_ball :
    ∃ A : ℝ, ∀ L : ℝ, ∃ ψ : Wf 1 1,
      (Function.support ψ).Finite ∧ normL2SqN ψ = 1 ∧ normHsSqN 1 ψ ≤ A ∧
      MemL2 (modelGradSq ψ) ∧ L < normL2Sq (modelGradSq ψ) := by
  classical
  refine ⟨3,fun L => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 (36*L))
  have hn0 : 0 < n := by exact_mod_cast (le_max_left _ _).trans_lt hn
  let A := normL2SqN (polynomial n 1)
  have h1 : 1 ≤ A := by
    have h := (memL2N_of_memHsN (polynomial_mem n 1 1)).le_tsum (0 : P) (fun _ _ => sq_nonneg _)
    simpa [A,normL2SqN,polynomial,coord] using h
  have h3 : A ≤ 3 := by
    have h := (memL2N_of_memHsN (polynomial_mem n 1 1)).tsum_le_tsum
      (fun p => le_mul_of_one_le_left (sq_nonneg _) (by simpa using kSqN_nonneg p :
        1 ≤ 1+kSqN p ^ 1)) (polynomial_mem n 1 1)
    exact h.trans (by simpa [normHsSqN] using polynomial_low hn0 (1:ℝ))
  let c := (√A)⁻¹
  have hA : 0 < A := zero_lt_one.trans_le h1
  have hc : 0 < c := by dsimp [c]; positivity
  have hc2 : c^2 = A⁻¹ := by rw [show c = (√A)⁻¹ from rfl,inv_pow,Real.sq_sqrt hA.le]
  have hcsmall : c^2 ≤ 1 := by rw [hc2]; exact inv_le_one_of_one_le₀ h1
  have hcbig : (1:ℝ)/3 ≤ c^2 := by rw [hc2,one_div]; exact inv_anti₀ hA h3
  let ψ := polynomial n c
  have hm : normL2SqN ψ = 1 := by
    have he p : ‖ψ p‖^2 = c^2 * ‖polynomial n 1 p‖^2 := by
      dsimp only [ψ,polynomial]
      simp [Complex.norm_real,Real.norm_eq_abs,mul_pow]
    rw [normL2SqN,tsum_congr he,tsum_mul_left,hc2]
    exact inv_mul_cancel₀ hA.ne'
  obtain ⟨_,_,hG⟩ := modelGradSq_bound (D := 1) (by decide)
  have hG2 := (hG ψ (polynomial_mem n c 3)).1.memL2
  refine ⟨ψ,polynomial_finite _ _,hm,(polynomial_low hn0 _).trans (by linarith),hG2,?_⟩
  let J := Finset.Icc (1 : ℤ) n
  have hJ : (J.card : ℝ) = n := by exact_mod_cast (by simp [J,Int.card_Icc] : J.card = n)
  rw [normL2Sq, ← singleCoord.symm.tsum_eq]
  have hs : Summable fun i => ‖modelGradSq ψ (singleCoord.symm i)‖ ^ 2 :=
    singleCoord.symm.summable_iff.mpr hG2
  have hm' j (hj : j ∈ J) : (1:ℝ)/36 ≤ ‖modelGradSq ψ (singleCoord.symm j)‖ ^ 2 := by
    have h := (gradient_large hn0 hc (singleCoord.symm j) hj).trans (Complex.re_le_norm _)
    have h' : (1:ℝ)/6 ≤ ‖modelGradSq ψ (singleCoord.symm j)‖ := by linarith
    calc (1:ℝ)/36 = ((1:ℝ)/6)^2 := by norm_num
         _ ≤ _ := pow_le_pow_left₀ (by norm_num) h' 2
  have hsum := (Finset.sum_le_sum hm').trans (hs.sum_le_tsum J fun j _ => sq_nonneg _)
  rw [Finset.sum_const,nsmul_eq_mul,hJ] at hsum
  linarith [le_max_right 0 (36*L)]

/-- In position space even unit-mass polynomials with bounded H¹ norm can
have arbitrarily large fourth moment of the weak derivative. -/
theorem exists_gradient_fourth_unbounded :
    ∃ A : ℝ, ∀ L : ℝ, ∃ f g : TorusL2 (Fin 1),
      ‖f‖ = 1 ∧ HasWeakDeriv 0 f g ∧ ‖f‖ ^ 2 + ‖g‖ ^ 2 ≤ A ∧
      MemLp (fun t => g t) 4 (torusMeasure (Fin 1)) ∧
      L < ∫ t, ‖g t‖ ^ 4 ∂torusMeasure (Fin 1) := by
  classical
  obtain ⟨A,hA⟩ := modelGradSq_unbounded_on_H1_ball
  refine ⟨A,fun L => ?_⟩
  obtain ⟨ψ,hfin,hn,henergy,HG,hlarge⟩ := hA L
  let e := Equiv.funUnique (Fin 1) (Mom 1)
  let b (m : Mom 1) := ψ (e.symm m)
  let v (m : Mom 1) := derivCoeff ψ 0 (e.symm m)
  have hsupp : (Function.support b).Finite := hfin.preimage e.symm.injective.injOn
  have hvs : (Function.support v).Finite := hsupp.subset fun m hm => by
    contrapose hm
    have h : ψ (e.symm m) = 0 := by simpa [b,Function.mem_support] using hm
    simp [v,derivCoeff,h,Function.mem_support]
  have finiteL {z : Fn 1} (h : (Function.support z).Finite) : MemL2 z := by
    apply summable_of_ne_finset_zero (s := h.toFinset)
    intro m hm
    have hz : z m = 0 := by simpa [Function.mem_support] using hm
    simp [hz]
  let f := fnToL2 b (finiteL hsupp)
  let g := fnToL2 v (finiteL hvs)
  have hd : HasWeakDeriv 0 f g :=
    (hasWeakDeriv_iff 0 f g).2 fun m => by
      rw [show mFourierCoeff g m = v m from mFourierCoeff_fnToL2 ..,
        show mFourierCoeff f m = b m from mFourierCoeff_fnToL2 ..]
      rfl
  have hnorm {z : Fn 1} (hz : MemL2 z) :
      ‖fnToL2 z hz‖ ^ 2 = ∑' p : P, ‖z (e p)‖^2 := by
    rw [norm_sq_eq_tsum_mFourierCoeff,e.tsum_eq (fun m => ‖z m‖^2)]
    simp only [mFourierCoeff_fnToL2]
  have hfN : ‖f‖^2 = normL2SqN ψ := by simpa [f,b,normL2SqN] using hnorm (finiteL hsupp)
  have hvN : ‖g‖^2 = normL2SqN (derivCoeff ψ 0) := by
    simpa [g,v,normL2SqN] using hnorm (finiteL hvs)
  have h2 : MemL2N ψ := (e.summable_iff.mpr (finiteL hsupp)).congr fun p => by
    dsimp only [Function.comp_apply,b]
    rw [Equiv.symm_apply_apply]
  have hd2 : MemL2N (derivCoeff ψ 0) := (e.summable_iff.mpr (finiteL hvs)).congr fun p => by
    dsimp only [Function.comp_apply,v]
    rw [Equiv.symm_apply_apply]
  have hH : ‖f‖^2 + ‖g‖^2 = normHsSqN 1 ψ := by
    rw [hfN,hvN,normL2SqN,normL2SqN,← h2.tsum_add hd2]
    apply tsum_congr
    intro p
    rw [wave_sq]
    simp only [derivCoeff,norm_mul,norm_ofNat,Real.norm_eq_abs,Complex.norm_real,Complex.norm_I,
      mul_one,Complex.norm_intCast,wave,coord]
    change _ = (1 + ((2 * Real.pi * ((p 0 0 : ℤ) : ℝ)) ^ 2) ^ 1) * ‖ψ p‖ ^ 2
    rw [pow_one]
    simp only [mul_pow,sq_abs]
    ring
  let G := modelGradSq ψ
  have hFour (m : Mom 1) :
      mFourierCoeff (fun t => conj (g t) * g t) m = G m := by
    unfold mFourierCoeff
    change (∫ t, mFourier (-m) t * (conj (g t) * g t) ∂torusMeasure (Fin 1)) = _
    rw [integral_congr_ae (Filter.Eventually.of_forall fun t => by
      show mFourier (-m) t * (conj (g t) * g t) = conj (g t) * (mFourier (-m) t * g t)
      ring), integral_conj_mul_mFourier_mul g g (-m)]
    simp only [g,mFourierCoeff_fnToL2,sub_neg_eq_add,G,modelGradSq,Fin.sum_univ_one,density,
      rhoBil,Nat.cast_one,one_mul]
    rw [← e.tsum_eq (fun j => conj (v j) * v (j+m))]
    apply tsum_congr
    intro p
    simp only [v,Equiv.symm_apply_apply]
    congr 2
    funext i
    fin_cases i
    simp [e]
  have hint : Integrable (fun t => conj (g t) * g t) (torusMeasure (Fin 1)) := by
    have hi := L2.integrable_inner (𝕜 := ℂ) g g
    exact hi.congr (Filter.Eventually.of_forall fun t => by
      change g t * conj (g t) = conj (g t) * g t
      ring)
  have hAe := ae_eq_of_mFourierCoeff_eq (integrable_torusL2 (fnToL2 G HG)) hint
    (fun m => (mFourierCoeff_fnToL2 G HG m).trans (hFour m).symm)
  let gg := contOfCoeff v (summable_of_finite_support hvs)
  have hgg : ⇑g =ᵐ[torusMeasure (Fin 1)] gg := by
    dsimp only [g]
    rw [fnToL2_eq_toLp _ (summable_of_finite_support hvs)]
    exact ContinuousMap.coeFn_toLp (𝕜 := ℂ) (torusMeasure (Fin 1)) gg
  let : Fact ((1 : ENNReal) ≤ 4) := ⟨by norm_num⟩
  have hg4 := Lp.memLp (ContinuousMap.toLp 4 (torusMeasure (Fin 1)) ℂ gg)
  have h4 := (memLp_congr_ae ((ContinuousMap.coeFn_toLp (p := 4) (𝕜 := ℂ)
    (torusMeasure (Fin 1)) gg).trans hgg.symm)).mp hg4
  refine ⟨f,g,by nlinarith [norm_nonneg f],hd,hH.le.trans henergy,h4, hlarge.trans_eq ?_⟩
  rw [normL2Sq_eq_integral _ HG]
  apply integral_congr_ae
  filter_upwards [hAe] with t ht
  rw [ht,norm_mul,Complex.norm_conj]
  ring

end DFT.Continuum.Torus.TimeDependent.Density
