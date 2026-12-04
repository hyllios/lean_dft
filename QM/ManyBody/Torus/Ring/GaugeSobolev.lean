/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis, Codex
-/
import QM.ManyBody.Torus.Position.Product
import QM.ManyBody.Torus.Ring.Gauge
import QM.ManyBody.Torus.Ring.Translation

/-!
# Spatial regularity under multiplication by one-particle ring fields

On a ring, multiplication by an Hˢ one-body field preserves the many-body
space Hˢ for positive integer s. For the mixed initial domain two commutations
with the total momentum account for the third derivative of the gauge multiplier.
-/

open DFT DFT.Continuum DFT.Continuum.Torus DFT.Continuum.Torus.TDDFT DFT.Continuum.Torus.TDDFT.RingCurrent

namespace QM.ManyBody.Torus.Ring

open Complex Set ForMathlib UnitAddTorus MeasureTheory

variable {N : ℕ} [NeZero N]

private theorem mem_perm {s : ℕ} {ψ : Wf N 1} (σ : Equiv.Perm (Fin N)) :
    MemHsN s (permWf σ ψ) ↔ MemHsN s ψ := by
  let e := fbPermEquiv (D := 1) σ
  have h := e.summable_iff (f := fun p => (1+kSqN p^s)*‖ψ p‖^2)
  change (Summable (fun p => (1+kSqN (p ∘ σ)^s)*‖ψ (p ∘ σ)‖^2)) ↔ _ at h
  simpa only [MemHsN, kSqN_comp_perm, permWf] using h

private theorem norm_perm (s : ℕ) (ψ : Wf N 1) (σ : Equiv.Perm (Fin N)) :
    normHsSqN s (permWf σ ψ) = normHsSqN s ψ := by
  simpa only [normHsSqN, permWf, ne_fbPermEquiv_apply, kSqN_comp_perm] using
    (fbPermEquiv (D := 1) σ).tsum_eq (fun p => (1+kSqN p^s)*‖ψ p‖^2)

private theorem tagged_swap (j : Fin N) (f : Fn 1) (ψ : Wf N 1) :
    permWf (Equiv.swap 0 j) (neMj j f ψ) = mulOne f (permWf (Equiv.swap 0 j) ψ) := by
  ext p
  simp only [permWf, neMj, mulOne, ne_comp_swap_apply, ne_update_swap]

/-- One-dimensional Hˢ multiplication in any particle coordinate, including its
operator bound on the full many-body Sobolev norm. -/
theorem tagged_multiplier_bound (s : ℕ) (hs : 1 ≤ s) :
    ∃ C ≥ 0, ∀ (j : Fin N) (f : Fn 1) (ψ : Wf N 1), MemHs s f → MemHsN s ψ →
      MemHsN s (neMj j f ψ) ∧ normHsSqN s (neMj j f ψ) ≤ C * normHsSq s f * normHsSqN s ψ := by
  have hsr : (1 : ℝ) ≤ s := by exact_mod_cast hs
  obtain ⟨C,hC,bound⟩ := mulOne_bound (N := N) (D := 1) (s := s) (s₁ := s) (s₂ := 0)
    le_rfl le_rfl (by norm_num; linarith)
  refine ⟨C*2^s, by positivity, fun j f ψ hf hψ => ?_⟩
  let σ := Equiv.swap (0 : Fin N) j
  have perm := (mem_perm σ).mpr hψ
  have p k : (1+kSq k)^(s : ℝ)*‖f k‖^2 ≤ 2^s*((1+kSq k^s)*‖f k‖^2) := by
    rw [Real.rpow_natCast, ← mul_assoc]
    gcongr
    exact one_add_pow_le (kSq_nonneg k) s
  have hb := Summable.of_nonneg_of_le (fun k => mul_nonneg (Real.rpow_nonneg (bracket_pos k).le _)
    (sq_nonneg _)) p (hf.mul_left ((2 : ℝ)^s))
  have law := bound f (permWf σ ψ) hb (by simpa [totWeight,MemHsN] using perm)
  rw [← tagged_swap] at law
  refine ⟨(mem_perm σ).mp law.2.1, ?_⟩
  have weight := hb.tsum_le_tsum p (hf.mul_left ((2 : ℝ)^s))
  rw [tsum_mul_left] at weight
  have le := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left weight hC)
    (ne_normHsSqN_nonneg s (permWf σ ψ))
  have raw : normHsSqN s (permWf σ (neMj j f ψ)) ≤
      C * (∑' k, (1+kSq k)^(s : ℝ)*‖f k‖^2) * normHsSqN s (permWf σ ψ) := by
    simpa only [totWeight, Real.rpow_zero, mul_one, normHsSqN] using law.2.2
  simpa only [norm_perm, mul_assoc, normHsSq] using raw.trans le

private noncomputable def freq (f : Fn 1) : Fn 1 := fun k => (kComp k 0 : ℂ)*f k

private theorem freq_hs {s : ℕ} {f : Fn 1} (h : MemHs (s+1) f) : MemHs s (freq f) := by
  have e k : ‖freq f k‖ = ‖dx f k‖ := by
    simp [freq,dx,derivativeSymbol,kComp,norm_mul,mul_assoc]
  simpa only [MemHs, e] using (dx_bound s h).1

private theorem mom_squared (ψ : Wf N 1) : momentum (momentum ψ) = pSqN ψ := by
  ext k
  simp [momentum, rgMul, kComp, kSq, pSqN]
  ring

private theorem mom_h1 {ψ : Wf N 1} (hψ : MemH12 ψ) : MemHsN 1 (momentum ψ) := by
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (add_nonneg zero_le_one
    (pow_nonneg (kSqN_nonneg k) _)) (sq_nonneg _)) (fun k => ?_) hψ
  have K : (kComp (totalMom k) 0)^2 = kSq (totalMom k) := by simp [kSq,kComp,mul_pow]
  simp only [momentum,rgMul,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,K,pow_one]
  have h := sq_nonneg (kSq (totalMom k)-1)
  have e : kSq (totalMom k) ≤ 1+kSq (totalMom k)^2 := by linarith [kSq_nonneg (totalMom k)]
  have he := mul_le_mul_of_nonneg_left e (add_nonneg zero_le_one (kSqN_nonneg k))
  nlinarith only [mul_le_mul_of_nonneg_right he (sq_nonneg ‖ψ k‖)]

private theorem tagged_commute (j : Fin N) {f : Fn 1} {ψ : Wf N 1}
    (hf : MemL2 f) (hdf : MemL2 (freq f)) (hψ : MemL2N ψ) (hp : MemL2N (momentum ψ)) :
    momentum (neMj j f ψ) = neMj j f (momentum ψ) + neMj j (freq f) ψ := by
  funext k
  let g q := Function.update k j (k j-q)
  have inj : Function.Injective g := by
    intro q r he
    simpa [g] using congrFun he j
  have total q : totalMom (g q) = totalMom k-q := by
    simp only [g,totalMom,von_sum_update]; abel
  change (kComp (totalMom k) 0 : ℂ) * (∑' q, f q * ψ (g q)) =
    (∑' q, f q * momentum ψ (g q)) + ∑' q, freq f q * ψ (g q)
  rw [← tsum_mul_left]
  rw [← (fb_summable_slice hf hp inj).tsum_add (fb_summable_slice hdf hψ inj)]
  apply tsum_congr
  intro q
  change _ = f q*((kComp (totalMom (g q)) 0 : ℂ)*ψ (g q)) + freq f q * ψ (g q)
  rw [total]
  simp only [freq,kComp,Pi.sub_apply,Int.cast_sub,ofReal_mul,ofReal_ofNat,ofReal_intCast,ofReal_sub]
  dsimp only [g]
  ring


private theorem commute_h1 (j : Fin N) (f : Fn 1) (ψ : Wf N 1)
    (hf : MemHs 1 f) (hdf : MemHs 1 (freq f)) (hψ : MemHsN 1 ψ) (hp : MemHsN 1 (momentum ψ)) :
    momentum (neMj j f ψ) = neMj j f (momentum ψ) + neMj j (freq f) ψ :=
  tagged_commute (f := f) (ψ := ψ) j hf.memL2 hdf.memL2 (memL2N_of_memHsN hψ) (memL2N_of_memHsN hp)

/-- Multiplication by an H³ one-particle field preserves the mixed H¹₂ domain. -/
theorem tagged_multiplier_mixed (j : Fin N) {f : Fn 1} {ψ : Wf N 1}
    (hf : MemHs 3 f) (hψ : MemH12 ψ) : MemH12 (neMj j f ψ) := by
  obtain ⟨h1,hP⟩ := (memH12_iff_memHsN_one_pSqN ψ).mp hψ
  have hM := mom_h1 hψ
  have hMM : MemHsN 1 (momentum (momentum ψ)) := (mom_squared ψ) ▸ hP
  have f1 := memHs_mono (by decide : 1 ≤ 3) hf
  have df := freq_hs (s := 2) hf
  have d1 := memHs_mono (by decide : 1 ≤ 2) df
  have dd := freq_hs (s := 1) df
  have b := (tagged_multiplier_bound (N := N) 1 le_rfl).choose_spec.2 j
  have he := commute_h1 j f ψ f1 d1 h1 hM
  have he' := commute_h1 j f (momentum ψ) f1 d1 hM hMM
  have he'' := commute_h1 j (freq f) ψ d1 dd h1 hM
  have add (v w : Wf N 1) : momentum (v+w) = momentum v + momentum w := by
    ext k; simp [momentum,rgMul,mul_add]
  have plus {v w : Wf N 1} (v₁ : MemHsN 1 v) (w₁ : MemHsN 1 w) : MemHsN 1 (v+w) :=
    summable_weighted_add (w := fun k => 1+kSqN k^1)
      (fun k => add_nonneg zero_le_one (pow_nonneg (kSqN_nonneg _) _)) v₁ w₁
  apply (memH12_iff_memHsN_one_pSqN _).mpr
  refine ⟨(b f ψ f1 h1).1, ?_⟩
  rw [← mom_squared (neMj j f ψ), he, add, he', he'']
  exact plus (plus (b _ _ f1 hMM).1 (b _ _ d1 hM).1) (plus (b _ _ d1 hM).1 (b _ _ dd h1).1)

/-- Position-space multiplication by a continuous function in one particle coordinate. -/
theorem tagged_position (F : C(UnitAddTorus (Fin 1), ℂ)) (j : Fin N) (ψ : TorusL2 (Fin N × Fin 1)) :
    ∃ v : TorusL2 (Fin N × Fin 1), (⇑v =ᵐ[torusMeasure (Fin N × Fin 1)] fun y => F (proj j y)*ψ y) ∧
      toWf v = neMj j (mFourierCoeff F) (toWf ψ) := by
  let L := F.toLp 2 (torusMeasure (Fin 1)) ℂ
  have mem : MemLp (fun y => F (proj j y) * ψ y) 2 (torusMeasure (Fin N × Fin 1)) := by
    apply (Lp.memLp ψ).of_le_mul (c := ‖F‖) ((F.continuous.comp (continuous_proj j)).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable ψ))
    exact Filter.Eventually.of_forall fun y => (norm_mul _ _).le.trans
      (mul_le_mul_of_nonneg_right (F.norm_coe_le_norm _) (norm_nonneg _))
  refine ⟨mem.toLp _,mem.coeFn_toLp,?_⟩
  have ae := (measurePreserving_proj (D := 1) j).quasiMeasurePreserving.ae_eq_comp
    (ContinuousMap.coeFn_toLp (p := 2) (μ := torusMeasure (Fin 1)) (𝕜 := ℂ) F)
  have eqn := mem.coeFn_toLp.trans (ae.mono fun y hy => congrArg (· * ψ y) hy.symm)
  ext p
  change mFourierCoeff (mem.toLp _) (Function.uncurry p) = _
  refine (mFourierCoeff_congr_ae eqn _).trans ((mFourierCoeff_proj_mul L ψ j (Function.uncurry p)).trans ?_)
  unfold neMj
  apply tsum_congr
  intro q
  rw [show mFourierCoeff L q = mFourierCoeff F q from mFourierCoeff_toLp F q]
  change _ = mFourierCoeff F q * mFourierCoeff ψ (Function.uncurry (Function.update p j (p j-q)))
  rw [← curry_sub_blockMom, Function.uncurry_curry]

/-- A property preserved by each particle multiplier passes to the full phase
product, for every positive particle number. -/
theorem gaugeState_domain (χ : C(UnitAddTorus (Fin 1), ℝ)) (F : C(UnitAddTorus (Fin 1), ℂ))
    (ef : ∀ x, F x = exp ((χ x : ℂ)*I)) (Q : Wf N 1 → Prop)
    (step : ∀ j v, Q v → Q (neMj j (mFourierCoeff F) v)) {ψ : TorusL2 (Fin N × Fin 1)} (hψ : Q (toWf ψ)) :
    Q (toWf (gaugeState χ ψ)) := by
  classical
  have part (s : Finset (Fin N)) : ∃ v : TorusL2 (Fin N × Fin 1), Q (toWf v) ∧
      ⇑v =ᵐ[torusMeasure (Fin N × Fin 1)] fun y => (∏ r ∈ s, F (proj r y))*ψ y := by
    induction s using Finset.induction_on with
    | empty => exact ⟨ψ,hψ,by simp⟩
    | insert r s hr ih =>
      obtain ⟨w,hw,he⟩ := ih
      obtain ⟨v,hv,eqn⟩ := tagged_position F r w
      refine ⟨v,eqn ▸ step r _ hw,?_⟩
      filter_upwards [hv,he] with y h₁ h₂
      rw [h₁,h₂,Finset.prod_insert hr,mul_assoc]
  obtain ⟨v,hv,eqn⟩ := part Finset.univ
  have e : gaugeState χ ψ = v := by
    apply Lp.ext
    filter_upwards [gaugeState_ae χ ψ,eqn] with y h₁ h₂
    rw [h₁,h₂,ofReal_sum,Finset.sum_mul,Complex.exp_sum]
    simp [ef]
  exact e ▸ hv

end QM.ManyBody.Torus.Ring
