/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis, Codex
-/
import DFT.Continuum.Torus.TDDFT.RingInitialGauge
import DFT.Continuum.Torus.TDDFT.RingGaugeSobolev
import DFT.Continuum.Torus.TDDFT.RingLaboratory

/-!
# Laboratory evolution from the prescribed physical initial state

The initial vector potential is recovered from the measured current. Its
nonconstant part is removed by a periodic spatial phase. This constructs the
initial state for the uniform-vector evolution in the required Sobolev domain.
-/

namespace DFT.Continuum.Torus.TDDFT.RingCurrent

open Complex ForMathlib UnitAddTorus MeasureTheory Filter Set

variable {N : ℕ} [NeZero N]

/-- A real Fourier field agrees everywhere with its continuous real representative. -/
theorem coe_realProfile {f : Fn 1} (s : Summable f) (r : IsReal f) (x : UnitAddTorus (Fin 1)) :
    ((realProfile f s x : ℝ) : ℂ) = contOfCoeff f s x := by
  let F := contOfCoeff f s
  have hm := summable_sq_of_summable s
  have real := (isReal_iff_ae f hm).mp r
  rw [fnToL2_eq_toLp f s hm] at real
  have h : (fun x => (F x).im) =ᵐ[torusMeasure (Fin 1)] fun _ => 0 := by
    filter_upwards [real, ContinuousMap.coeFn_toLp (p := 2) (μ := torusMeasure (Fin 1)) (𝕜 := ℂ) F]
      with y hy he
    rw [← he]; exact hy
  have he := congrFun (Measure.eq_of_ae_eq h (continuous_im.comp F.continuous) continuous_const) x
  exact Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr he)

/-- The real profile of a negated Fourier field is the negative of its real profile. -/
theorem realProfile_neg {f : Fn 1} (s : Summable f) :
    realProfile (-f) s.neg = -realProfile f s := by
  ext x
  simp [realProfile,contOfCoeff_apply,neg_mul,tsum_neg]

/-- A real H² phase preserves the many-body H² domain. -/
theorem gaugeState_h2 {f : Fn 1} (s : Summable f) (r : IsReal f) (hf : MemHs 2 f)
    {ψ : State N} (hψ : MemHsN 2 (toWf ψ)) : MemHsN 2 (toWf (gaugeState (realProfile f s) ψ)) := by
  let F := spatialExponential f s
  have e x : F x = exp (((realProfile f s x : ℝ) : ℂ)*I) := by
    change exp (I * contOfCoeff f s x) = _
    rw [coe_realProfile s r, mul_comm]
  apply gaugeState_domain _ F e (MemHsN 2) _ hψ
  intro j v hv
  exact ((tagged_multiplier_bound (N := N) 2 (by decide)).choose_spec.2 j _ v (exponential_dx hf).2 hv).1

/-- The stronger initial H³ phase also preserves the mixed H¹₂ domain. -/
theorem gaugeState_mixed {f : Fn 1} (s : Summable f) (r : IsReal f) (hf : MemHs 3 f)
    {ψ : State N} (hψ : MemH12 (toWf ψ)) : MemH12 (toWf (gaugeState (realProfile f s) ψ)) := by
  let F := spatialExponential f s
  have e x : F x = exp (((realProfile f s x : ℝ) : ℂ)*I) := by
    change exp (I * contOfCoeff f s x) = _
    rw [coe_realProfile s r, mul_comm]
  exact gaugeState_domain _ F e MemH12 (fun j _ hv => tagged_multiplier_mixed j (exponential_H3 hf) hv) hψ

/-- Starting with the given physical state, obtain a strong uniform-vector-gauge
solution that reproduces the entire prescribed laboratory current; the scalar
potential and circulation reconstruct an admissible temporal vector potential. -/
theorem Data.uniform_solution {fermionic : Bool} {ψ₀ : State N} {J n n' n'' : ℝ → Field}
    {T c : ℝ} (hd : Data fermionic ψ₀ J n n' n'' T c) {w : UnitAddTorus (Fin 1) → ℂ}
    (hw : PosVee w) :
    ∃ A₀ : Field, ∃ h₀ : MemHs 2 (mFourierCoeff A₀), HasCurrent ψ₀ A₀ (J 0) ∧
    ∃ τ ∈ Ioc 0 T, ∃ ψ : ℝ → Wf N 1, ∃ a : ℝ → ℝ, ∃ V χ : ℝ → Fn 1, ∃ A : ℝ → Field,
      ψ 0 = toWf (gaugeState (initialPhase (mFourierCoeff A₀) h₀) ψ₀) ∧
      a 0 = (mFourierCoeff A₀ 0).re ∧ AdmissiblePot V τ ∧ ContHs 2 χ τ ∧ HasDerivHs 2 χ V τ ∧
      (∀ t ∈ Icc 0 τ, IsReal (χ t)) ∧ χ 0 = primitive (mFourierCoeff A₀) ∧
      Admissible A τ ∧ A 0 = A₀ ∧ InClass ψ τ ∧ ContH12 ψ τ ∧
      ∀ t ∈ Icc 0 τ, mFourierCoeff (A t) = a t • uniformMode + dx (χ t) ∧
        IsSymm fermionic (ψ t) ∧ normL2SqN (ψ t) = 1 ∧ density (ψ t) = mFourierCoeff (n t) ∧
        paramagnetic (ψ t) - (2*a t) • density (ψ t) = mFourierCoeff (J t) ∧
        ∀ k, HasDerivWithinAt (fun s => ψ s k) (-I * (hamAct (mFourierCoeff w) (V t) (ψ t) k +
          ((-2*a t*kComp (totalMom k) 0 + N*(a t)^2 : ℝ) : ℂ) * ψ t k)) (Icc 0 τ) t := by
  obtain ⟨A₀,h₀,r,cur,unit,sym,_,dens,jp⟩ := hd.initial_uniform_current
  let f := mFourierCoeff A₀
  let g := primitive f
  let χ₀ := initialPhase f h₀
  let φ := gaugeState χ₀ ψ₀
  have h3 := (primitive_bound h₀).1
  have s := (summable_norm_H1 (memHs_mono (by decide : 1 ≤ 3) h3)).of_norm
  have phase : χ₀ = realProfile (-g) s.neg := (realProfile_neg s).symm
  have real := (primitive_real r).neg
  have hψ := (memHsN_iff_memWs 2 (toWf ψ₀) (memL2N_toWf ψ₀)).mpr (by rw [wfToL2_toWf']; exact hd.mem_H2)
  have hψm := (memH12Pos_iff (toWf ψ₀) (memL2N_toWf ψ₀)).mp (by rw [wfToL2_toWf']; exact hd.mem_H12)
  have h2 : MemHsN 2 (toWf φ) := by
    dsimp only [φ]; rw [phase]; exact gaugeState_h2 s.neg real (memHs_mono (by decide) h3.neg) hψ
  have hm : MemH12 (toWf φ) := by
    dsimp only [φ]; rw [phase]; exact gaugeState_mixed s.neg real h3.neg hψm
  have hl : Memℓp (toWf φ) 2 := by
    rw [memℓp_gen_iff (by norm_num)]; simpa [MemL2N] using memL2N_toWf φ
  let x : exchangeSector N 1 fermionic := ⟨⟨toWf φ,hl⟩,sym⟩
  have norm : ‖x‖ = 1 := by
    have e := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) x.val
    have eqn : ‖x‖^2 = normL2SqN (toWf φ) := by simpa [normL2SqN,x] using e
    rw [normL2SqN_toWf,show ‖φ‖ = 1 from unit, one_pow] at eqn
    nlinarith [norm_nonneg x]
  obtain ⟨τ,hτ,ψ,a,V,χ,A,init,ia,pot,cχ,dχ,rχ,iχ,adm,iA,cls,mix,obs⟩ :=
    hd.laboratory_solution (posVee_veeAssumption hw) h₀ r x hm h2 norm dens jp
  exact ⟨A₀,h₀,cur,τ,hτ,ψ,a,V,χ,A,init,ia,pot,cχ,dχ,rχ,iχ,adm,
    eq_of_mFourierCoeff_eq (congrFun iA),cls,mix,obs⟩

end DFT.Continuum.Torus.TDDFT.RingCurrent
