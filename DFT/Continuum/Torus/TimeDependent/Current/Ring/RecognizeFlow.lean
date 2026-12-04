/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis, Codex
-/
import DFT.Continuum.Torus.TimeDependent.Current.Ring.RecognizeDrive
import DFT.Continuum.Torus.TimeDependent.Current.Ring.RepresentingDensity
import DFT.Continuum.Torus.TimeDependent.Current.Ring.UniformUniqueness

/-!
# Every representing laboratory evolution obeys the current feedback equations

Density reproduction follows from continuity, and the scalar regularity theorem in
moving coordinates then controls stress. To recognize the potential at any fixed
time, choose coordinates which agree with the laboratory at that instant.
-/

open QM.ManyBody.Torus QM.ManyBody.Torus.Ring

namespace DFT.Continuum.Torus.TimeDependent.Current.Ring

open DFT.Continuum.Torus.TDDFT QM.ManyBody.Torus
open DFT.Continuum.Torus.TDDFT.RingCurrent QM.ManyBody.Torus.Ring
open DFT.Continuum.Torus.TimeDependent.Density

open Complex Set ForMathlib UnitAddTorus

variable {N : ℕ} [NeZero N]

private theorem lab_zero (u : Wf N 1) : labState 0 0 u = u := by
  funext k
  simp [labState,translateState,translationPhase]

private theorem field_zero (f : Fn 1) : translateField 0 f = f := by
  funext k
  simp [translateField,translationPhase]

private theorem lab_exchange {x : Wf N 1} {fermionic : Bool} (hx : IsSymm fermionic x) (b θ : ℝ) :
    IsSymm fermionic (labState b θ x) := by
  intro σ k
  simp only [labState,translateState,Pi.smul_apply,smul_eq_mul,ne_totalMom_comp,hx σ k]
  ring

private theorem translate_potential {T : ℝ} {d : ℝ → ℝ} (cd : ContinuousOn d (Icc 0 T))
    {V : ℝ → Fn 1} (hV : AdmissiblePot V T) :
    AdmissiblePot (fun s => translateField (d s) (V s)) T :=
  ⟨translate_contHs hV.1 cd,fun t ht => ⟨translateField_real _ (hV.2 t ht).1,
    by simp [translateField,(hV.2 t ht).2]⟩⟩

/-- Given the strong laboratory equation and measured current, the scalar
and circulating potentials satisfy the feedback laws on the full interval. -/
theorem Data.recognize_uniform {fermionic : Bool} {ψ₀ : State N} {J n n' n'' : ℝ → Field}
    {T S c B : ℝ} (hd : Data fermionic ψ₀ J n n' n'' T c) (hS : S ∈ Ioc 0 T)
    {Jt : ℝ → Field} (jt : ContHs 1 (fun t => mFourierCoeff (Jt t)) T)
    (dj : HasDerivHs 1 (fun t => mFourierCoeff (J t)) (fun t => mFourierCoeff (Jt t)) T)
    (hB : 0 ≤ B) (reg : ∀ t ∈ Icc 0 T, ∀ b, ((Inputs.mk (mFourierCoeff (n t))
      (mFourierCoeff (J t)) (mFourierCoeff (Jt t))).translate b).Regular c B)
    {w : Fn 1} (hw : VeeAssumption w) {a α : ℝ → ℝ} {V : ℝ → Fn 1} {u p : ℝ → Wf N 1}
    (cα : ContinuousOn α (Icc 0 S)) (da : ∀ t ∈ Icc 0 S, HasDerivWithinAt a (α t) (Icc 0 S) t)
    (pot : AdmissiblePot V S) (dom : ContHsN 2 u S) (dp : HasDerivL2N u p S) (cp : ContL2N p S)
    (eqn : ∀ t ∈ Icc 0 S, ∀ k, I*p t k = hamAct w (V t) (u t) k +
      ((-2*a t*kComp (totalMom k) 0 + N*(a t)^2 : ℝ) : ℂ)*u t k)
    (cur : ∀ t ∈ Icc 0 S, paramagnetic (u t) = mFourierCoeff (J t) + (2*a t) • density (u t))
    (init : density (u 0) = mFourierCoeff (n 0)) (sym : IsSymm fermionic (u 0))
    (norm : normL2SqN (u 0) = 1) (mix : MemH12 (u 0)) :
    UniformCurrentFlow fermionic w
      (fun t => ⟨mFourierCoeff (n t),mFourierCoeff (J t),mFourierCoeff (Jt t)⟩) u a V S := by
  let U t := Inputs.mk (mFourierCoeff (n t)) (mFourierCoeff (J t)) (mFourierCoeff (Jt t))
  have sub : Icc 0 S ⊆ Icc 0 T := Icc_subset_Icc_right hS.2
  have hz := left_mem_Icc.mpr hS.1.le
  have ca : ContinuousOn a (Icc 0 S) := fun t ht => (da t ht).continuousWithinAt
  obtain ⟨d,d0,dd⟩ := zero_initial_primitive hS.1.le (continuousOn_const.mul ca : ContinuousOn (fun t => -2*a t) _)
  obtain ⟨θ,θ0,dθ⟩ := zero_initial_primitive hS.1.le (continuousOn_const.mul (ca.pow 2) :
    ContinuousOn (fun t => (N : ℝ)*(a t)^2) _)
  let v t := labState (-d t) (-θ t) (u t)
  let W t := translateField (d t) (V t)
  have sol : IsSolution w W (v 0) S v := inverse_translation_solution hS.1 ca dd dθ dom dp cp eqn
  have cd : ContinuousOn d (Icc 0 S) := fun t ht => (dd t ht).continuousWithinAt
  have wp : AdmissiblePot W S := translate_potential cd pot
  have start : v 0 = u 0 := by simp only [v,d0,θ0,neg_zero,lab_zero]
  have den := hd.uniform_density hS init (fun k _ ht => uniform_density_deriv hw dd cur wp sol k ht)
  have current t (ht : t ∈ Icc 0 S) := (cur t ht).trans
    (congrArg (fun x => mFourierCoeff (J t) + (2*a t) • x) (den t ht))
  have vden t (ht : t ∈ Icc 0 S) : density (v t) = ((U t).translate (d t)).n := by
    simpa only [v,neg_neg,den t ht,Inputs.translate,U] using (labState_observables (-d t) (-θ t) (u t)).1
  have vre t (ht : t ∈ Icc 0 S) := reg t (sub ht) (d t)
  obtain ⟨hist,_⟩ := hd.moving_histories jt dj hS.2 cα da dd
  let F t := (U t).translate (d t)
  have data : DensityData N fermionic (v 0) (fun t => (F t).n) (fun t => (F t).movingDensityRate (a t))
      (fun t => -dx ((F t).movingCurrentRate (a t) (α t))) S c := by
    rw [start]
    refine ⟨hS.1,sym,dom.1 0 hz,mix,norm,hist,fun t ht => (vre t ht).n_real,?_,?_,?_,
      hd.c_pos,fun t ht => (vre t ht).floor⟩
    · intro t ht
      simpa [F,U,Inputs.translate,translateField,translationPhase,kComp,mFourierCoeff_zero_eq_integral]
        using hd.mass (sub ht)
    · simpa only [F,d0,Inputs.translate_zero,U] using init.symm
    · funext k
      have e := derivative_paramagnetic (dom.1 0 hz) k
      rw [current 0 hz] at e
      simp only [F,d0,Inputs.translate_zero,U,Inputs.movingDensityRate,dx,Pi.neg_apply,Pi.smul_apply,
        Pi.add_apply,Complex.real_smul] at *
      linear_combination -e
  have mixed := data.regularity (by decide) hw S ⟨hS.1,le_rfl⟩ W v wp.1.bdd
    (fun t ht => (wp.2 t ht).1) sol vden
  obtain ⟨M,m⟩ := mixed.bdd
  have stress t (ht : t ∈ Icc 0 S) : MemH12 (u t) ∧ normH12Sq (u t) ≤ M := by
    simpa only [MemH12,normH12Sq,v,lab_norm] using m t ht
  have vf t (ht : t ∈ Icc 0 S) := And.intro (wp.2 t ht).1 (memHs_mono (Nat.zero_le _) (wp.1.1 t ht))
  have exchange t (ht : t ∈ Icc 0 S) : IsSymm fermionic (u t) := by
    have ve := IsSolution.isSymm (by decide) hw vf (start.symm ▸ sym) sol t ht
    intro σ k
    have e := ve σ k
    simp only [v,labState,translateState,Pi.smul_apply,smul_eq_mul,ne_totalMom_comp] at e
    apply mul_left_cancel₀ (Complex.exp_ne_zero _)
    apply mul_left_cancel₀ (Complex.exp_ne_zero _)
    simpa only [translationPhase] using (by linear_combination e :
      exp ((- -θ t : ℝ)*I) * (translationPhase (- -d t) (totalMom k) * u t (k ∘ σ)) =
      exp ((- -θ t : ℝ)*I) * (translationPhase (- -d t) (totalMom k) *
        ((if fermionic then ((Equiv.Perm.sign σ : ℤ) : ℂ) else 1) * u t k)))
  have feedback t (ht : t ∈ Icc 0 S) :
      V t = scalarDrive (U t).n (U t).J (U t).Jt w (a t) (u t) ∧ α t = (U t).rate w (a t) (u t) := by
    let b s := d s-d t
    let γ s := θ s-θ t
    let x s := labState (-b s) (-γ s) (u s)
    let V' s := translateField (b s) (V s)
    have db s (hs : s ∈ Icc 0 S) : HasDerivWithinAt b (-2*a s) (Icc 0 S) s := (dd s hs).sub_const _
    have dγ s (hs : s ∈ Icc 0 S) : HasDerivWithinAt γ ((N : ℝ)*(a s)^2) (Icc 0 S) s :=
      (dθ s hs).sub_const _
    have eqX : IsSolution w V' (x 0) S x := inverse_translation_solution hS.1 ca db dγ dom dp cp eqn
    have px : AdmissiblePot V' S := translate_potential (cd.sub continuousOn_const) pot
    have xs : x t = u t := by simp [x,b,γ,lab_zero]
    have denX : density (x t) = (U t).n := xs ▸ den t ht
    have Vt : V' t = V t := by simp [V',b,field_zero]
    have rb : (U t).Regular c B := (Inputs.translate_zero (U t)) ▸ reg t (sub ht) 0
    apply rb.recognize_drive hd.c_pos hB hw (stress t ht).1 (pot.1.1 t ht) (pot.2 t ht).2
    intro k
    have bal := scalar_current_balance hw (lab_exchange sym _ _)
      (fun s hs => ⟨(px.2 s hs).1,memHs_mono (Nat.zero_le _) (px.1.1 s hs)⟩) eqX k ht (px.1.1 t ht)
    obtain ⟨_,djx⟩ := hd.moving_histories jt dj hS.2 cα da db
    let G s := (U s).translate (b s)
    have val s (hs : s ∈ Icc 0 S) : paramagnetic (x s) k = (G s).J k + (2*a s : ℝ) • (G s).n k := by
      rw [show paramagnetic (x s) = translateField (b s) (paramagnetic (u s)) by
        simpa only [x,neg_neg] using (labState_observables (-b s) (-γ s) (u s)).2,current s hs]
      simp only [G,U,Inputs.translate,translateField,Pi.add_apply,Pi.smul_apply,Complex.real_smul]
      ring
    have force := (uniqueDiffOn_Icc hS.1 t ht).eq_deriv _ ((djx k t ht).congr val (val t ht)) bal
    have atTime : G t = U t := by simp [G,b,Inputs.translate_zero]
    change (G t).movingCurrentRate (a t) (α t) k = _ at force
    rwa [atTime,denX,xs,Vt] at force
  refine ⟨dom,⟨M,stress⟩,pot,exchange,current,fun t ht => (feedback t ht).1,
    fun t ht => (feedback t ht).2 ▸ da t ht,p,dp,?_⟩
  intro t ht
  funext k
  have e := eqn t ht k
  simp only [uniformDrift,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,momentum,rgMul]
  push_cast at *
  linear_combination (norm := (ring_nf; simp [I_sq] <;> ring)) e

end DFT.Continuum.Torus.TimeDependent.Current.Ring
