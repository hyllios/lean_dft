/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis, Codex
-/
import DFT.Continuum.Torus.TimeDependent.Current.Ring.Flow.Circulation

/-!
# Energy of the difference of two uniform drifts

The shared total-momentum term commutes with the shifted field-free
Hamiltonian. A different circulation in the second solution gives a
lower-order term controlled in the form norm H¹.
-/

open QM.ManyBody.Torus QM.ManyBody.Torus.Ring

namespace DFT.Continuum.Torus.TimeDependent.Current.Ring

open DFT.Continuum.Torus.TDDFT QM.ManyBody.Torus
open DFT.Continuum.Torus.TDDFT.RingCurrent QM.ManyBody.Torus.Ring
open DFT.Continuum.Torus.TimeDependent.Density

open Complex ForMathlib
open scoped ComplexConjugate

variable {N : ℕ} [NeZero N]

private theorem one_controls_l2 {x : Wf N 1} (h : MemHsN 1 x) : normL2SqN x ≤ normHsSqN 1 x := by
  exact Summable.tsum_le_tsum (fun k => le_mul_of_one_le_left (sq_nonneg _)
    (by simp [kSqN_nonneg])) (memL2N_of_memHsN h) h

/-- The mixed stress norm controls one ordinary derivative of total momentum. -/
theorem momentum_form_bound {x : Wf N 1} (h : MemH12 x) :
    MemHsN 1 (momentum x) ∧ normHsSqN 1 (momentum x) ≤ normH12Sq x := by
  have wt k : (1+kSqN k^1)*‖momentum x k‖^2 ≤
      (1+kSq (totalMom k)^2)*(1+kSqN k)*‖x k‖^2 := by
    have e : (kComp (totalMom k) 0)^2 = kSq (totalMom k) := by simp [kSq,kComp,mul_pow]
    simp only [momentum,rgMul,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,e,pow_one]
    have le : kSq (totalMom k) ≤ 1+kSq (totalMom k)^2 := by
      nlinarith [sq_nonneg (kSq (totalMom k)-1)]
    have p := mul_le_mul_of_nonneg_left le (add_nonneg zero_le_one (kSqN_nonneg k))
    nlinarith only [mul_le_mul_of_nonneg_right p (sq_nonneg ‖x k‖)]
  have m : MemHsN 1 (momentum x) := Summable.of_nonneg_of_le
    (fun k => mul_nonneg (add_nonneg zero_le_one (pow_nonneg (kSqN_nonneg k) 1)) (sq_nonneg _)) wt h
  exact ⟨m,m.tsum_le_tsum wt h⟩

private theorem kin_form_bound {x z : Wf N 1} (hx : MemHsN 1 x) (hz : MemHsN 1 z) :
    ‖innerN x (kinAct z)‖ ≤ √(normHsSqN 1 x) * √(normHsSqN 1 z) := by
  let g (u : Wf N 1) (k : Fin N → Mom 1) := (√(kSqN k) : ℂ)*u k
  have norm k (u : Wf N 1) : ‖g u k‖^2 = kSqN k * ‖u k‖^2 := by
    simp [g,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (kSqN_nonneg k)]
  have bound u (h : MemHsN 1 u) : MemL2N (g u) ∧ normL2SqN (g u) ≤ normHsSqN 1 u := by
    have le k : ‖g u k‖^2 ≤ (1+kSqN k^1)*‖u k‖^2 := by
      rw [norm,pow_one,add_mul,one_mul]
      linarith [sq_nonneg ‖u k‖]
    have m := Summable.of_nonneg_of_le (fun k => sq_nonneg ‖g u k‖) le h
    exact ⟨m,m.tsum_le_tsum le h⟩
  have form : innerN x (kinAct z) = innerN (g x) (g z) := by
    apply tsum_congr
    intro k
    simp only [g,kinAct,map_mul,Complex.conj_ofReal]
    have e : ((√(kSqN k) : ℝ) : ℂ)^2 = (kSqN k : ℂ) := by
      exact_mod_cast Real.sq_sqrt (kSqN_nonneg k)
    linear_combination -(conj (x k)*z k)*e
  rw [form]
  exact (ne_norm_inner_le (bound x hx).1 (bound z hz).1).trans
    (mul_le_mul (Real.sqrt_le_sqrt (bound x hx).2) (Real.sqrt_le_sqrt (bound z hz).2)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- Complex pairing with the shifted field-free Hamiltonian, on its operator domain. -/
noncomputable def energyPair (w : Fn 1) (K : ℝ) (x z : Wf N 1) : ℂ :=
  innerN x (hamAct w 0 z) + (K : ℂ)*innerN x z

theorem energyPair_bound {w : Fn 1} (hw : VeeAssumption w) (K : ℝ) :
    ∃ C ≥ 0, ∀ {x z : Wf N 1}, MemHsN 1 x → MemHsN 2 z →
      ‖energyPair w K x z‖ ≤ C*√(normHsSqN 1 x)*√(normHsSqN 1 z) := by
  obtain ⟨V,hV,b⟩ := ne_veeAct_bound (N := N) hw
  refine ⟨1+√V+|K|,by positivity,?_⟩
  intro x z hx hz
  have h1 := (ne_memHsN_one hz).1
  have hi := b z h1
  have a := Real.sqrt_le_sqrt (one_controls_l2 hx)
  have d := Real.sqrt_le_sqrt (one_controls_l2 h1)
  have v := Real.sqrt_le_sqrt hi.2
  rw [Real.sqrt_mul hV] at v
  have hI := (ne_norm_inner_le (memL2N_of_memHsN hx) hi.1).trans (mul_le_mul a v (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _))
  have hL := (ne_norm_inner_le (memL2N_of_memHsN hx) hz.memL2N).trans (mul_le_mul a d
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [energyPair,ne_ham0_eq,ne_inner_add_right (ne_summable_inner (memL2N_of_memHsN hx) (ne_kinAct_bound hz).1)
    (ne_summable_inner (memL2N_of_memHsN hx) hi.1)]
  have la := norm_add_le (innerN x (kinAct z)) (innerN x (veeAct w z))
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  linarith only [la,kin_form_bound hx h1,hI,mul_le_mul_of_nonneg_left hL (abs_nonneg K)]

theorem energyPair_self_real {w : Fn 1} (hw : VeeAssumption w) (K : ℝ) {z : Wf N 1} (hz : MemHsN 2 z) :
    (energyPair w K z z).im = 0 := by
  have he := ne_ham0_sym hw hz hz
  rw [ne_inner_conj (hamAct w 0 z) z] at he
  have e := congrArg Complex.im he
  simp only [conj_im] at e
  simp only [energyPair,add_im,ne_inner_self,← ofReal_mul,ofReal_im,add_zero]
  linarith

theorem energyPair_momentum_real {w : Fn 1} (hw : VeeAssumption w) (K : ℝ) {z : Wf N 1}
    (hz : MemHsN 2 z) : (energyPair w K (momentum z) z).im = 0 := by
  have eqn := rg_inner_rgMul (fun k : Mom 1 => kComp k 0) z z
  change innerN (momentum z) z = innerN z (momentum z) at eqn
  rw [ne_inner_conj z (momentum z)] at eqn
  have h := congrArg Complex.im eqn
  simp only [conj_im] at h
  simp [energyPair,momentum_internal_cancellation hw hz,Complex.mul_im,
    show (innerN (momentum z) z).im = 0 by linarith]

/-- The extra part of the state time derivative in the uniform vector field. -/
noncomputable def uniformDrift (a : ℝ) (x : Wf N 1) : Wf N 1 :=
  ((2*a : ℝ) * I) • momentum x - (((N : ℂ)*(a : ℂ)^2)*I) • x

theorem energyPair_sub {w : Fn 1} (hw : VeeAssumption w) (K : ℝ) {x y z : Wf N 1}
    (hx : MemL2N x) (hy : MemL2N y) (hz : MemHsN 2 z) :
    energyPair w K (x-y) z = energyPair w K x z - energyPair w K y z := by
  have hm := (ne_ham0_bound (N := N) hw).choose_spec.2 z hz |>.1
  simp only [energyPair,ne_inner_sub_left (ne_summable_inner hx hm) (ne_summable_inner hy hm),
    ne_inner_sub_left (ne_summable_inner hx hz.memL2N) (ne_summable_inner hy hz.memL2N)]
  ring

private theorem energyPair_smul (w : Fn 1) (K : ℝ) (c : ℂ) (x z : Wf N 1) :
    energyPair w K (c • x) z = conj c * energyPair w K x z := by
  simp only [energyPair,ne_inner_smul_left]
  ring

theorem uniformDrift_mem (a : ℝ) {x : Wf N 1} (hx : MemHsN 2 x) : MemL2N (uniformDrift a x) :=
  (rg_memL2N_csmul _ (momentum_bound (ne_memHsN_one hx).1).1).sub (rg_memL2N_csmul _ hx.memL2N)

private theorem drift_pair {w : Fn 1} (hw : VeeAssumption w) (K a : ℝ) {x z : Wf N 1}
    (hx : MemHsN 2 x) (hz : MemHsN 2 z) :
    (energyPair w K (uniformDrift a x) z).re =
      2*a*(energyPair w K (momentum x) z).im - N*a^2*(energyPair w K x z).im := by
  rw [uniformDrift,energyPair_sub hw K (rg_memL2N_csmul _ (momentum_bound (ne_memHsN_one hx).1).1)
    (rg_memL2N_csmul _ hx.memL2N) hz,energyPair_smul,energyPair_smul]
  simp [Complex.mul_re,Complex.mul_im,← Complex.ofReal_pow]
  ring

/-- The common drift contributes zero. The remaining difference is bounded
by the joint error in circulation and H¹ state. -/
theorem drift_comparison_energy {w : Fn 1} (hw : VeeAssumption w) (K : ℝ) {M : ℝ} (hM : 0 ≤ M) :
    ∃ C ≥ 0, ∀ {ψ φ : Wf N 1} {a b e : ℝ}, MemHsN 2 ψ → MemHsN 2 φ → MemH12 φ →
      normH12Sq φ ≤ M → |a+b| ≤ M → (a-b)^2 ≤ e → normHsSqN 1 (ψ-φ) ≤ e →
      2*(energyPair w K (uniformDrift a ψ - uniformDrift b φ) (ψ-φ)).re ≤ C*e := by
  obtain ⟨L,hL,bound⟩ := energyPair_bound (N := N) hw K
  refine ⟨2*(2+N*M)*L*√M,by positivity,?_⟩
  intro ψ φ a b e hψ hφ hφm bm ab de ze
  let z := ψ-φ
  have hz : MemHsN 2 z := ne_memHsN_sub hψ hφ
  have mp := momentum_form_bound hφm
  have φ1 := ne_memHsN_one_of_H12 hφm
  have me := momentum_bound (ne_memHsN_one hψ).1
  have mf := momentum_bound (ne_memHsN_one hφ).1
  have pz : momentum z = momentum ψ - momentum φ := rgMul_sub _ _ _
  have hz0 := energyPair_self_real hw K hz
  have hp0 := energyPair_momentum_real hw K hz
  rw [show z = ψ-φ from rfl] at hz0
  change (energyPair w K (ψ-φ) z).im = 0 at hz0
  rw [pz] at hp0
  rw [energyPair_sub hw K hψ.memL2N hφ.memL2N hz,Complex.sub_im,sub_eq_zero] at hz0
  rw [energyPair_sub hw K me.1 mf.1 hz,Complex.sub_im,sub_eq_zero] at hp0
  change 2*(energyPair w K (uniformDrift a ψ - uniformDrift b φ) z).re ≤ _
  rw [energyPair_sub hw K (uniformDrift_mem _ hψ) (uniformDrift_mem _ hφ) hz,Complex.sub_re,
    drift_pair hw K a hψ hz,drift_pair hw K b hφ hz,hz0,hp0]
  let P := (energyPair w K (momentum φ) z).im
  let U := (energyPair w K φ z).im
  have term {x : Wf N 1} (hx : MemHsN 1 x) (xm : normHsSqN 1 x ≤ M) :
      |(energyPair w K x z).im| ≤ L*√M*√e :=
    (Complex.abs_im_le_norm _).trans ((bound hx hz).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt xm) hL) (Real.sqrt_le_sqrt ze)
      (Real.sqrt_nonneg _) (mul_nonneg hL (Real.sqrt_nonneg M))))
  have pb := term mp.1 (mp.2.trans bm)
  have ub := term φ1.1 (φ1.2.trans bm)
  have se : 0 ≤ e := (sq_nonneg _).trans de
  have ad : |a-b| ≤ √e := by
    simpa only [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt de
  have cauchy (v : ℝ) (h : |v| ≤ L*√M*√e) : |(a-b)*v| ≤ L*√M*e := by
    rw [abs_mul]
    have q := mul_le_mul ad h (abs_nonneg _) (Real.sqrt_nonneg e)
    calc
      _ ≤ √e*(L*√M*√e) := q
      _ = _ := by linear_combination (L*√M)*(Real.sq_sqrt se)
  have up := cauchy U ub
  have pp := cauchy P pb
  have uu := mul_le_mul ab up (abs_nonneg _) hM
  have negU : -((a+b)*((a-b)*U)) ≤ M*(L*√M*e) := (neg_le_abs _).trans (by simpa only [abs_mul] using uu)
  have posP := (le_abs_self _).trans pp
  change 2*((2*a*P - N*a^2*U) - (2*b*P-N*b^2*U)) ≤ _
  nlinarith only [posP,mul_le_mul_of_nonneg_left negU (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]

end DFT.Continuum.Torus.TimeDependent.Current.Ring
