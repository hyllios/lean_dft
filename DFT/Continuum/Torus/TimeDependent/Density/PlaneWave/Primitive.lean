/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.PlaneWave.AmbientCurve

/-!
# The primitive equation from actual plane-wave Schrödinger approximants

Fourier coordinates commute with the time integral. At each fixed momentum the
projection eventually acts as the identity. The uniform state and field bounds
dominate that coefficient of every projected Hamiltonian on the common interval.
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Complex Set Filter MeasureTheory Topology
open scoped lp
variable {N D : ℕ} [NeZero N]
local notation3 "X" => ℓ²(Fin N → Mom D, ℂ)

private noncomputable def coordinate (S : Finset (Fin N → Mom D)) (p : Fin N → Mom D) : NxE S →L[ℝ] ℂ :=
  if h : p ∈ S then PiLp.proj (𝕜 := ℝ) 2 (fun _ : S => ℂ) ⟨p,h⟩ else 0

omit [NeZero N] in
private theorem coordinate_eq (S : Finset (Fin N → Mom D)) (p : Fin N → Mom D) (x : NxE S) :
    coordinate S p x = nxExt S x p := by by_cases hp : p ∈ S <;> simp [coordinate,nxExt,hp]

set_option maxHeartbeats 1000000 in -- Coercions between finite restrictions and ambient ℓ².
/-- A cofinal sequence of finite orbital Galerkin ODEs gives a genuine primitive
equation in ambient L², even before the limit's strong H² continuity is known. -/
theorem planeWave_primitive (hD : D ≤ 3) {v : Fn D} (hv : VeeAssumption v) {T B : ℝ} (hT : 0 ≤ T)
    (S : ℕ → Finset (Fin N → Mom D)) (hS : ∀ p, ∀ᶠ n in atTop, p ∈ S n)
    (ψ : (n : ℕ) → ℝ → NxE (S n)) (w : ℕ → ℝ → Fn D) (W : ℝ → Fn D) (x : ℝ → Wf N D)
    (hd : ∀ n, ∀ t ∈ Icc 0 T, HasDerivWithinAt (ψ n) (nxLin v (S n) (w n t) (ψ n t)) (Icc 0 T) t)
    (hcd : ∀ n, ContinuousOn (fun t => nxLin v (S n) (w n t) (ψ n t)) (Icc 0 T))
    (hb : ∀ n, ∀ t ∈ Icc 0 T, normHsSqN 2 (nxExt (S n) (ψ n t)) ≤ B ∧ MemL2 (w n t) ∧ normL2Sq (w n t) ≤ B)
    (hw : ∀ t ∈ Icc 0 T, MemL2 (W t)) (hx : ∀ t ∈ Icc 0 T, MemHsN 2 (x t) ∧ NxH11 (x t) ∧ normHsSqN 2 (x t) ≤ B)
    (hwn : ∀ t ∈ Icc 0 T, Tendsto (fun n => normL2Sq (w n t-W t)) atTop (𝓝 0))
    (hxn : ∀ t ∈ Icc 0 T, Tendsto (fun n => normH11Sq (nxExt (S n) (ψ n t)-x t)) atTop (𝓝 0))
    (hcw : ∀ t ∈ Icc 0 T, Tendsto (fun s => normL2Sq (W s-W t)) (𝓝[Icc 0 T] t) (𝓝 0))
    (hcx : ∀ t ∈ Icc 0 T, Tendsto (fun s => normH11Sq (x s-x t)) (𝓝[Icc 0 T] t) (𝓝 0)) :
    ∃ z H F : ℝ → X, (∀ t ∈ Icc 0 T, ⇑(z t) = x t ∧ ⇑(H t) = hamAct v 0 (x t) ∧
      ⇑(F t) = potAct (W t) (x t)) ∧ ContinuousOn z (Icc 0 T) ∧ ContinuousOn F (Icc 0 T) ∧
      IntervalIntegrable H volume 0 T ∧ ∀ t ∈ Icc 0 T, z t = z 0 - I • ∫ s in (0 : ℝ)..t, H s + F s := by
  obtain ⟨z,H,F,spec,hz,hF,hH⟩ := planeWave_ambient_curves hD hv hT W x hw hx hcw hcx
  refine ⟨z,H,F,spec,hz,hF,hH,fun t ht => ?_⟩
  let A n s := nxExt (S n) (ψ n s)
  let G n s := nxLin v (S n) (w n s) (ψ n s)
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl,hT⟩
  have hsub : Icc (0 : ℝ) t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
  have hs n s := nx_supp_ext (ψ n s)
  have hL n s (hu : s ∈ Icc 0 T) : normL2SqN (A n s) ≤ B :=
    (ne_normL2SqN_le_H2 ((hs n s).memHsN 2)).trans (hb n s hu).1
  have conv s (hu : s ∈ Icc 0 T) := planeWave_l2_of_h11 (fun n => A n s) (x s)
    (Eventually.of_forall fun n => (hs n s).summable _) (hx s hu).2.1 (hxn s hu)
  have hc n : ContinuousOn (ψ n) (Icc 0 T) := fun s hu => (hd n s hu).continuousWithinAt
  have hiG n : IntervalIntegrable (G n) volume 0 t := ((hcd n).mono hsub).intervalIntegrable_of_Icc ht.1
  have finite n : (∫ s in (0 : ℝ)..t, G n s) = ψ n t - ψ n 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 ((hc n).mono hsub)
      (fun s hu => (hd n s (hsub (Ioo_subset_Icc_self hu))).hasDerivAt (Icc_mem_nhds hu.1 (hu.2.trans_le ht.2))) (hiG n)
  apply lp.ext
  funext p
  let g n s := nxExt (S n) (G n s) p
  let h s := -I * hamAct v (W s) (x s) p
  have gg n s : g n s = nxProj (S n) (-I • hamAct v (w n s) (A n s)) p := congrFun (nxExt_res ..) p
  have fin n : (∫ s in (0 : ℝ)..t, g n s) = A n t p - A n 0 p := by
    have e := ((coordinate (S n) p).intervalIntegral_comp_comm (hiG n)).trans (congrArg (coordinate (S n) p) (finite n))
    simpa only [map_sub,coordinate_eq,g,A] using e
  have hgc n : ContinuousOn (g n) (Icc 0 T) := by
    simpa only [g,← coordinate_eq,G,Function.comp_def] using (coordinate (S n) p).continuous.comp_continuousOn (hcd n)
  let M := (nxKS ({p} : Finset (Fin N → Mom D)) + N*√B + N*N*√(normL2Sq v)) * √B
  have hM : 0 ≤ M := by dsimp only [M]; positivity [nx_KS_nonneg ({p} : Finset (Fin N → Mom D))]
  have bound n s (hu : s ∈ Icc 0 T) : ‖g n s‖ ≤ M := by
    by_cases hp : p ∈ S n
    · simp only [gg,nxProj,hp,ite_true,Pi.smul_apply,smul_eq_mul,norm_mul,norm_neg,Complex.norm_I,one_mul]
      apply (nx_norm_coeff_hamAct_le (S := {p}) hv.summable_sq (hb n s hu).2.1 (hs n s).memL2N (Finset.mem_singleton_self p)).trans
      dsimp only [M]
      change (_ + _ * √(normL2Sq (w n s)) + _ * √(normL2Sq v)) * √(normL2SqN (A n s)) ≤ _
      gcongr
      · positivity [nx_KS_nonneg ({p} : Finset (Fin N → Mom D))]
      · exact (hb n s hu).2.2
      · exact hL n s hu
    · simpa only [gg,nxProj,hp,ite_false,norm_zero] using hM
  have lim s (hu : s ∈ Icc 0 T) : Tendsto (fun n => g n s) atTop (𝓝 (h s)) := by
    have l := planeWave_hamiltonian_mode_limit (B := B) hv (fun n => w n s) (fun n => A n s) (W s) (x s) p (hw s hu)
      (hx s hu).1.memL2N (Eventually.of_forall fun n => ⟨(hb n s hu).2.1,(hs n s).memL2N,hL n s hu⟩)
      (hwn s hu) (conv s hu)
    refine (l.const_mul (-I)).congr' ?_
    filter_upwards [hS p] with n hn
    rw [gg,nxProj,ite_eq_left hn]
    rfl
  have integral : Tendsto (fun n => ∫ s in (0 : ℝ)..t, g n s) atTop (𝓝 (∫ s in (0 : ℝ)..t, h s)) := by
    simp only [intervalIntegral.integral_of_le ht.1]
    have sub : Ioc (0 : ℝ) t ⊆ Icc 0 T := Ioc_subset_Icc_self.trans hsub
    apply tendsto_integral_of_dominated_convergence (fun _ => M)
    · exact fun n => ((hgc n).mono sub).aestronglyMeasurable measurableSet_Ioc
    · exact integrableOn_const (measure_Ioc_lt_top.ne)
    · exact fun n => (ae_restrict_mem measurableSet_Ioc).mono fun s hu => bound n s (sub hu)
    · exact (ae_restrict_mem measurableSet_Ioc).mono fun s hu => lim s (sub hu)
  have lm s (hu : s ∈ Icc 0 T) : Tendsto (fun n => A n s p) atTop (𝓝 (x s p)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => Real.le_sqrt_of_sq_le (nx_norm_coeff_le (A n s - x s)
      (MemL2N.sub (hs n s).memL2N (hx s hu).1.memL2N) p)) (by simpa using (conv s hu).sqrt)
  have step : (∫ s in (0 : ℝ)..t, h s) = x t p - x 0 p := tendsto_nhds_unique integral (((lm t ht).sub (lm 0 h0)).congr fun n => (fin n).symm)
  let ev := lp.evalCLM ℂ (fun _ : Fin N → Mom D => ℂ) 2 p
  have hsum : IntervalIntegrable (fun s => H s + F s) volume 0 t := (hH.add (hF.intervalIntegrable_of_Icc hT)).mono_set (by rw [uIcc_of_le ht.1,uIcc_of_le hT]; exact hsub)
  have hval : (∫ s in (0 : ℝ)..t, h s) = -I * ev (∫ s in (0 : ℝ)..t, H s + F s) := by
    rw [← ev.intervalIntegral_comp_comm hsum, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s hu
    have hh := (uIcc_subset_Icc h0 ht) hu
    have zeroP : potAct (0 : Fn D) (x s) = 0 := by funext q; simp [potAct]
    simp only [h, map_add]
    change _ = -I * (H s p + F s p)
    rw [congrFun (spec s hh).2.1 p, congrFun (spec s hh).2.2 p]
    simp only [hamAct,zeroP,add_zero,Pi.add_apply]
    ring
  let v₀ : X := ∫ s in (0 : ℝ)..t, H s + F s
  have he : -(I * ev v₀) = x t p - x 0 p := (neg_mul I (ev v₀)).symm.trans (hval.symm.trans step)
  have he' := (sub_eq_iff_eq_add.mp he.symm)
  have eqn : z t p = z 0 p - I * ev v₀ := by
    rw [congrFun (spec t ht).1 p,congrFun (spec 0 h0).1 p,he',sub_eq_add_neg,add_comm]
  exact eqn

end DFT.Continuum.Torus.TimeDependent.Density
