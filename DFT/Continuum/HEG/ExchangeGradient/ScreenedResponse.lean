/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
module

public import QM.ManyBody.YukawaExpansion
public import QM.ManyBody.YukawaInsertion
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import DFT.Continuum.HEG.ExchangeGradient.Yukawa

/-!
# Static screened exchange kernel at fixed density

## Main results

* `screenedExchangeKernel_quadratic_remainder` gives the explicit quadratic coefficient
  with a fourth-order bound at fixed screening.
* `tendsto_screenedExchangeKernel_weakScreening` takes the ordered limits of the physical
  difference quotient and gives the normalized coefficient `7 / 81`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Real Metric Filter QM.ManyBody
open scoped ENNReal Topology

namespace DFT.Continuum.HEG.ExchangeGradient

/-- Spin-unpolarized exchange kernel in units with unit Fermi momentum. -/
def screenedExchangeKernel (a : ℝ) (Q : Space 3) : ℝ :=
  -2*π*((∫ p : Space 3 × Space 3, fermiOccupationQuotient Q p.1 *
    fermiOccupationQuotient Q p.2 * yukawaWeight a (p.1-p.2)) +
    deriv (fun l => ∫ k, yukawaBubbleIntegrand a l Q k) 0)/(∫ k, fermiOccupationQuotient Q k)^2

private theorem reflected (f : ℝ → ℝ) :
    (∫ w in (-1:ℝ)..1, f (-w)) = ∫ w in (-1:ℝ)..1, f w := by
  have H := intervalIntegral.integral_comp_mul_left
    (a := (-1:ℝ)) (b := 1) f (c := -1) (by norm_num)
  simpa only [neg_one_mul, neg_neg, neg_one_smul, inv_neg, inv_one,
    intervalIntegral.integral_symm (-1:ℝ) 1, neg_neg] using H

private def vertex (a q : ℝ) :=
  ∫ t in (0:ℝ)..1, ∫ s in (0:ℝ)..1, π^2/2 * ∫ w in (-1:ℝ)..1,
    (log (a^2+(q*(t-s)*w+(fermiShellRadius q t+fermiShellRadius q s))^2) -
     log (a^2+(q*(t-s)*w+(fermiShellRadius q t-fermiShellRadius q s))^2))

private def insertion (a q : ℝ) :=
  π*∫ t in (0:ℝ)..1, fermiShellRadius q t * ∫ w in (-1:ℝ)..1, ∫ u in (0:ℝ)..1,
    yukawaFockSlope a (max (1+2*q*(fermiShellRadius q t*w+(t-1/2)*q)*(u+t-1)) 0)

private def mass (q : ℝ) := 2*π*∫ t in (0:ℝ)..1, fermiShellRadius q t

private theorem eq_radial {a : ℝ} (ha : 0 < a) {Q : Space 3} (hQ : Q ≠ 0)
    (hq : ‖Q‖ ≤ 1 / 8) : screenedExchangeKernel a Q =
      -2*π*(vertex a ‖Q‖-insertion a ‖Q‖)/(mass ‖Q‖)^2 := by
  let q := ‖Q‖
  have hq0 : 0 ≤ q := norm_nonneg _
  have hq1 : ‖Q‖ < 2 := by linarith
  unfold screenedExchangeKernel
  rw [yukawaVertex_add_insertion_eq ha hQ hq1, integral_fermiOccupationQuotient_eq hQ hq1]
  congr 2
  congr 1
  · unfold vertex
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t _
    apply setIntegral_congr_fun measurableSet_Ioc
    intro s _
    dsimp only
    rw [yukawaShell_eq_average (R := fermiShellRadius ‖Q‖ t) (S := fermiShellRadius ‖Q‖ s)
      ha (sqrt_nonneg _) (sqrt_nonneg _)]
    by_cases h : 0 ≤ t-s
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg (lt_of_not_ge h)]
      congr 1
      rw [← reflected (fun w : ℝ => log (a^2+(‖Q‖*(t-s)*w+
        (fermiShellRadius ‖Q‖ t+fermiShellRadius ‖Q‖ s))^2) -
        log (a^2+(‖Q‖*(t-s)*w+(fermiShellRadius ‖Q‖ t-fermiShellRadius ‖Q‖ s))^2))]
      simp only [mul_neg,neg_mul]
  · unfold insertion
    congr 1
    rw [intervalIntegral.integral_of_le zero_le_one]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    let R := fermiShellRadius q t
    let c := (t-1/2)*q
    have hR : 0 ≤ R := sqrt_nonneg _
    have hR1 : R ≤ 1 := by
      apply Real.sqrt_le_one.mpr
      exact sub_le_self _ (mul_nonneg (mul_nonneg ht.1.le (sub_nonneg.mpr ht.2)) (sq_nonneg _))
    let g (z : ℝ) := ∫ u in (0:ℝ)..1, yukawaFockSlope a (1+2*q*z*(u+t-1))
    change (∫ z in Ioo (c-R) (c+R), g z) = _
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith)]
    have hs := intervalIntegral.smul_integral_comp_mul_add g (a := (-1:ℝ)) (b := 1) R c
    simp only [mul_neg_one,mul_one,smul_eq_mul] at hs
    rw [show -R+c = c-R by ring, add_comm R c] at hs
    rw [← hs]
    congr 1
    apply intervalIntegral.integral_congr
    intro w hw
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le (by norm_num)] at hw hu
    dsimp only [g]
    have hz : |R*w+c| ≤ 2 := by
      calc
        _ ≤ |R*w|+|c| := abs_add_le _ _
        _ ≤ 1*1+1*1 := by
          dsimp [c]; rw [abs_mul,abs_mul,abs_of_nonneg hR,abs_of_nonneg hq0]
          gcongr
          · exact abs_le.mpr hw
          · exact abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
          · change ‖Q‖ ≤ 1; linarith
        _ = _ := by norm_num
    have hb : |u+t-1| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1,hu.1],by linarith [ht.2,hu.2]⟩
    have hd : |2*q*(R*w+c)*(u+t-1)| ≤ 1 := by
      rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg hq0,abs_of_pos (by norm_num : (0:ℝ)<2)]
      calc
        _ ≤ 2*(1/8:ℝ)*2*1 := by gcongr
        _ ≤ _ := by norm_num
    exact (congrArg (yukawaFockSlope a) (max_eq_left (by linarith [(abs_le.mp hd).1]))).symm

private theorem smoothIntegralAt {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → ℝ → ℝ} {x : X} {b c : ℝ}
    (hf : ∀ t ∈ uIcc b c, ContDiffAt ℝ 4 f.uncurry (x, t)) :
    ContDiffAt ℝ 4 (fun z => ∫ t in b..c, f z t) x := by
  let U := {p | ContDiffAt ℝ 4 f.uncurry p}
  have ho : IsOpen U := isOpen_iff_mem_nhds.mpr fun _ hp =>
    (show ContDiffAt ℝ 4 _ _ from hp).eventually (by decide)
  have sub : ({x} : Set X) ×ˢ uIcc b c ⊆ U := by
    rintro ⟨z,t⟩ ⟨hz,ht⟩
    obtain rfl : z = x := hz
    exact hf t ht
  obtain ⟨V,W,hV,_,hx,hW,hVW⟩ := generalized_tube_lemma isCompact_singleton isCompact_uIcc ho sub
  have h : ContDiffOn ℝ 4 f.uncurry (V ×ˢ uIcc b c) := fun p hp =>
    (show ContDiffAt ℝ 4 _ _ from hVW ⟨hp.1,hW hp.2⟩).contDiffWithinAt
  exact (h.parametric_intervalIntegral hV).contDiffAt (hV.mem_nhds (hx (by simp)))

private theorem slopeSmooth {a : ℝ} (ha : 0 < a) :
    ContDiffAt ℝ 4 (fun E => yukawaFockSlope a (max E 0)) 1 := by
  let G (E : ℝ) := π * (-1/(sqrt E)^2 + (1+a^2+(sqrt E)^2)/(4*(sqrt E)^3) *
    log ((a^2+(sqrt E+1)^2)/(a^2+(sqrt E-1)^2)))
  have hG : ContDiffAt ℝ 4 G 1 := by
    unfold G
    have hp (v : ℝ) : a^2+v^2 ≠ 0 := by positivity
    fun_prop (disch := first | exact div_ne_zero (hp _) (hp _) | exact hp _ | norm_num)
  apply hG.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds (by norm_num : (0:ℝ)<1)] with E hE
  simpa only [G,Real.sq_sqrt hE.le,max_eq_left hE.le] using
    yukawaFockSlope_sq_eq ha (Real.sqrt_pos.mpr hE)

private theorem radial_smooth {a : ℝ} (ha : 0 < a) :
    ContDiffAt ℝ 4 (fun q => -2*π*(vertex a q-insertion a q)/(mass q)^2) 0 := by
  have hv : ContDiffAt ℝ 4 (vertex a) 0 := by
    unfold vertex
    apply smoothIntegralAt
    intro t _
    apply smoothIntegralAt
    intro s _
    apply contDiffAt_const.mul
    apply smoothIntegralAt
    intro w _
    dsimp [Function.uncurry,fermiShellRadius]
    fun_prop (disch := (norm_num <;> positivity))
  have hi : ContDiffAt ℝ 4 (insertion a) 0 := by
    unfold insertion
    apply contDiffAt_const.mul
    apply smoothIntegralAt
    intro t _
    apply ContDiffAt.mul
    · dsimp [Function.uncurry,fermiShellRadius]
      fun_prop (disch := norm_num)
    apply smoothIntegralAt
    intro w _
    apply smoothIntegralAt
    intro u _
    apply (slopeSmooth ha).comp_of_eq
    · dsimp [Function.uncurry,fermiShellRadius]
      fun_prop (disch := norm_num)
    · exact mapsTo_univ _ _
    · norm_num
  have hm : ContDiffAt ℝ 4 mass 0 := by
    unfold mass
    apply contDiffAt_const.mul
    apply smoothIntegralAt
    intro t _
    change ContDiffAt ℝ 4 (fun p : ℝ × ℝ => sqrt (1-p.2*(1-p.2)*p.1^2)) (0,t)
    fun_prop (disch := norm_num)
  exact (contDiffAt_const.mul (hv.sub hi)).div (hm.pow 2)
    (by simp [mass,fermiShellRadius,pi_ne_zero])

private def radial (a q : ℝ) := -2*π*(vertex a q-insertion a q)/(mass q)^2

private theorem radial_even (a q : ℝ) : radial a (-q) = radial a q := by
  have hr (t : ℝ) : fermiShellRadius (-q) t = fermiShellRadius q t := by simp [fermiShellRadius]
  have hv : vertex a (-q) = vertex a q := by
    unfold vertex
    simp_rw [hr]
    apply intervalIntegral.integral_congr
    intro t _
    apply intervalIntegral.integral_congr
    intro s _
    dsimp only
    congr 1
    rw [← reflected (fun w : ℝ => log (a^2+(q*(t-s)*w+
      (fermiShellRadius q t+fermiShellRadius q s))^2) -
      log (a^2+(q*(t-s)*w+(fermiShellRadius q t-fermiShellRadius q s))^2))]
    simp
  have hi : insertion a (-q) = insertion a q := by
    unfold insertion
    simp_rw [hr]
    congr 1
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    congr 1
    rw [← reflected (fun w : ℝ => ∫ u in (0:ℝ)..1, yukawaFockSlope a
      (max (1+2*q*(fermiShellRadius q t*w+(t-1/2)*q)*(u+t-1)) 0))]
    apply intervalIntegral.integral_congr
    intro w _
    apply intervalIntegral.integral_congr
    intro u _
    dsimp only
    congr 2
    ring
  simp [radial,hv,hi,mass,hr]

private theorem radial_taylor {a : ℝ} (ha : 0 < a) :
    ∃ C > 0, ∃ d ∈ Ioo (0:ℝ) (1/8), ∀ q ∈ Icc 0 d,
      |radial a q-radial a 0-(iteratedDeriv 2 (radial a) 0/2)*q^2| ≤ C*q^4 := by
  let f := radial a
  have h : ContDiffAt ℝ 4 f 0 := radial_smooth ha
  obtain ⟨l,r,⟨hl,hr⟩,sub⟩ := (h.eventually (by decide)).exists_Ioo_subset
  let d := min (r/2) (1/16)
  have hd : 0 < d := lt_min (by linarith) (by norm_num)
  have hd' : d < r := (min_le_left _ _).trans_lt (by linarith)
  have h0 : (0:ℝ) ∈ Icc 0 d := ⟨le_rfl,hd.le⟩
  have hf : ContDiffOn ℝ (3+1) f (Icc 0 d) := fun x hx =>
    (sub ⟨hl.trans_le hx.1,hx.2.trans_lt hd'⟩).contDiffWithinAt
  obtain ⟨C,hC⟩ := exists_taylor_mean_remainder_bound (n := 3) hf
  have even : (fun x => f (-x)) = f := funext (radial_even a)
  have odd (n : ℕ) (hn : Odd n) : iteratedDeriv n f 0 = 0 := by
    have H := iteratedDeriv_comp_neg n f 0
    rw [even,hn.neg_one_pow,neg_zero,neg_one_smul] at H
    linarith
  have hw (n : ℕ) (hn : n ≤ 4) := iteratedDerivWithin_eq_iteratedDeriv
    (uniqueDiffOn_Icc hd) (h.of_le (Nat.cast_le.mpr hn)) h0
  refine ⟨max C 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),d,
    ⟨hd,(min_le_right _ _).trans_lt (by norm_num)⟩,?_⟩
  intro q hq
  have H := hC q hq
  rw [show (3:ℕ) = 2+1 by rfl,taylorWithinEval_succ,taylorWithinEval_succ,
    taylorWithinEval_succ,taylor_within_zero_eval] at H
  norm_num [hw, odd 1 (by decide),odd 3 (by decide),Real.norm_eq_abs,smul_eq_mul] at H
  change |f q-f 0-iteratedDeriv 2 f 0/2*q^2| ≤ _
  calc
    _ = |f q-(f 0+1/2*q^2*iteratedDeriv 2 f 0)| := by congr 1; ring
    _ ≤ C*q^4 := H
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

/-- Value, first derivative, and second derivative of a scalar function at a point. -/
private structure Jet (f : ℝ → ℝ) (x v d e : ℝ) : Prop where
  value : f x = v
  first : HasDerivAt f d x
  second : HasDerivAt (deriv f) e x
  near : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y

private theorem jet_of {f g : ℝ → ℝ} {x v d e : ℝ} (hv : f x = v) (hd : g x = d)
    (h : ∀ᶠ y in 𝓝 x, HasDerivAt f (g y) y) (h' : HasDerivAt g e x) : Jet f x v d e :=
  ⟨hv,hd ▸ h.self_of_nhds,h'.congr_of_eventuallyEq (h.mono fun _ hy => hy.deriv),
    h.mono fun _ hy => hy.differentiableAt⟩

private theorem jet_const (c x : ℝ) : Jet (fun _ => c) x c 0 0 :=
  jet_of rfl rfl (Eventually.of_forall (hasDerivAt_const · c)) (hasDerivAt_const _ _)

private theorem jet_id (x : ℝ) : Jet (fun y => y) x x 1 0 :=
  jet_of rfl rfl (Eventually.of_forall hasDerivAt_id) (hasDerivAt_const _ _)

private theorem Jet.add {f g : ℝ → ℝ} {x v d e w b c : ℝ}
    (h : Jet f x v d e) (j : Jet g x w b c) :
    Jet (fun y => f y+g y) x (v+w) (d+b) (e+c) := by
  apply jet_of (by rw [h.value,j.value]) (g := fun y => deriv f y + deriv g y)
    (by rw [h.first.deriv,j.first.deriv]) _ (h.second.add j.second)
  filter_upwards [h.near,j.near] with y hf hg using hf.hasDerivAt.add hg.hasDerivAt

private theorem Jet.neg {f : ℝ → ℝ} {x v d e : ℝ} (h : Jet f x v d e) :
    Jet (fun y => -f y) x (-v) (-d) (-e) := by
  apply jet_of (by rw [h.value]) (g := fun y => -(deriv f y))
    (by rw [h.first.deriv]) _ h.second.neg
  filter_upwards [h.near] with y hf using hf.hasDerivAt.neg

private theorem Jet.mul {f g : ℝ → ℝ} {x v d e w b c : ℝ}
    (h : Jet f x v d e) (j : Jet g x w b c) :
    Jet (fun y => f y*g y) x (v*w) (d*w+v*b) (e*w+2*d*b+v*c) := by
  apply jet_of (by rw [h.value,j.value]) (g := fun y => deriv f y*g y + f y*deriv g y)
    (by rw [h.first.deriv,j.first.deriv,h.value,j.value])
  · filter_upwards [h.near,j.near] with y hf hg using hf.hasDerivAt.mul hg.hasDerivAt
  convert (h.second.mul j.first).add (h.first.mul j.second) using 1
  rw [h.value,j.value,h.first.deriv,j.first.deriv]; ring

private theorem Jet.comp {f g : ℝ → ℝ} {x v d e w b c : ℝ}
    (j : Jet g v w b c) (h : Jet f x v d e) :
    Jet (fun y => g (f y)) x w (b*d) (c*d^2+b*e) := by
  have H := h.first.continuousAt.tendsto
  rw [h.value] at H
  apply jet_of (by rw [h.value,j.value]) (g := fun y => deriv g (f y)*deriv f y)
    (by rw [h.value,h.first.deriv,j.first.deriv])
  · filter_upwards [h.near,H.eventually j.near] with y hy hz
    exact hz.hasDerivAt.comp y hy.hasDerivAt
  have K := j.second
  rw [← h.value] at K
  convert (K.comp x h.first).mul h.second using 1
  · rfl
  simp only [Function.comp_apply,h.value,h.first.deriv,j.first.deriv]; ring

private theorem jet_log {x : ℝ} (hx : x ≠ 0) : Jet log x (log x) x⁻¹ (-(x^2)⁻¹) := by
  apply jet_of rfl (g := fun y : ℝ => y⁻¹) rfl
  · filter_upwards [eventually_ne_nhds hx] with y hy using Real.hasDerivAt_log hy
  simpa using hasDerivAt_inv hx

private theorem jet_inv {x : ℝ} (hx : x ≠ 0) : Jet (fun y : ℝ => y⁻¹) x x⁻¹ (-(x^2)⁻¹)
    (2/x^3) := by
  apply jet_of rfl (g := fun y : ℝ => -(y^2)⁻¹) rfl
  · filter_upwards [eventually_ne_nhds hx] with y hy using hasDerivAt_inv hy
  convert ((hasDerivAt_pow 2 x).inv (pow_ne_zero _ hx)).neg using 1
  field_simp; ring

private theorem jet_sqrt_one : Jet sqrt 1 1 (1/2) (-1/4) := by
  apply jet_of Real.sqrt_one (g := fun y => 1/(2*sqrt y)) (by norm_num)
  · filter_upwards [eventually_ne_nhds one_ne_zero] with y hy using Real.hasDerivAt_sqrt hy
  convert (hasDerivAt_const (1:ℝ) (1:ℝ)).div
    ((Real.hasDerivAt_sqrt one_ne_zero).const_mul 2) (by norm_num) using 1
  norm_num

private theorem diffTube {f : ℝ → ℝ → ℝ} {x b c : ℝ} {n : ℕ}
    (hf : ∀ t ∈ uIcc b c, ContDiffAt ℝ n f.uncurry (x, t)) :
    ∀ᶠ y in 𝓝 x, ∀ t ∈ uIcc b c, ContDiffAt ℝ n f.uncurry (y,t) := by
  let U := {p | ContDiffAt ℝ n f.uncurry p}
  have ho : IsOpen U := isOpen_iff_mem_nhds.mpr fun _ hp =>
    (show ContDiffAt ℝ n _ _ from hp).eventually (by simp)
  have sub : ({x} : Set ℝ) ×ˢ uIcc b c ⊆ U := by
    rintro ⟨z,t⟩ ⟨hz,ht⟩
    obtain rfl : z = x := hz
    exact hf t ht
  obtain ⟨V,W,hV,_,hx,hW,hVW⟩ := generalized_tube_lemma isCompact_singleton isCompact_uIcc ho sub
  filter_upwards [hV.mem_nhds (hx (by simp))] with z hz
  exact fun t ht => hVW ⟨hz,hW ht⟩

private theorem partialSmooth {f : ℝ → ℝ → ℝ} {x t : ℝ} {n : ℕ}
    (h : ContDiffAt ℝ (n + 1) f.uncurry (x, t)) :
    ContDiffAt ℝ n (fun p : ℝ × ℝ => fderiv ℝ (fun y => f y p.2) p.1) (x, t) := by
  apply ContDiffAt.fderiv (f := fun p : ℝ × ℝ => fun y => f y p.2) (g := Prod.fst)
    _ contDiffAt_fst (m := (n : WithTop ℕ∞)) (by rfl)
  have hh : ContDiffAt ℝ (n + 1) (fun z : (ℝ × ℝ) × ℝ => (z.2,z.1.2)) ((x, t),x) := by fun_prop
  exact h.comp ((x, t),x) (f := fun z : (ℝ × ℝ) × ℝ => (z.2,z.1.2)) hh

private theorem derivIntegral {f : ℝ → ℝ → ℝ} {x b c : ℝ}
    (hf : ∀ t ∈ uIcc b c, ContDiffAt ℝ 1 f.uncurry (x, t)) :
    HasDerivAt (fun y => ∫ t in b..c, f y t)
      (∫ t in b..c, deriv (fun z => f z t) x) x := by
  have H := diffTube (n := 1) hf
  let U := {y | ∀ t ∈ uIcc b c, ContDiffAt ℝ 1 f.uncurry (y,t)}
  have hU : U ∈ 𝓝 x := H
  have h := (intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
    (a := b) (b := c) (f := f) hU
    (fun p hp => (hp.1 p.2 hp.2).contDiffWithinAt)).hasDerivAt
  have hi : ContinuousOn (fun t => fderiv ℝ (fun z => f z t) x) (uIcc b c) := by
    intro t ht
    exact ((partialSmooth (n := 0) (hf t ht)).continuousAt.comp
      (f := fun t => (x, t)) (by fun_prop)).continuousWithinAt
  simpa only [ContinuousLinearMap.intervalIntegral_apply hi.intervalIntegrable,deriv] using h

private theorem jetIntegral {f : ℝ → ℝ → ℝ} {v d e : ℝ → ℝ} {x b c : ℝ}
    (hf : ∀ t ∈ uIcc b c, ContDiffAt ℝ 2 f.uncurry (x, t))
    (hj : ∀ t ∈ uIcc b c, Jet (fun y => f y t) x (v t) (d t) (e t)) :
    Jet (fun y => ∫ t in b..c, f y t) x
      (∫ t in b..c, v t) (∫ t in b..c, d t) (∫ t in b..c, e t) := by
  let g (y t : ℝ) := deriv (fun z => f z t) y
  have hg (t : ℝ) (ht : t ∈ uIcc b c) : ContDiffAt ℝ 1 g.uncurry (x, t) :=
    (partialSmooth (n := 1) (hf t ht)).clm_apply contDiffAt_const
  have he := derivIntegral hg
  have hi : (∫ t in b..c, deriv (fun y => g y t) x) = ∫ t in b..c, e t :=
    intervalIntegral.integral_congr fun t ht => (hj t ht).second.deriv
  rw [hi] at he
  apply jet_of (f := fun y => ∫ t in b..c, f y t) (x := x)
    (intervalIntegral.integral_congr fun t ht => (hj t ht).value)
    (g := fun y => ∫ t in b..c, g y t)
    (intervalIntegral.integral_congr fun t ht => (hj t ht).first.deriv) _ he
  filter_upwards [diffTube (n := 2) hf] with y hy
  exact derivIntegral fun t ht => (hy t ht).of_le (by decide)

private theorem Jet.sub {f g : ℝ → ℝ} {x v d e w b c : ℝ}
    (h : Jet f x v d e) (j : Jet g x w b c) :
    Jet (fun y => f y-g y) x (v-w) (d-b) (e-c) := by
  simpa only [sub_eq_add_neg] using h.add j.neg

private theorem Jet.square {f : ℝ → ℝ} {x v d e : ℝ} (h : Jet f x v d e) :
    Jet (fun y => f y^2) x (v^2) (d*v+v*d) (e*v+2*d*d+v*e) := by
  simpa only [pow_two] using h.mul h

private theorem Jet.adjust {f : ℝ → ℝ} {x v d e v' d' e' : ℝ} (h : Jet f x v d e)
    (hv : v = v') (hd : d = d') (he : e = e') : Jet f x v' d' e' := hv ▸ hd ▸ he ▸ h

private theorem radiusJet (t : ℝ) :
    Jet (fun q => fermiShellRadius q t) 0 1 0 (-(t*(1-t))) := by
  have H := (jet_const 1 0).sub ((jet_const (t*(1-t)) 0).mul (jet_id 0).square)
  norm_num at H
  exact ((jet_sqrt_one.comp H).adjust rfl (by ring) (by ring))

private def moment (b c : ℝ) (f : ℝ → ℝ) :=
  f 0*(c-b)+(f 1-f (-1))/2*(c^2-b^2)/2+
    ((f 1+f (-1))/2-f 0)*(c^3-b^3)/3

private def quadratic (f : ℝ → ℝ) :=
  ∀ t : ℝ, f t = f 0 + (f 1-f (-1))/2*t + ((f 1+f (-1))/2-f 0)*t^2

private theorem integralMoment {f : ℝ → ℝ} (h : quadratic f) (b c : ℝ) :
    (∫ t in b..c, f t) = moment b c f := by
  let A := f 0
  let B := (f 1-f (-1))/2
  let C := (f 1+f (-1))/2-f 0
  have H (t : ℝ) : HasDerivAt (fun y => A*y+B*(y^2/2)+C*(y^3/3)) (f t) t := by
    convert (((hasDerivAt_id t).const_mul A).add
      (((hasDerivAt_pow 2 t).div_const 2).const_mul B)).add
        (((hasDerivAt_pow 3 t).div_const 3).const_mul C) using 1
    · rfl
    rw [h t]; dsimp [A,B,C]; ring
  have hf : Continuous f := by
    rw [show f = (fun t => A+B*t+C*t^2) from funext h]
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => H t) (hf.intervalIntegrable _ _)]
  dsimp [A,B,C,moment]; ring

private theorem jetMoment {f : ℝ → ℝ → ℝ} {v d e : ℝ → ℝ} {x b c : ℝ}
    (hf : ∀ t ∈ uIcc b c, ContDiffAt ℝ 2 f.uncurry (x, t))
    (hj : ∀ t : ℝ, Jet (fun y => f y t) x (v t) (d t) (e t))
    (hv : quadratic v) (hd : quadratic d) (he : quadratic e) :
    Jet (fun y => ∫ t in b..c, f y t) x (moment b c v) (moment b c d) (moment b c e) :=
  (jetIntegral hf (fun t _ => hj t)).adjust (integralMoment hv _ _) (integralMoment hd _ _)
    (integralMoment he _ _)

private theorem kernelLogJet {a : ℝ} (ha : 0 < a) (x : ℝ) :
    Jet (fun y => log (a^2+y^2)) x (log (a^2+x^2)) (2*x/(a^2+x^2))
      (2*(a^2-x^2)/(a^2+x^2)^2) := by
  have hn : a^2+x^2 ≠ 0 := by positivity
  apply ((jet_log hn).comp ((jet_const (a^2) x).add (jet_id x).square)).adjust rfl
  all_goals field_simp; ring

private theorem vertexJet {a : ℝ} (ha : 0 < a) :
    Jet (vertex a) 0 (π^2*(log (a^2+4)-log (a^2))) 0
      (π^2*((2*(a^2-4)/(a^2+4)^2-2/a^2)/18-4/(a^2+4)/3)) := by
  let L := log (a^2+4)-log (a^2)
  let P := 4/(a^2+4)
  let D := 2*(a^2-4)/(a^2+4)^2-2/a^2
  let W (q t s w : ℝ) :=
    log (a^2+(q*(t-s)*w+(fermiShellRadius q t+fermiShellRadius q s))^2) -
    log (a^2+(q*(t-s)*w+(fermiShellRadius q t-fermiShellRadius q s))^2)
  have J (t s w : ℝ) : Jet (fun q => W q t s w) 0 L (P*(t-s)*w)
      (D*((t-s)*w)^2-P*(t*(1-t)+s*(1-s))) := by
    have B := ((jet_id 0).mul (jet_const (t-s) 0)).mul (jet_const w 0)
    have U := B.add ((radiusJet t).add (radiusJet s))
    have V := B.add ((radiusJet t).sub (radiusJet s))
    norm_num at U V
    apply (((kernelLogJet ha 2).comp U).sub ((kernelLogJet ha 0).comp V)).adjust
    all_goals dsimp [L,P,D]
    all_goals norm_num
    all_goals field_simp [ha.ne']
    ring
  have K (t s : ℝ) : Jet (fun q => π^2/2*∫ w in (-1:ℝ)..1, W q t s w) 0
      (π^2*L) 0 (π^2*(D*(t-s)^2/3-P*(t*(1-t)+s*(1-s)))) := by
    have H := jetMoment (b := (-1:ℝ)) (c := 1) (f := fun q w => W q t s w)
      (by intro w _; dsimp [Function.uncurry,W,fermiShellRadius]
          fun_prop (disch := norm_num <;> positivity))
      (J t s) (by intro y; ring) (by intro y; ring) (by intro y; ring)
    apply ((jet_const (π^2/2) 0).mul H).adjust <;> dsimp [moment] <;> ring
  have T (t : ℝ) : Jet (fun q => ∫ s in (0:ℝ)..1, π^2/2*∫ w in (-1:ℝ)..1, W q t s w)
      0 (π^2*L) 0 (π^2*(D*(t^2-t+1/3)/3-P*(t*(1-t)+1/6))) := by
    have H := jetMoment (b := 0) (c := 1)
      (f := fun q s => π^2/2*∫ w in (-1:ℝ)..1, W q t s w)
      (by
        intro s _
        apply contDiffAt_const.mul
        apply (smoothIntegralAt _).of_le (show (2 : WithTop ℕ∞) ≤ 4 by decide)
        intro w _
        dsimp [Function.uncurry,W,fermiShellRadius]
        fun_prop (disch := norm_num <;> positivity))
      (K t) (by intro y; ring) (by intro y; ring) (by intro y; ring)
    apply H.adjust <;> dsimp [moment] <;> ring
  have H := jetMoment (b := 0) (c := 1) (f := fun q t =>
      ∫ s in (0:ℝ)..1, π^2/2*∫ w in (-1:ℝ)..1, W q t s w)
    (by
      intro t _
      apply (smoothIntegralAt _).of_le (show (2 : WithTop ℕ∞) ≤ 4 by decide)
      intro s _
      apply contDiffAt_const.mul
      apply smoothIntegralAt
      intro w _
      dsimp [Function.uncurry,W,fermiShellRadius]
      fun_prop (disch := norm_num <;> positivity))
    T (by intro y; ring) (by intro y; ring) (by intro y; ring)
  apply H.adjust <;> dsimp [moment,L,D,P] <;> ring

private theorem insertionJet {a A B C : ℝ} (ha : 0 < a)
    (hA : Jet (fun E => yukawaFockSlope a (max E 0)) 1 A B C) :
    Jet (insertion a) 0 (2*π*A) 0 (π*(-A/3+2*B/3+4*C/9)) := by
  let G (q t w u : ℝ) := yukawaFockSlope a
    (max (1+2*q*(fermiShellRadius q t*w+(t-1/2)*q)*(u+t-1)) 0)
  have J (t w u : ℝ) : Jet (fun q => G q t w u) 0 A (2*B*w*(u+t-1))
      (4*C*w^2*(u+t-1)^2+4*B*(t-1/2)*(u+t-1)) := by
    have Z := ((radiusJet t).mul (jet_const w 0)).add ((jet_const (t-1/2) 0).mul (jet_id 0))
    have E := (jet_const 1 0).add ((((jet_const 2 0).mul (jet_id 0)).mul Z).mul
      (jet_const (u+t-1) 0))
    norm_num at E
    apply (hA.comp E).adjust <;> ring
  have K (t w : ℝ) : Jet (fun q => ∫ u in (0:ℝ)..1, G q t w u) 0 A (2*B*w*(t-1/2))
      (4*C*w^2*(t^2-t+1/3)+4*B*(t-1/2)^2) := by
    have H := jetMoment (b := 0) (c := 1) (f := fun q u => G q t w u)
      (by
        intro u _
        apply ((slopeSmooth ha).of_le (show (2 : WithTop ℕ∞) ≤ 4 by decide)).comp_of_eq
        · dsimp [Function.uncurry,G,fermiShellRadius]; fun_prop (disch := norm_num)
        · exact mapsTo_univ _ _
        · norm_num)
      (J t w) (by intro y; ring) (by intro y; ring) (by intro y; ring)
    apply H.adjust <;> dsimp [moment] <;> ring
  have T (t : ℝ) : Jet (fun q => fermiShellRadius q t *
      ∫ w in (-1:ℝ)..1, ∫ u in (0:ℝ)..1, G q t w u) 0 (2*A) 0
      (-2*A*t*(1-t)+8*C/3*(t^2-t+1/3)+8*B*(t-1/2)^2) := by
    have H := jetMoment (b := -1) (c := 1) (f := fun q w => ∫ u in (0:ℝ)..1, G q t w u)
      (by
        intro w _
        apply (smoothIntegralAt _).of_le (show (2 : WithTop ℕ∞) ≤ 4 by decide)
        intro u _
        apply (slopeSmooth ha).comp_of_eq
        · dsimp [Function.uncurry,G,fermiShellRadius]; fun_prop (disch := norm_num)
        · exact mapsTo_univ _ _
        · norm_num)
      (K t) (by intro y; ring) (by intro y; ring) (by intro y; ring)
    apply ((radiusJet t).mul H).adjust <;> dsimp [moment] <;> ring
  have H := jetMoment (b := 0) (c := 1) (f := fun q t => fermiShellRadius q t *
      ∫ w in (-1:ℝ)..1, ∫ u in (0:ℝ)..1, G q t w u)
    (by
      intro t _
      apply ContDiffAt.mul
      · change ContDiffAt ℝ 2 (fun p : ℝ × ℝ => sqrt (1-p.2*(1-p.2)*p.1^2)) (0,t)
        fun_prop (disch := norm_num)
      apply (smoothIntegralAt _).of_le (show (2 : WithTop ℕ∞) ≤ 4 by decide)
      intro w _
      apply smoothIntegralAt
      intro u _
      apply (slopeSmooth ha).comp_of_eq
      · dsimp [Function.uncurry,G,fermiShellRadius]; fun_prop (disch := norm_num)
      · exact mapsTo_univ _ _
      · norm_num)
    T (by intro y; ring) (by intro y; ring) (by intro y; ring)
  apply ((jet_const π 0).mul H).adjust <;> dsimp [moment] <;> ring

private theorem massJet : Jet mass 0 (2*π) 0 (-π/3) := by
  have H := jetMoment (b := 0) (c := 1) (f := fermiShellRadius)
    (by intro t _; change ContDiffAt ℝ 2 (fun p : ℝ × ℝ => sqrt (1-p.2*(1-p.2)*p.1^2)) (0,t)
        fun_prop (disch := norm_num))
    radiusJet (by intro y; ring) (by intro y; ring) (by intro y; ring)
  apply ((jet_const (2*π) 0).mul H).adjust <;> dsimp [moment] <;> ring

private def logRatio (a : ℝ) := log (a^2+4)-log (a^2)
private def angularCurvature (a : ℝ) := 2*(a^2-4)/(a^2+4)^2-2/a^2

private def slopeValue (a : ℝ) := π*(-1+(a^2+2)/4*logRatio a)
private def slopeFirst (a : ℝ) :=
  π*(1-(3*a^2+4)/8*logRatio a+(a^2+2)/4*(2/(a^2+4)))
private def slopeSecond (a : ℝ) :=
  π*(-2+(15*a^2+18)/16*logRatio a-(3*a^2+4)/4*(2/(a^2+4))+
    (a^2+2)/16*(angularCurvature a-4/(a^2+4)))

private theorem slopeJet {a : ℝ} (ha : 0 < a) : Jet (fun E => yukawaFockSlope a (max E 0))
    1 (slopeValue a) (slopeFirst a) (slopeSecond a) := by
  let F (r : ℝ) := log (a^2+(r+1)^2)-log (a^2+(r-1)^2)
  have J : Jet F 1 (logRatio a) (4/(a^2+4)) (angularCurvature a) := by
    have U := (jet_id 1).add (jet_const 1 1)
    have V := (jet_id 1).sub (jet_const 1 1)
    norm_num at U V
    apply (((kernelLogJet ha 2).comp U).sub ((kernelLogJet ha 0).comp V)).adjust
    all_goals try dsimp [logRatio,angularCurvature]
    all_goals norm_num
    field_simp [ha.ne']
  let b (E : ℝ) := ((1+a^2+E)*(1/4))*((sqrt E)⁻¹*(sqrt E)⁻¹*(sqrt E)⁻¹)
  have jb : Jet b 1 ((a^2+2)/4) (-(3*a^2+4)/8) ((15*a^2+18)/16) := by
    have R := (jet_inv one_ne_zero).comp jet_sqrt_one
    apply ((((jet_const (1+a^2) 1).add (jet_id 1)).mul (jet_const (1/4) 1)).mul
      ((R.mul R).mul R)).adjust <;> norm_num <;> ring
  let g (E : ℝ) := π*(-E⁻¹+b E*F (sqrt E))
  have jg : Jet g 1 (slopeValue a) (slopeFirst a) (slopeSecond a) := by
    apply ((jet_const π 1).mul ((jet_inv one_ne_zero).neg.add (jb.mul
      (J.comp jet_sqrt_one)))).adjust
    all_goals dsimp [slopeValue,slopeFirst,slopeSecond]
    all_goals norm_num
    all_goals ring
  have he : (fun E => yukawaFockSlope a (max E 0)) =ᶠ[𝓝 1] g := by
    filter_upwards [lt_mem_nhds (by norm_num : (0:ℝ)<1)] with E hE
    have hr := Real.sqrt_pos.mpr hE
    have H := yukawaFockSlope_sq_eq ha hr
    rw [Real.sq_sqrt hE.le,log_div (by positivity) (by positivity)] at H
    rw [max_eq_left hE.le,H]
    dsimp [g,b,F]
    ring
  exact ⟨he.self_of_nhds.trans jg.value,jg.first.congr_of_eventuallyEq he,
    jg.second.congr_of_eventuallyEq he.deriv,jg.near.mp
      (he.eventuallyEq_nhds.mono fun _ hy hd => hd.congr_of_eventuallyEq hy)⟩

private theorem radial_second {a : ℝ} (ha : 0 < a) :
    iteratedDeriv 2 (radial a) 0 / 2 = -(9*π/8)*yukawaCoefficient a := by
  have jm := massJet.square
  have hn : (2*π)^2 ≠ 0 := by positivity
  have K := ((jet_const (-2*π) 0).mul ((vertexJet ha).sub (insertionJet ha (slopeJet ha)))).mul
    ((jet_inv hn).comp jm)
  have hd := K.second.deriv
  have hfun : radial a = (fun q => (-2*π*(vertex a q-insertion a q))*((mass q)^2)⁻¹) :=
    funext fun _ => div_eq_mul_inv _ _
  rw [hfun,show (2:ℕ) = 1+1 by rfl,iteratedDeriv_succ,iteratedDeriv_one,hd]
  have hx : a^2 ≠ 0 := pow_ne_zero _ ha.ne'
  have hb : a^2+4 ≠ 0 := by positivity
  have hl : logRatio a = log (1+4/a^2) := by
    unfold logRatio
    rw [← log_div hb hx,show (a^2+4)/a^2 = 1+4/a^2 by field_simp]
  change _ = -(9*π/8)*yukawaCoefficient a
  unfold slopeValue slopeFirst slopeSecond angularCurvature yukawaCoefficient
  rw [show log (a^2+4)-log (a^2) = logRatio a by rfl,hl,add_comm 4 (a^2)]
  field_simp [hx,hb,pi_ne_zero]
  ring

private theorem radial_limit {a : ℝ} (ha : 0 < a) :
    Tendsto (fun q => -2*π*(vertex a q-insertion a q)/(mass q)^2) (𝓝 0)
      (𝓝 (-π*(1-a^2/4*log (1+4/a^2)))) := by
  have hM : mass 0 = 2*π := by simp [mass,fermiShellRadius]
  have hV : vertex a 0 = π^2*(log (a^2+4)-log (a^2)) := by
    simp [vertex,fermiShellRadius,intervalIntegral.integral_const]
    ring_nf
  have hI : insertion a 0 = 2*π*yukawaFockSlope a 1 := by
    simp [insertion,fermiShellRadius]
    ring
  have hA := yukawaFockSlope_sq_eq ha (r := 1) zero_lt_one
  norm_num at hA
  have h := (radial_smooth ha).continuousAt
  have hlog : (a^2+4)/a^2 = 1+4/a^2 := by field_simp
  have hs : log (a^2+4)-log (a^2) = log (1+4/a^2) := by
    rw [← log_div (by positivity) (by positivity), hlog]
  convert h.tendsto using 2
  rw [hV,hI,hM,hA,hs,hlog]
  field_simp
  ring

/-- The normalized fixed-density kernel has quadratic coefficient
`-(9π/8) μ(a)` and a direction-independent fourth-order remainder at fixed screening. -/
theorem screenedExchangeKernel_quadratic_remainder {a : ℝ} (ha : 0 < a) :
    ∃ C > 0, ∃ d ∈ Ioo (0:ℝ) 2, ∀ Q : Space 3, Q ≠ 0 → ‖Q‖ < d →
      |screenedExchangeKernel a Q - (-π*(1-a^2/4*log (1+4/a^2))) +
        9*π/8*yukawaCoefficient a*‖Q‖^2| ≤ C*‖Q‖^4 := by
  obtain ⟨C,hC,d,hd,H⟩ := radial_taylor ha
  have h0 : radial a 0 = -π*(1-a^2/4*log (1+4/a^2)) :=
    tendsto_nhds_unique (radial_smooth ha).continuousAt.tendsto (radial_limit ha)
  refine ⟨C,hC,d,⟨hd.1,by linarith [hd.2]⟩,?_⟩
  intro Q hQ hq
  have h := H _ ⟨norm_nonneg Q,hq.le⟩
  rw [h0,radial_second ha] at h
  rw [eq_radial ha hQ (hq.trans hd.2).le]
  simpa only [radial,neg_mul,sub_neg_eq_add] using h

/-- Long-wavelength limit of the normalized exchange kernel at fixed screening. -/
theorem tendsto_screenedExchangeKernel {a : ℝ} (ha : 0 < a) :
    Tendsto (screenedExchangeKernel a) (𝓝[≠] (0 : Space 3))
      (𝓝 (-π*(1-a^2/4*log (1+4/a^2)))) := by
  have hn : Tendsto (fun Q : Space 3 => ‖Q‖) (𝓝[≠] 0) (𝓝 0) := by
    simpa using continuous_norm.continuousWithinAt (x := (0 : Space 3))
      (s := ({0} : Set (Space 3))ᶜ) |>.tendsto
  apply ((radial_limit ha).comp hn).congr'
  filter_upwards [self_mem_nhdsWithin,hn.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/8))]
    with Q hQ hq
  exact (eq_radial ha hQ hq.le).symm

/-- The physical kernel difference quotient extracts the quadratic coefficient. -/
theorem tendsto_screenedExchangeKernel_quotient {a : ℝ} (ha : 0 < a) :
    Tendsto (fun Q : Space 3 => (screenedExchangeKernel a Q -
      (-π*(1-a^2/4*log (1+4/a^2))))/‖Q‖^2) (𝓝[≠] 0) (𝓝 (-(9*π/8)*yukawaCoefficient a)) := by
  obtain ⟨C,_,d,hd,H⟩ := screenedExchangeKernel_quadratic_remainder ha
  have hn : Tendsto (fun Q : Space 3 => ‖Q‖) (𝓝[≠] 0) (𝓝 0) := by
    simpa using continuous_norm.continuousWithinAt (x := (0 : Space 3))
      (s := ({0} : Set (Space 3))ᶜ) |>.tendsto
  rw [← tendsto_sub_nhds_zero_iff]
  apply squeeze_zero_norm' (a := fun Q : Space 3 => C*‖Q‖^2)
  · filter_upwards [self_mem_nhdsWithin,hn.eventually (gt_mem_nhds hd.1)] with Q hQ hq
    have hpos : 0 < ‖Q‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hQ)
    have he (v b : ℝ) : v/‖Q‖^2-(-b) = (v+b*‖Q‖^2)/‖Q‖^2 := by
      field_simp [norm_ne_zero_iff.mpr (show Q ≠ 0 from hQ)]
      ring
    change |(screenedExchangeKernel a Q - _)/‖Q‖^2 - (-(9*π/8)*yukawaCoefficient a)| ≤ _
    rw [neg_mul (9*π/8) (yukawaCoefficient a),he,abs_div,abs_of_pos hpos,div_le_iff₀ hpos]
    convert H Q hQ hq using 1
    ring
  · simpa using (hn.pow 2).const_mul C

/-- Extract momentum curvature at fixed positive screening, then remove screening. -/
theorem tendsto_screenedExchangeKernel_weakScreening :
    Tendsto (fun a : ℝ => -8/(9*π) * limUnder (𝓝[≠] (0 : Space 3)) (fun Q =>
      (screenedExchangeKernel a Q - (-π*(1-a^2/4*log (1+4/a^2))))/‖Q‖^2))
      (𝓝[>] 0) (𝓝 (7/81)) := by
  apply tendsto_yukawaCoefficient.congr'
  filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
  rw [(tendsto_screenedExchangeKernel_quotient ha).limUnder_eq]
  field_simp

end DFT.Continuum.HEG.ExchangeGradient
