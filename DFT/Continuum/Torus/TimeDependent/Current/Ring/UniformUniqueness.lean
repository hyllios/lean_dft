/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis, Codex
-/
import DFT.Continuum.Torus.TimeDependent.Current.Ring.Flow.ComparisonEnergy
import DFT.Continuum.Torus.TimeDependent.Current.Ring.Flow.DriftEnergy
import DFT.Continuum.Torus.TimeDependent.Current.Ring.Galerkin.UniquenessEstimate
import DFT.Continuum.Torus.TimeDependent.Density.Spin.Uniqueness

/-!
# Uniqueness of a reproducing evolution in the uniform vector gauge

The full physical current determines the circulating drive through its feedback
equation. A shifted Schrödinger energy, together with the square of the circulation
difference, controls both the state and the scalar potential.
-/

open QM.ManyBody.Torus QM.ManyBody.Torus.Ring

namespace DFT.Continuum.Torus.TimeDependent.Current.Ring

open DFT.Continuum.Torus.TDDFT QM.ManyBody.Torus
open DFT.Continuum.Torus.TDDFT.RingCurrent QM.ManyBody.Torus.Ring
open DFT.Continuum.Torus.TimeDependent.Density

open Complex ForMathlib Filter Set Topology

variable {N : ℕ} [NeZero N]

/-- Equations used to compare two reproducing evolutions after splitting their
temporal vector potentials into a uniform field and a periodic phase. -/
structure UniformCurrentFlow (fermionic : Bool) (w : Fn 1) (U : ℝ → Inputs)
    (ψ : ℝ → Wf N 1) (a : ℝ → ℝ) (V : ℝ → Fn 1) (T : ℝ) : Prop where
  domain : ContHsN 2 ψ T
  stress : ∃ M : ℝ, ∀ t ∈ Icc 0 T, MemH12 (ψ t) ∧ normH12Sq (ψ t) ≤ M
  potential : AdmissiblePot V T
  exchange : ∀ t ∈ Icc 0 T, IsSymm fermionic (ψ t)
  current : ∀ t ∈ Icc 0 T, paramagnetic (ψ t) = (U t).J + (2*a t) • (U t).n
  scalar : ∀ t ∈ Icc 0 T, V t = scalarDrive (U t).n (U t).J (U t).Jt w (a t) (ψ t)
  rate : ∀ t ∈ Icc 0 T, HasDerivWithinAt a ((U t).rate w (a t) (ψ t)) (Icc 0 T) t
  equation : ∃ p : ℝ → Wf N 1, HasDerivL2N ψ p T ∧ ∀ t ∈ Icc 0 T,
    I • (p t - uniformDrift (a t) (ψ t)) = hamAct w (V t) (ψ t)

private theorem separate_drift {w : Fn 1} (hw : VeeAssumption w) (K : ℝ)
    {x y p q : Wf N 1} (hx : MemHsN 2 x) (hy : MemHsN 2 y) (hp : MemL2N p) (hq : MemL2N q)
    (a b : ℝ) : diffRate w K (x-y) (p-q) =
      diffRate w K (x-y) ((p-uniformDrift a x)-(q-uniformDrift b y)) +
      2*(energyPair w K (uniformDrift a x-uniformDrift b y) (x-y)).re := by
  have rate (z : Wf N 1) : diffRate w K (x-y) z = 2*(energyPair w K z (x-y)).re := by
    simp [diffRate,energyPair,Complex.mul_re]; ring
  simp only [rate]
  have hz := ne_memHsN_sub hx hy
  have a' := uniformDrift_mem a hx
  have b' := uniformDrift_mem b hy
  rw [energyPair_sub hw K hp hq hz,energyPair_sub hw K (hp.sub a') (hq.sub b') hz,
    energyPair_sub hw K a' b' hz,energyPair_sub hw K hp a' hz,energyPair_sub hw K hq b' hz]
  simp only [Complex.sub_re]
  ring

/-- On the whole common interval two uniform-gauge feedback solutions from
the same initial state and circulation have identical states and potentials. -/
theorem UniformCurrentFlow.unique {fermionic : Bool} {w : Fn 1} (hw : VeeAssumption w)
    {T c B : ℝ} (hT : 0 < T) (hc : 0 < c) (hB : 0 ≤ B) {U : ℝ → Inputs}
    (reg : ∀ t ∈ Icc 0 T, (U t).Regular c B)
    {ψ φ : ℝ → Wf N 1} {a b : ℝ → ℝ} {V W : ℝ → Fn 1}
    (f : UniformCurrentFlow fermionic w U ψ a V T) (g : UniformCurrentFlow fermionic w U φ b W T)
    (init : ψ 0 = φ 0) (initA : a 0 = b 0) :
    EqOn ψ φ (Icc 0 T) ∧ EqOn a b (Icc 0 T) ∧ EqOn V W (Icc 0 T) := by
  let z t := ψ t-φ t
  let d t := a t-b t
  let e t := normHsSqN 1 (z t) + (d t)^2
  let r t := (U t).rate w (a t) (ψ t) - (U t).rate w (b t) (φ t)
  have dd t (ht : t ∈ Icc 0 T) : HasDerivWithinAt d (r t) (Icc 0 T) t :=
    (f.rate t ht).sub (g.rate t ht)
  obtain ⟨M₁,m₁⟩ := f.stress
  obtain ⟨M₂,m₂⟩ := g.stress
  obtain ⟨BV,pv⟩ := f.potential.1.bdd
  have ca : ContinuousOn a (Icc 0 T) := fun t ht => (f.rate t ht).continuousWithinAt
  have cb : ContinuousOn b (Icc 0 T) := fun t ht => (g.rate t ht).continuousWithinAt
  let F t := (a t)^2+(b t)^2+|a t+b t|
  have cF : ContinuousOn F (Icc 0 T) := ((ca.pow 2).add (cb.pow 2)).add (ca.add cb).abs
  obtain ⟨s,_,hs⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hT.le) cF
  let M := max (max 0 (F s)) (max M₁ M₂)
  have hM : 0 ≤ M := (le_max_left ..).trans (le_max_left ..)
  have bnd t (ht : t ∈ Icc 0 T) : (a t)^2 ≤ M ∧ (b t)^2 ≤ M ∧ |a t+b t| ≤ M := by
    have le : F t ≤ M := (hs ht).trans ((le_max_right ..).trans (le_max_left ..))
    dsimp only [F] at le
    exact ⟨by linarith [sq_nonneg (b t),abs_nonneg (a t+b t)],
      by linarith [sq_nonneg (a t),abs_nonneg (a t+b t)],by linarith [sq_nonneg (a t),sq_nonneg (b t)]⟩
  have m1 t (ht : t ∈ Icc 0 T) := (m₁ t ht).2.trans ((le_max_left M₁ M₂).trans (le_max_right _ _ : max M₁ M₂ ≤ M))
  have m2 t (ht : t ∈ Icc 0 T) := (m₂ t ht).2.trans ((le_max_right M₁ M₂).trans (le_max_right _ _ : max M₁ M₂ ≤ M))
  obtain ⟨L,hL,lip⟩ := representing_drive_difference (N := N) hw hc hB hM
  have errors t (ht : t ∈ Icc 0 T) : (r t)^2 + normL2Sq (V t-W t) ≤ L*e t := by
    rw [f.scalar t ht,g.scalar t ht]
    exact lip (reg t ht) (bnd t ht).1 (bnd t ht).2.1 (m₁ t ht).1 (m₂ t ht).1 (m1 t ht) (m2 t ht)
  obtain ⟨Cv,hCv,cv⟩ := ne_veeAct_bound (N := N) hw
  let K := 2+Cv
  have hK : 0 ≤ K := by dsimp [K]; positivity
  obtain ⟨P,dp,ep⟩ := f.equation
  obtain ⟨Q,dq,eqn⟩ := g.equation
  have h2 t (ht : t ∈ Icc 0 T) := ne_memHsN_sub (f.domain.1 t ht) (g.domain.1 t ht)
  let E t := diffEnergy w K (z t) + (d t)^2
  let R t := diffRate w K (z t) (P t-Q t) + 2*d t*r t
  have der t (ht : t ∈ Icc 0 T) : HasDerivWithinAt E (R t) (Icc 0 T) t := by
    exact ((orbital_diff_deriv hw K f.domain g.domain dp dq t ht).add ((dd t ht).pow 2)).congr_deriv
      (by simp [R,z])
  have lower t (ht : t ∈ Icc 0 T) : 0 ≤ diffEnergy w K (z t) :=
    (ne_normL2SqN_nonneg _).trans (ne_klmn hCv cv (h2 t ht)).1
  have hE t (ht : t ∈ Icc 0 T) : e t ≤ 2*E t := by
    have x := (ne_klmn hCv cv (h2 t ht)).2
    change normHsSqN 1 (z t) ≤ 2*diffEnergy w K (z t) at x
    dsimp only [e,E]
    linarith [sq_nonneg (d t)]
  obtain ⟨C,hC,sc⟩ := scalar_comparison_energy (N := N) hw hM (le_max_right BV 0) hL hK
    (show 0 ≤ 4*B by positivity)
  obtain ⟨H,hH,drift⟩ := drift_comparison_energy (N := N) hw K hM
  have rate t (ht : t ∈ Icc 0 T) : R t ≤ (C+H+1+L)*e t := by
    have v := f.potential.1.1 t ht
    have w' := g.potential.1.1 t ht
    have dyn := errors t ht
    have j : paramagnetic (ψ t)-paramagnetic (φ t) = (2*(a t-b t)) • (U t).n := by
      rw [f.current t ht,g.current t ht]
      module
    have dn := (reg t ht).gradients.2.2
    have de : (a t-b t)^2 ≤ e t := le_add_of_nonneg_left (ne_normHsSqN_nonneg _ _)
    have ze : normHsSqN 1 (z t) ≤ e t := le_add_of_nonneg_right (sq_nonneg _)
    have vs := (le_add_of_nonneg_left (sq_nonneg (r t))).trans dyn
    have ds := (le_add_of_nonneg_right (tsum_nonneg fun k => sq_nonneg ‖(V t-W t) k‖)).trans dyn
    have common := sc (f.domain.1 t ht) (g.domain.1 t ht) (m₁ t ht).1 (m₂ t ht).1 (m1 t ht) (m2 t ht)
      v w' ((pv t ht).2.trans (le_max_left BV 0)) (f.potential.2 t ht).1 (g.potential.2 t ht).1
      (f.exchange t ht) (g.exchange t ht) dn.1.memL2 ((nx_normL2Sq_le_H1 dn.1).trans dn.2)
      j ze de vs (ep t ht) (eqn t ht)
    have extra := drift (f.domain.1 t ht) (g.domain.1 t ht) (m₂ t ht).1 (m2 t ht) (bnd t ht).2.2 de ze
    dsimp only [R,z]
    rw [separate_drift hw K (f.domain.1 t ht) (g.domain.1 t ht) (dp.1 t ht) (dq.1 t ht) (a t) (b t)]
    change diffRate w K (ψ t-φ t) _ ≤ C*e t at common
    change (d t)^2 ≤ e t at de
    nlinarith only [common,extra,de,ds,sq_nonneg (d t-r t)]
  have start : E 0 = 0 := by simp [E,z,d,init,initA,diffEnergy,innerN,normL2SqN]
  have zero := ForMathlib.eq_zero_of_deriv_le_mul (fun t ht => (der t ht).continuousWithinAt)
    (fun t ht => (der t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc ht.1 le_rfl)))
    (C := (C+H+1+L)*2) (fun t ht => (rate t (Ico_subset_Icc_self ht)).trans
      ((mul_le_mul_of_nonneg_left (hE t (Ico_subset_Icc_self ht)) (by positivity)).trans_eq (by ring)))
    (fun t ht => add_nonneg (lower t ht) (sq_nonneg _)) start
  have se t (ht : t ∈ Icc 0 T) : e t = 0 := by
    have he := hE t ht
    rw [zero t ht,mul_zero] at he
    exact le_antisymm he (add_nonneg (ne_normHsSqN_nonneg _ _) (sq_nonneg _))
  have sameA : EqOn a b (Icc 0 T) := by
    intro t ht
    have he := se t ht
    dsimp only [e,d] at he
    nlinarith [ne_normHsSqN_nonneg 1 (z t),sq_nonneg (a t-b t)]
  have same : EqOn ψ φ (Icc 0 T) := by
    intro t ht
    have hle := (ne_klmn hCv cv (h2 t ht)).1
    have he := zero t ht
    change diffEnergy w K (z t)+(d t)^2 = 0 at he
    change normL2SqN (z t) ≤ diffEnergy w K (z t) at hle
    funext k
    have punkt := (h2 t ht).memL2N.le_tsum k (fun j _ => sq_nonneg _)
    change ‖ψ t k-φ t k‖^2 ≤ normL2SqN (z t) at punkt
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    nlinarith only [punkt,hle,he,sq_nonneg (d t),sq_nonneg ‖ψ t k-φ t k‖]
  exact ⟨same,sameA,fun t ht => by rw [f.scalar t ht,g.scalar t ht,same ht,sameA ht]⟩

end DFT.Continuum.Torus.TimeDependent.Current.Ring
