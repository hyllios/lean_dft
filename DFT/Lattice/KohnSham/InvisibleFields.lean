/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.KohnSham.LocalInverse
import QM.Finite.HellmannFeynman

/-!
# Invisible fields and the inverse of zero-temperature density response

A gap on the orthogonal complement persists along the analytic ground branch.
The quadratic form of the negative response measures the excitation energy of
the derivative of the state. Its null space is read off from the reference vector.

## Main results

* `exists_ground_branch` gives analytic ground states and centered site densities.
* `response_kernel` characterizes all invisible directions by scalar action.
* `recover_potential` gives invertibility and a quantitative local inverse bound.
-/

namespace DFT.Lattice.KohnSham.Static

open QM.Finite Filter Topology
open scoped ContDiff
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {M : ℕ}
local notation "V" => (zeroSumFields M)
local notation "Op" => E →L[ℂ] E

/-- Linear coupling of a zero-sum external field to the site observables. -/
def coupling (n : Fin M → Op) : V →L[ℝ] (Op) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => ∑ i, w.val i • n i
      map_add' := by intros; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := by intros; simp [Finset.smul_sum, smul_smul] }

variable {n : Fin M → E →L[ℂ] E} {H : E →L[ℂ] E} {v : zeroSumFields M} {u : E} {e : ℝ}

/-- The field-dependent Hamiltonian. -/
def hamiltonian (H : Op) (n : Fin M → Op) (v : V) := H + coupling n v

/-- The excitation operator at energy e. -/
def shifted (H : Op) (e : ℝ) : Op := H - (e : ℂ) • ContinuousLinearMap.id ℂ E

/-- A unit eigenvector with a positive variational gap on its orthogonal complement. -/
structure Ground (H : Op) (e : ℝ) (u : E) : Prop where
  unit : ‖u‖ = 1
  eigen : H u = (e : ℂ) • u
  gap : ∃ g > (0 : ℝ), ∀ z : E, ‖z‖ = 1 → inner ℂ u z = 0 →
    g ≤ (inner ℂ z (shifted H e z)).re

private lemma ham_sa (hH : IsSelfAdjoint H) (hn : ∀ i, IsSelfAdjoint (n i)) (x : V) :
    IsSelfAdjoint (hamiltonian H n x) := by
  apply hH.add
  change star (∑ i, x.val i • n i) = _
  rw [star_sum]
  exact Finset.sum_congr rfl fun i _ =>
    (show IsSelfAdjoint (x.val i) by simp [IsSelfAdjoint]).smul (hn i) |>.star_eq

omit [CompleteSpace E] in
private lemma shift_apply (H : Op) (e : ℝ) (z : E) :
    shifted H e z = H z - (e : ℂ) • z := rfl

private lemma shift_orth (hH : IsSelfAdjoint H) (hg : Ground H e u) (z : E) :
    inner ℂ u (shifted H e z) = 0 := by
  have he : inner ℂ u (H z) = inner ℂ (H u) z := (hH.isSymmetric _ _).symm
  rw [shift_apply, inner_sub_right, he, hg.eigen, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, sub_self]

/-- The shifted form is nonnegative, with equality only on the ground line. -/
theorem Ground.form (hg : Ground H e u) (hH : IsSelfAdjoint H) (y : E) :
    0 ≤ (inner ℂ y (shifted H e y)).re ∧
    ((inner ℂ y (shifted H e y)).re = 0 → ∃ c : ℂ, y = c • u) := by
  let c := inner ℂ u y
  let z := y - c • u
  have hz : inner ℂ u z = 0 := by
    rw [show z = y - c • u from rfl, inner_sub_right, inner_smul_right,
      inner_self_eq_one_of_norm_eq_one hg.unit, mul_one]
    exact sub_self _
  have hu : shifted H e u = 0 := sub_eq_zero.mpr hg.eigen
  have he : inner ℂ z (shifted H e z) = inner ℂ y (shifted H e y) := by
    simp only [z, map_sub, map_smul, hu, smul_zero, sub_zero, inner_sub_left,
      inner_smul_left, shift_orth hH hg, mul_zero]
  by_cases h : z = 0
  · rw [← he, h]
    exact ⟨by simp, fun _ => ⟨c, sub_eq_zero.mp h⟩⟩
  obtain ⟨g, hp, hgap⟩ := hg.gap
  let a := (‖z‖ : ℂ)⁻¹
  have ha := hgap (a • z) (norm_smul_inv_norm h) (by rw [inner_smul_right, hz, mul_zero])
  rw [map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, RCLike.conj_mul, he] at ha
  have ht : 0 < (inner ℂ y (shifted H e y)).re := by
    have hh := hp.trans_le ha
    change 0 < ((‖a‖ : ℂ) ^ 2 * inner ℂ y (shifted H e y)).re at hh
    rw [← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] at hh
    exact pos_of_mul_pos_right hh (sq_nonneg ‖a‖)
  exact ⟨ht.le, fun h0 => (ht.ne' h0).elim⟩

private lemma Ground.simple (hg : Ground H e u) (hH : IsSelfAdjoint H)
    (y : E) (hy : H y = (e : ℂ) • y) : ∃ c : ℂ, y = c • u :=
  (hg.form hH y).2 (by rw [shift_apply, hy]; simp)

omit [CompleteSpace E] in
private lemma ham_deriv (H : Op) (n : Fin M → Op) (x : V) :
    HasFDerivAt (hamiltonian H n) (coupling n) x :=
  (coupling n).hasFDerivAt.const_add H

omit [CompleteSpace E] in
private lemma ham_analytic (H : Op) (n : Fin M → Op) (x : V) :
    AnalyticAt ℝ (hamiltonian H n) x :=
  analyticAt_const.add ((coupling n).analyticAt _)

/-- Site expectations of a normalized state. -/
def occupations (n : Fin M → Op) (y : E) (i : Fin M) : ℝ :=
  (inner ℂ y (n i y)).re

/-- A local analytic ground state together with its density change relative to v. -/
structure Branch (H : Op) (n : Fin M → Op) (v : V)
    (energy : V → ℝ) (ψ : V → E) (ρ : V → V) : Prop where
  regular : ∀ᶠ x in 𝓝 v, AnalyticAt ℝ energy x ∧ AnalyticAt ℝ ψ x ∧ AnalyticAt ℝ ρ x
  ground : ∀ᶠ x in 𝓝 v, Ground (hamiltonian H n x) (energy x) (ψ x)
  density : ∀ᶠ x in 𝓝 v, (ρ x).val = occupations n (ψ x) - occupations n (ψ v)

omit [CompleteSpace E] in
private lemma occupation_mass {N : ℝ} (hm : ∑ i, n i = (N : ℂ) • ContinuousLinearMap.id ℂ E)
    {z : E} (hz : ‖z‖ = 1) : ∑ i, occupations n z i = N := by
  simp only [occupations, ← Complex.re_sum, ← inner_sum, ← sum_apply,
    hm, smul_apply, ContinuousLinearMap.id_apply, inner_smul_right,
    inner_self_eq_one_of_norm_eq_one hz, mul_one, Complex.ofReal_re]

private lemma occ_analytic {ψ : V → E} (hp : AnalyticAt ℝ ψ v) :
    AnalyticAt ℝ (fun x => occupations n (ψ x)) v := by
  apply ContDiffAt.analyticAt
  apply contDiffAt_pi.mpr
  intro i
  exact Complex.reCLM.contDiff.contDiffAt.comp v
    (hp.contDiffAt.inner ℂ (((n i).restrictScalars ℝ).contDiff.contDiffAt.comp v hp.contDiffAt))

section Construction
variable [FiniteDimensional ℂ E]

omit [CompleteSpace E] in
private lemma persists {energy : V → ℝ} {ψ : V → E}
    (hg : Ground (hamiltonian H n v) (energy v) (ψ v))
    (he : ContinuousAt energy v) (hp : ContinuousAt ψ v) :
    ∀ᶠ x in 𝓝 v, ∃ g > (0 : ℝ), ∀ z : E, ‖z‖ = 1 → inner ℂ (ψ x) z = 0 →
      g ≤ (inner ℂ z (shifted (hamiltonian H n x) (energy x) z)).re := by
  let : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  obtain ⟨g, hpos, hgap⟩ := hg.gap
  let Q := fun x z => (inner ℂ z (shifted (hamiltonian H n x) (energy x) z)).re
  have hh : ∀ᶠ x in 𝓝 v, ∀ z ∈ Metric.sphere (0 : E) 1,
      inner ℂ (ψ x) z = 0 → g / 2 ≤ Q x z := by
    apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
    intro z hz
    by_cases h : inner ℂ (ψ v) z = 0
    · have hq : ContinuousAt (fun p : V × E => Q p.1 p.2) (v, z) := by
        have ha := (ham_analytic H n v).continuousAt
        unfold Q shifted
        fun_prop
      have hlt : g / 2 < Q v z :=
        (half_lt_self hpos).trans_le (hgap z (by simpa using hz) h)
      exact (hq.eventually (lt_mem_nhds hlt)).mono fun _ ht _ => ht.le
    · have hh : ContinuousAt (fun p : V × E => inner ℂ (ψ p.1) p.2) (v, z) :=
        (hp.comp continuousAt_fst).inner continuousAt_snd
      exact (hh.eventually_ne h).mono fun _ ht h0 => (ht h0).elim
  exact hh.mono fun _ hx => ⟨g / 2, half_pos hpos, fun z hz => hx z (by simpa using hz)⟩

/-- A simple gapped reference gives a local analytic ground branch. -/
theorem exists_ground_branch {N : ℝ}
    (hH : IsSelfAdjoint H) (hn : ∀ i, IsSelfAdjoint (n i))
    (hm : ∑ i, n i = (N : ℂ) • ContinuousLinearMap.id ℂ E)
    (hg : Ground (hamiltonian H n v) e u) :
    ∃ (energy : V → ℝ) (ψ : V → E) (ρ : V → V),
      energy v = e ∧ ψ v = u ∧ Branch H n v energy ψ ρ := by
  obtain ⟨f, ψ, hf, hp, _, _, h⟩ := analytic_eigenpair_of_simple (ham_analytic H n v)
    (Eventually.of_forall (ham_sa hH hn)) hg.unit hg.eigen (hg.simple (ham_sa hH hn v))
  obtain ⟨q, hq⟩ := (zeroSumFields M).exists_isCompl
  let P := ((zeroSumFields M).projectionOnto q hq).toContinuousLinearMap
  let d := fun x => occupations n (ψ x) - occupations n (ψ v)
  have hg' : Ground (hamiltonian H n v) (f v) (ψ v) := by rwa [hf, hp]
  have hgaps := persists hg' h.self_of_nhds.1.continuousAt h.self_of_nhds.2.1.continuousAt
  refine ⟨f, ψ, fun x => P (d x), hf, hp, ?_, ?_, ?_⟩
  · filter_upwards [h] with x hx
    exact ⟨hx.1, hx.2.1, (P.analyticAt _).comp
      ((occ_analytic hx.2.1).sub analyticAt_const)⟩
  · filter_upwards [h, hgaps] with x hx hx'
    exact ⟨hx.2.2.1, hx.2.2.2.1, hx'⟩
  · filter_upwards [h] with x hx
    have hz : d x ∈ zeroSumFields M := by
      change ∑ i, (occupations n (ψ x) i - occupations n (ψ v) i) = 0
      rw [Finset.sum_sub_distrib, occupation_mass hm hx.2.2.1, occupation_mass hm hg'.unit,
        sub_self]
    exact congrArg Subtype.val (Submodule.projectionOnto_apply_left hq (⟨d x, hz⟩ : V))

end Construction

variable {energy : zeroSumFields M → ℝ} {ψ : zeroSumFields M → E}
  {ρ : zeroSumFields M → zeroSumFields M}

omit [CompleteSpace E] in
private lemma tangent (hb : Branch H n v energy ψ ρ) (w : V) :
    (inner ℂ (fderiv ℝ ψ v w) (ψ v)).re = 0 := by
  have hp := hb.regular.self_of_nhds.2.1.differentiableAt.hasFDerivAt
  have eq : (fun x => inner ℂ (ψ x) (ψ x)) =ᶠ[𝓝 v] fun _ => 1 :=
    hb.ground.mono fun _ hx => inner_self_eq_one_of_norm_eq_one hx.unit
  have hd := DFunLike.congr_fun (hp.inner ℂ hp).fderiv w
  rw [eq.fderiv_eq, fderiv_const_apply, zero_apply] at hd
  change (0 : ℂ) = inner ℂ (ψ v) (fderiv ℝ ψ v w) + inner ℂ (fderiv ℝ ψ v w) (ψ v) at hd
  rw [← inner_conj_symm] at hd
  have h := congrArg Complex.re hd
  rw [Complex.zero_re, Complex.add_re, Complex.conj_re] at h
  linarith

private lemma response_component (hn : ∀ i, IsSelfAdjoint (n i))
    (hb : Branch H n v energy ψ ρ) (w : V) (i : Fin M) :
    (fderiv ℝ ρ v w).val i = 2 * (inner ℂ (fderiv ℝ ψ v w) (n i (ψ v))).re := by
  let L : V →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp (zeroSumFields M).subtypeL
  have hd := hb.regular.self_of_nhds
  have hp := hd.2.1.differentiableAt.hasFDerivAt
  have hi := hp.inner ℂ (((n i).restrictScalars ℝ).hasFDerivAt.comp v hp)
  have he := (Complex.reCLM.hasFDerivAt.comp v hi).sub_const (occupations n (ψ v) i)
  have h := (L.hasFDerivAt.comp v hd.2.2.differentiableAt.hasFDerivAt).unique
    (he.congr_of_eventuallyEq (hb.density.mono fun x hx => congrFun hx i))
  have eq := DFunLike.congr_fun h w
  change (fderiv ℝ ρ v w).val i = (inner ℂ (ψ v) (n i (fderiv ℝ ψ v w)) +
    inner ℂ (fderiv ℝ ψ v w) (n i (ψ v))).re at eq
  have sym : inner ℂ (ψ v) (n i (fderiv ℝ ψ v w)) =
      inner ℂ (n i (ψ v)) (fderiv ℝ ψ v w) := ((hn i).isSymmetric _ _).symm
  rw [eq, sym, ← inner_conj_symm, Complex.add_re, Complex.conj_re, two_mul]

omit [CompleteSpace E] in
private lemma eigen_deriv (hb : Branch H n v energy ψ ρ) (w : V) :
    shifted (hamiltonian H n v) (energy v) (fderiv ℝ ψ v w) =
      (fderiv ℝ energy v w : ℂ) • ψ v - coupling n w (ψ v) := by
  have hd := hb.regular.self_of_nhds
  have hp := hd.2.1.differentiableAt.hasFDerivAt
  have dz := Complex.ofRealCLM.hasFDerivAt.comp v hd.1.differentiableAt.hasFDerivAt
  have da := (ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ).hasFDerivAt.comp v
    (ham_deriv H n v)
  have he := (da.clm_apply hp).unique ((dz.smul hp).congr_of_eventuallyEq
    (hb.ground.mono fun _ hx => hx.eigen))
  have h := DFunLike.congr_fun he w
  change hamiltonian H n v (fderiv ℝ ψ v w) + coupling n w (ψ v) =
    (energy v : ℂ) • fderiv ℝ ψ v w + (fderiv ℝ energy v w : ℂ) • ψ v at h
  rw [shift_apply, sub_eq_iff_eq_add, eq_sub_iff_add_eq.mpr h]
  abel

/-- The negative response measures the excitation energy of the tangent vector. -/
theorem response_form (hn : ∀ i, IsSelfAdjoint (n i)) (hb : Branch H n v energy ψ ρ)
    (w : V) :
    -sitePair w (fderiv ℝ ρ v w) = 2 * (inner ℂ (fderiv ℝ ψ v w)
      (shifted (hamiltonian H n v) (energy v) (fderiv ℝ ψ v w))).re := by
  rw [sitePair_eq_sum, eigen_deriv hb, inner_sub_right, inner_smul_right,
    Complex.sub_re, Complex.mul_re, tangent hb, Complex.ofReal_im, zero_mul,
    mul_zero, sub_zero, zero_sub, mul_neg, neg_inj]
  change _ = 2 * (inner ℂ (fderiv ℝ ψ v w) ((∑ i, w.val i • n i) (ψ v))).re
  rw [sum_apply, inner_sum, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [response_component hn hb, smul_apply, RCLike.real_smul_eq_coe_smul (K := ℂ),
    inner_smul_right, Complex.mul_re,
    show (RCLike.ofReal (w.val i) : ℂ).re = w.val i from rfl,
    show (RCLike.ofReal (w.val i) : ℂ).im = 0 from rfl]
  ring

private lemma zero_of_parallel (hn : ∀ i, IsSelfAdjoint (n i))
    (hb : Branch H n v energy ψ ρ) (w : V) {c : ℂ} (hc : fderiv ℝ ψ v w = c • ψ v) :
    fderiv ℝ ρ v w = 0 := by
  have ht := tangent hb w
  rw [hc, inner_smul_left, inner_self_eq_one_of_norm_eq_one hb.ground.self_of_nhds.unit,
    mul_one] at ht
  apply Subtype.ext
  funext i
  have hi : (inner ℂ (ψ v) (n i (ψ v))).im = 0 :=
    Complex.conj_eq_iff_im.mp ((inner_conj_symm _ _).trans ((hn i).isSymmetric _ _))
  rw [response_component hn hb, hc, inner_smul_left, Complex.mul_re, ht, hi]
  simp

/-- The quadratic form vanishes exactly on the kernel. A field is invisible
precisely when its coupling acts as a scalar on the ground vector. -/
theorem response_kernel (hH : IsSelfAdjoint H) (hn : ∀ i, IsSelfAdjoint (n i))
    (hb : Branch H n v energy ψ ρ) (w : V) :
    0 ≤ -sitePair w (fderiv ℝ ρ v w) ∧
    (fderiv ℝ ρ v w = 0 ↔ sitePair w (fderiv ℝ ρ v w) = 0) ∧
    (sitePair w (fderiv ℝ ρ v w) = 0 ↔ ∃ c : ℂ, coupling n w (ψ v) = c • ψ v) := by
  let A := hamiltonian H n v
  let y := fderiv ℝ ψ v w
  have ha := ham_sa hH hn v
  have hg := hb.ground.self_of_nhds
  have hf := response_form hn hb w
  have hq := hg.form ha y
  have parallel : sitePair w (fderiv ℝ ρ v w) = 0 → ∃ c : ℂ, y = c • ψ v := by
    intro hz
    apply hq.2
    change (inner ℂ y (shifted A (energy v) y)).re = 0
    change _ = 2 * (inner ℂ y (shifted A (energy v) y)).re at hf
    linarith
  refine ⟨by rw [hf]; exact mul_nonneg (by norm_num) hq.1, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro h
    simp [h, sitePair]
  · intro hz
    obtain ⟨c, hc⟩ := parallel hz
    exact zero_of_parallel hn hb w hc
  · intro hz
    obtain ⟨c, hc⟩ := parallel hz
    have hu : shifted A (energy v) (ψ v) = 0 := sub_eq_zero.mpr hg.eigen
    have h := eigen_deriv hb w
    change shifted A (energy v) y = _ at h
    rw [hc, map_smul, hu, smul_zero] at h
    exact ⟨_, (sub_eq_zero.mp h.symm).symm⟩
  · rintro ⟨c, hc⟩
    have h := eigen_deriv hb w
    rw [hc, ← sub_smul] at h
    have ho := shift_orth ha hg (fderiv ℝ ψ v w)
    rw [h, inner_smul_right, inner_self_eq_one_of_norm_eq_one hg.unit, mul_one] at ho
    rw [ho, zero_smul] at h
    rw [h, inner_zero_right, Complex.zero_re, mul_zero] at hf
    exact neg_eq_zero.mp hf

/-- Scalar action only in the zero direction supplies the invertible response
needed for the static kernel identity and a local quantitative inverse. -/
theorem recover_potential (hH : IsSelfAdjoint H) (hn : ∀ i, IsSelfAdjoint (n i))
    (hb : Branch H n v energy ψ ρ)
    (visible : ∀ w : V, (∃ c : ℂ, coupling n w (ψ v) = c • ψ v) → w = 0) :
    let χ := fderiv ℝ ρ v
    (∃ e : V ≃L[ℝ] V, (e : V →L[ℝ] V) = χ) ∧
    (∃ μ > (0 : ℝ), ∀ w : V, μ * ‖siteVector w‖ ^ 2 ≤ -sitePair w (χ w)) ∧
    ∀ μ > (0 : ℝ), (∀ w : V, μ * ‖siteVector w‖ ^ 2 ≤ -sitePair w (χ w)) →
      ∃ r > (0 : ℝ), ∀ x ∈ Metric.ball v r, ∀ z ∈ Metric.ball v r,
        ‖siteVector (x - z)‖ ≤ 2 / μ * ‖siteVector (ρ x - ρ z)‖ := by
  have h := response_coercivity (fderiv ℝ ρ v) (by
    intro w hw
    obtain ⟨hle, _, hiff⟩ := response_kernel hH hn hb w
    exact lt_of_le_of_ne (neg_nonneg.mp hle) fun hz => hw (visible w (hiff.mp hz)))
  exact ⟨h.1, h.2, fun _ hp hc =>
    local_inverse_bound hb.regular.self_of_nhds.2.2.hasStrictFDerivAt hp hc⟩

end
end DFT.Lattice.KohnSham.Static
