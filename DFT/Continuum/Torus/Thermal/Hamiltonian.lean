/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.Thermal.FermionSpace
import DFT.Continuum.Torus.Thermal.ShiftedForm
import DFT.Continuum.Torus.Thermal.Phase
import ForMathlib.Analysis.InnerProductSpace.ComplexFormInverse
import ForMathlib.Analysis.InnerProductSpace.SelfAdjointInverse
import ForMathlib.Analysis.InnerProductSpace.CompactResolvent

/-!
# The Hamiltonian of interacting spin-½ ring fermions

## Main results

* `ringHamiltonian_isSelfAdjoint` constructs the self-adjoint operator from the interacting form.
* `ringResolvent_compact` proves compactness of its shifted inverse.
-/

noncomputable section

namespace DFT.Continuum.Torus.Thermal

open ForMathlib DFT.Continuum.Torus.GroundState
open scoped InnerProductSpace

variable {n : ℕ}

private structure Data (W : RingInteraction n) (v : RingDual) where
  c : ℝ
  A : formGraph n →L[ℝ] formGraph n →L[ℝ] ℝ
  coercive : IsCoercive A
  symmetric : ∀ x y, A x y = A y x
  diag : ∀ a : FormDomain n, A (graphEquiv n a) (graphEquiv n a) =
    excessForm W v a a + c * spinMass a
  S : fermionSpace n →L[ℂ] formGraph n
  weak : ∀ f z, A (S f) z = (inner ℂ f (physicalInclusion n z)).re

private def data (W : RingInteraction n) (v : RingDual) : Data W v := Classical.choice (by
  obtain ⟨c,A,hc,hs,hd⟩ := exists_shifted_form W v
  have phase (x : formGraph n) : A (Complex.I • x) (Complex.I • x) = A x x := by
    obtain ⟨a,rfl⟩ := (graphEquiv n).surjective x
    rw [← (graphEquiv n).map_smul Complex.I a, hd, hd, phase_excess, phase_mass]
  obtain ⟨S,hw⟩ := exists_complex_form_solve (V := formGraph n) (H := fermionSpace n) (physicalInclusion n) A hc hs phase
  exact ⟨⟨c,A,hc,hs,hd,S,hw⟩⟩)

def ringResolvent (W : RingInteraction n) (v : RingDual) :=
  (physicalInclusion n).comp (data W v).S

private theorem resolvent_properties (W : RingInteraction n) (v : RingDual) :
    (ringResolvent W v).IsSymmetric ∧ Function.Injective (ringResolvent W v) ∧
      ∀ x, 0 ≤ (inner ℂ x (ringResolvent W v x)).re :=
  let D := data W v
  form_solve_properties (V := formGraph n) (H := fermionSpace n) (physicalInclusion n) (physicalInclusion_injective n)
    (physicalInclusion_dense n) D.S D.A D.coercive D.symmetric D.weak

theorem ringResolvent_symmetric (W : RingInteraction n) (v : RingDual) :
    (ringResolvent W v).IsSymmetric := (resolvent_properties W v).1

theorem ringResolvent_compact (W : RingInteraction n) (v : RingDual) :
    IsCompactOperator (ringResolvent W v) := (physicalInclusion_compact n).comp_clm _

def ringShift (W : RingInteraction n) (v : RingDual) : ℝ :=
  (data W v).c - ringGroundEnergy W v

def ringHamiltonian (W : RingInteraction n) (v : RingDual) : fermionSpace n →ₗ.[ℂ] fermionSpace n :=
  shiftedInverse (ringResolvent W v) (resolvent_properties W v).2.1 (ringShift W v)

theorem ringHamiltonian_isSelfAdjoint (W : RingInteraction n) (v : RingDual) :
    IsSelfAdjoint (ringHamiltonian W v) :=
  shiftedInverse_isSelfAdjoint _ _ _ (resolvent_properties W v).1

theorem ringHamiltonian_resolvent (W : RingInteraction n) (v : RingDual) (f : fermionSpace n) :
    ringHamiltonian W v ⟨ringResolvent W v f, ⟨f,rfl⟩⟩ =
      f - (ringShift W v : ℂ) • ringResolvent W v f :=
  shiftedInverse_apply _ _ _ _

/-- On its operator domain the Hamiltonian has exactly the prescribed quadratic form. -/
theorem ringHamiltonian_form (W : RingInteraction n) (v : RingDual)
    (x : (ringHamiltonian W v).domain) :
    ∃ a : FormDomain n, physicalInclusion n (graphEquiv n a) = x.val ∧
      (inner ℂ x.val (ringHamiltonian W v x)).re =
        spinorKinetic a.val a.prop.1 + (W.form a a).re + v (totalDensityRep a.val a.prop.1) := by
  obtain ⟨f,hf⟩ := x.prop
  let D := data W v
  obtain ⟨a,ha⟩ := (graphEquiv n).surjective (D.S f)
  have he : physicalInclusion n (graphEquiv n a) = ringResolvent W v f := by rw [ha]; rfl
  refine ⟨a,he.trans hf,?_⟩
  have hw := D.weak f (graphEquiv n a)
  rw [← ha, D.diag, he, ← inner_conj_symm, Complex.conj_re] at hw
  have mass : ‖ringResolvent W v f‖^2 = spinMass a := by
    rw [← he]
    exact PiLp.norm_sq_eq_of_L2 _ _
  have tx : ringHamiltonian W v x = f - (ringShift W v : ℂ) • ringResolvent W v f := by
    exact (congrArg (ringHamiltonian W v) (Subtype.ext hf.symm)).trans
      (ringHamiltonian_resolvent W v f)
  rw [tx, ← hf]
  change (inner ℂ (ringResolvent W v f) (f - (ringShift W v : ℂ) • ringResolvent W v f)).re = _
  rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.sub_re, ← hw,
    excessForm_apply]
  have scalar (r t : ℝ) : ((r : ℂ) * (t : ℂ)^2).re = r * t^2 := by
    norm_cast
  rw [show ((ringShift W v : ℂ) * (RCLike.ofReal (K := ℂ) ‖ringResolvent W v f‖)^2).re =
    ringShift W v * ‖ringResolvent W v f‖^2 from scalar _ _, mass]
  change _ + _ + _ - ringGroundEnergy W v * spinMass a + D.c * spinMass a -
    (D.c - ringGroundEnergy W v) * spinMass a = _
  ring

theorem ringHamiltonian_lower_bound (W : RingInteraction n) (v : RingDual)
    (x : (ringHamiltonian W v).domain) :
    ringGroundEnergy W v * ‖x.val‖^2 ≤ (inner ℂ x.val (ringHamiltonian W v x)).re := by
  obtain ⟨a, ha, he⟩ := ringHamiltonian_form W v x
  have hm : ‖x.val‖^2 = spinMass a := by
    rw [← ha]
    exact PiLp.norm_sq_eq_of_L2 _ _
  have hx := excess_nonneg W v a
  rw [excessForm_apply] at hx
  rw [he, hm]
  exact sub_nonneg.mp hx

private lemma tangent_of_coercive {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : V →L[ℝ] V →L[ℝ] ℝ) (hc : IsCoercive A) (hs : ∀ x y, A x y = A y x) (x y : V) :
    2 * A y x - A y y ≤ A x x := by
  obtain ⟨c,hc,lb⟩ := hc
  have H := (show 0 ≤ c * ‖x - y‖ * ‖x - y‖ by positivity).trans (lb _)
  simp only [map_sub, sub_apply, hs x y] at H
  linarith

/-- The shifted energy dominates every affine lower bound obtained from the resolvent. -/
theorem ringForm_lower_tangent (W : RingInteraction n) (v : RingDual) (u : UnitFermion n)
    (f : fermionSpace n) :
    2 * (inner ℂ f (physicalInclusion n (graphEquiv n u.val))).re -
      (inner ℂ f (ringResolvent W v f)).re ≤
      internalEnergy W u + v (stateDensity u) + ringShift W v := by
  let D := data W v
  let x := graphEquiv n u.val
  have H := tangent_of_coercive D.A D.coercive D.symmetric x (D.S f)
  rw [D.weak, D.weak] at H
  change 2 * (inner ℂ f (physicalInclusion n x)).re -
    (inner ℂ f (ringResolvent W v f)).re ≤ D.A (graphEquiv n u.val) (graphEquiv n u.val) at H
  rw [D.diag, excessForm_apply, show spinMass u.val = 1 from u.prop, u.prop, mul_one, mul_one] at H
  change _ ≤ spinorKinetic u.val.val u.val.prop.1 + (W.form u.val u.val).re +
    v (totalDensityRep u.val.val u.val.prop.1) + (D.c - ringGroundEnergy W v)
  dsimp only [x] at H
  linarith

/-- Riesz solution in the complete Sobolev graph before embedding in the physical space. -/
def formSolve (W : RingInteraction n) (v : RingDual) := (data W v).S

theorem formSolve_dense (W : RingInteraction n) (v : RingDual) : DenseRange (formSolve W v) :=
  let D := data W v
  form_solve_dense (V := formGraph n) (H := fermionSpace n) (physicalInclusion n)
    (physicalInclusion_injective n) D.S D.A D.coercive D.symmetric D.weak

def shiftedPairing (W : RingInteraction n) (v : RingDual) := (data W v).A

theorem shiftedPairing_solve (W : RingInteraction n) (v : RingDual)
    (f : fermionSpace n) (z : formGraph n) :
    shiftedPairing W v (formSolve W v f) z = (inner ℂ f (physicalInclusion n z)).re :=
  (data W v).weak f z

theorem shiftedPairing_symmetric (W : RingInteraction n) (v : RingDual) (x y : formGraph n) :
    shiftedPairing W v x y = shiftedPairing W v y x := (data W v).symmetric x y

theorem shiftedPairing_diag (W : RingInteraction n) (v : RingDual) (a : FormDomain n) :
    shiftedPairing W v (graphEquiv n a) (graphEquiv n a) =
      spinorKinetic a.val a.prop.1 + (W.form a a).re + v (totalDensityRep a.val a.prop.1) +
        ringShift W v * spinMass a := by
  rw [shiftedPairing, (data W v).diag, excessForm_apply]
  unfold ringShift spinMass
  ring

theorem shiftedPairing_unit (W : RingInteraction n) (v : RingDual) (u : UnitFermion n) :
    shiftedPairing W v (graphEquiv n u.val) (graphEquiv n u.val) =
      internalEnergy W u + v (stateDensity u) + ringShift W v := by
  rw [shiftedPairing, (data W v).diag, excessForm_apply, u.prop, mul_one,
    show spinMass u.val = 1 from u.prop, mul_one]
  unfold internalEnergy stateKinetic stateDensity ringShift
  ring

theorem ringResolvent_eigenbasis (W : RingInteraction n) (v : RingDual) :
    ∃ (ι : Type) (b : HilbertBasis ι ℂ (fermionSpace n)) (e : ι → ℝ),
      (∀ i, 0 < e i) ∧ (∀ i, ringResolvent W v (b i) = ((e i)⁻¹ : ℂ) • b i) ∧
        ∀ L : ℝ, {i | e i ≤ L}.Finite :=
  ContinuousLinearMap.exists_hilbertBasis_reciprocal_eigenvalues (ringResolvent W v)
    (ringResolvent_compact W v) (resolvent_properties W v).1 (resolvent_properties W v).2.1
    (resolvent_properties W v).2.2

end DFT.Continuum.Torus.Thermal
