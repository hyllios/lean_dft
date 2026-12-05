/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.GroundState.LocalTrials
import DFT.Continuum.Torus.GroundState.SobolevInversion
import DFT.Continuum.Line.GroundState.Neumann.Orbitals.Spec
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Topology.Separation.Connected

/-!
# Distributional multipliers on finite orbital spaces

## Main results

* `orbital_multiplier_constant` proves that a distribution acting within a
  finite-dimensional periodic orbital space containing a positive orbital is constant.
  The action is specified only through weak pairings with periodic H¹ tests.
-/

noncomputable section

namespace DFT.Continuum.Torus.GroundState

open Set MeasureTheory SturmLiouville DFT.Continuum.Line.GroundState

/-- Pointwise product in the real periodic Sobolev test space. -/
def periodicProduct (a b : periodicSpace) : periodicSpace :=
  ⟨dE2 a.val b.val, (periodic_iff _).2 (by
    simp only [fnE_dE2 _ _ (right_mem_Icc.mpr zero_le_one),
      fnE_dE2 _ _ (left_mem_Icc.mpr zero_le_one),
      (periodic_iff _).1 a.prop, (periodic_iff _).1 b.prop])⟩

private lemma product_eval (a b : periodicSpace) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    fnE (periodicProduct a b).val t = fnE a.val t * fnE b.val t := fnE_dE2 _ _ ht

private lemma product_ext {a b : periodicSpace}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, fnE a.val t = fnE b.val t) : a = b :=
  Subtype.ext (eq_of_fnE h)

lemma integral_periodicProduct (x y : periodicSpace) :
    ringIntegral (periodicProduct x y) = inner ℝ (JE x.val) (JE y.val) := by
  rw [ringIntegral_apply, inner_JE]
  exact setIntegral_congr_fun measurableSet_Ioo fun t ht =>
    product_eval _ _ (Ioo_subset_Icc_self ht)

private lemma pairing_separates {a b : periodicSpace}
    (h : ∀ q, ringIntegral (periodicProduct a q) = ringIntegral (periodicProduct b q)) :
    a = b := by
  have he := h (a - b)
  simp only [integral_periodicProduct, Submodule.coe_sub, map_sub] at he
  apply Subtype.ext
  apply JE_injective
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  rw [inner_sub_left, he, sub_self]

/-- If multiplication by a periodic distribution preserves a finite orbital space
weakly, a strictly positive orbital in that space forces the distribution to be constant. -/
theorem orbital_multiplier_constant (D : RingDual) (S : Submodule ℝ periodicSpace)
    [FiniteDimensional ℝ S] (A : Module.End ℝ S)
    (hA : ∀ (u : S) (q : periodicSpace), D (periodicProduct u.val q) =
      ringIntegral (periodicProduct (A u).val q))
    (p : S) (hp : PositiveProfile (fnE p.val.val)) :
    ∃ c : ℝ, D = c • ringIntegral := by
  let r := periodicRep hp.invH1 (congrArg Inv.inv hp.trace_eq)
  have hr {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : fnE r.val t = (fnE p.val.val t)⁻¹ :=
    periodicRep_eval _ _ ht
  let g := periodicProduct (A p).val r
  have repr (q : periodicSpace) : D q = ringIntegral (periodicProduct g q) := by
    have e : periodicProduct p.val (periodicProduct r q) = q := by
      apply product_ext
      intro t ht
      simp only [product_eval _ _ ht, hr ht]
      field_simp [(hp.pos ht).ne']
    rw [← e, hA, e]
    congr 1
    apply product_ext
    intro t ht
    simp only [g, product_eval _ _ ht, mul_assoc]
  have acts (u : S) : (A u).val = periodicProduct g u.val := by
    apply pairing_separates
    intro q
    rw [← hA, repr]
    congr 1
    apply product_ext
    intro t ht
    simp only [product_eval _ _ ht, mul_assoc]
  let I := Icc (0 : ℝ) 1
  let f (t : I) := fnE g.val t
  have hf : Continuous f := continuousOn_iff_continuous_domRestrict.mp (continuousOn_fnE g.val)
  have finite : (range f).Finite := by
    apply (Module.End.finite_hasEigenvalue A.dualMap).subset
    rintro _ ⟨t, rfl⟩
    let ev : Module.Dual ℝ S := ((deltaH t).toLinearMap.comp periodicSpace.subtype).comp S.subtype
    have eval (u : S) : ev u = fnE u.val.val t := by
      change deltaH t u.val.val = _
      simpa using deltaH_toE t (h1N_fnE u.val.val)
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := ev)
    apply Module.End.hasEigenvector_iff.mpr
    constructor
    · apply Module.End.mem_eigenspace_iff.mpr
      ext u
      change ev (A u) = f t * ev u
      rw [eval, eval]
      exact (congrArg (fun z : periodicSpace => fnE z.val t) (acts u)).trans (product_eval _ _ t.prop)
    · intro hz
      have h := DFunLike.congr_fun hz p
      rw [eval] at h
      exact (hp.pos t.prop).ne' h
  have hs : (range f).Subsingleton := by
    by_contra! h
    exact (isPreconnected_range hf).infinite_of_nontrivial h finite
  let t₀ : I := ⟨0, left_mem_Icc.mpr zero_le_one⟩
  refine ⟨f t₀, ?_⟩
  ext q
  rw [repr, ringIntegral_apply]
  change _ = f t₀ * ringIntegral q
  rw [ringIntegral_apply, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  have hI := Ioo_subset_Icc_self ht
  rw [product_eval _ _ hI]
  exact congrArg (· * fnE q.val t) (hs (mem_range_self (⟨t, hI⟩ : I)) (mem_range_self t₀))

end DFT.Continuum.Torus.GroundState
