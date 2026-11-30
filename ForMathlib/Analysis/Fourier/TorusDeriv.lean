/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import ForMathlib.Analysis.Fourier.TorusContinuous

/-!
# Weak derivatives on the torus

Functions on the torus `(ℝ/ℤ)^d` are tested against smooth functions `φ : ℝ^d → ℂ` that are
`1`-periodic in every coordinate (`IsTorusTest`), with integrals over the unit box
`torusBox d = (0,1]^d`. An `L²` function `g` is the weak derivative of `f` in direction `a` if
`∫_box f ∂ₐφ = -∫_box g φ` for every test function `φ` (`HasWeakDeriv`); for a multi-index the
definition is the textbook one, `∫_box f ∂^α φ = (-1)^{|α|} ∫_box g φ` (`HasWeakDerivMulti`).

The weak derivative is characterized by its Fourier coefficients: `ĝ(n) = 2πi nₐ f̂(n)`, and
`ĝ(n) = ∏ₐ (2πi nₐ)^{αₐ} f̂(n)` for a multi-index. The proof rests on two facts:
* the box Fourier coefficient of `∂ₐφ` is `2πi nₐ` times that of `φ` (periodic integration by
  parts in the coordinate `a`, through Fubini on the box), so characters are test functions with
  the expected derivative;
* Parseval: `∫_box f ψ = ∑ₙ ψ̂(-n) f̂(n)` for `f ∈ L²` and `ψ` continuous.

## Main definitions

* `ForMathlib.torusBox`, `ForMathlib.torusProj`: the unit box and the projection `ℝ^d → 𝕋^d`.
* `ForMathlib.boxCoeff`: Fourier coefficients of a function on `ℝ^d`, computed on the box.
* `ForMathlib.IsTorusTest`: smooth functions, `1`-periodic in each coordinate.
* `ForMathlib.pderiv`, `ForMathlib.pderivList`: partial derivatives, iterated along a list.
* `ForMathlib.HasWeakDeriv`, `ForMathlib.HasWeakDerivList`, `ForMathlib.HasWeakDerivMulti`.

## Main results

* `ForMathlib.boxCoeff_pderiv`: `(∂ₐφ)^(n) = 2πi nₐ φ̂(n)` for test functions.
* `ForMathlib.integral_box_mul_eq_tsum`: Parseval against a continuous function.
* `ForMathlib.hasWeakDeriv_iff`: `HasWeakDeriv a f g ↔ ∀ n, ĝ(n) = 2πi nₐ f̂(n)`.
* `ForMathlib.hasWeakDerivMulti_iff`:
  `HasWeakDerivMulti α f g ↔ ∀ n, ĝ(n) = ∏ₐ (2πi nₐ)^{αₐ} f̂(n)`.
* `ForMathlib.hasWeakDerivMulti_iff_list`: the order of differentiation does not matter.
* `ForMathlib.HasWeakDeriv.unique`, `ForMathlib.HasWeakDerivMulti.unique`: uniqueness.
* `ForMathlib.hasWeakDerivMulti_single`, `ForMathlib.HasWeakDerivMulti.add_single`: agreement with
  iterated first-order weak derivatives.
-/

namespace ForMathlib

open MeasureTheory UnitAddTorus Complex
open scoped ContDiff ComplexConjugate

variable {d : Type*} [Fintype d]

/-! ## Box, projection, box Fourier coefficients -/

/-- The unit box `(0,1]^d`, a fundamental domain of `ℤ^d` in `ℝ^d`. -/
def torusBox (d : Type*) [Fintype d] : Set (d → ℝ) := {x | ∀ i, x i ∈ Set.Ioc 0 1}

/-- The projection `ℝ^d → (ℝ/ℤ)^d`. -/
def torusProj (x : d → ℝ) : UnitAddTorus d := fun i => (x i : UnitAddCircle)

/-- The Fourier coefficient `∫_box exp(-2πi n·x) φ(x) dx` of a function on `ℝ^d`, computed on the
unit box. For a function on the torus pulled back by `torusProj` it is `mFourierCoeff`
(`boxCoeff_comp_torusProj`). -/
noncomputable def boxCoeff (φ : (d → ℝ) → ℂ) (n : d → ℤ) : ℂ :=
  ∫ x in torusBox d, mFourier (-n) (torusProj x) * φ x

/-- `boxCoeff` of a pulled-back function is the torus Fourier coefficient. -/
theorem boxCoeff_comp_torusProj (F : UnitAddTorus d → ℂ) (n : d → ℤ) :
    boxCoeff (fun x => F (torusProj x)) n = mFourierCoeff F n := by
  have h := integral_torusMeasure_eq_box (fun t => mFourier (-n) t • F t)
  simp only [smul_eq_mul] at h
  exact h.symm

/-- The unit box is measurable. -/
theorem measurableSet_torusBox : MeasurableSet (torusBox d) :=
  MeasurableSet.univ_pi' (fun _ => measurableSet_Ioc)

/-- Continuous functions are integrable on the unit box. -/
theorem integrableOn_torusBox {ψ : (d → ℝ) → ℂ} (hψ : Continuous ψ) :
    IntegrableOn ψ (torusBox d) := by
  have hK : IsCompact (Set.pi Set.univ fun _ : d => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  refine (hψ.continuousOn.integrableOn_compact hK).mono_set ?_
  intro x hx i _
  exact Set.Ioc_subset_Icc_self (hx i)

/-- On the box, `torusProj` is the inverse of Mathlib's `measurableEquivPiIoc 0`. -/
private theorem torusProj_eq_symm {x : d → ℝ} (hx : x ∈ torusBox d) :
    torusProj x = (measurableEquivPiIoc (0 : d → ℝ)).symm ⟨x, by simpa [torusBox] using hx⟩ :=
  rfl

/-- The representative in the unit box of a point of the torus. -/
private noncomputable def boxRep (t : UnitAddTorus d) : d → ℝ :=
  (measurableEquivPiIoc (0 : d → ℝ) t).1

omit [Fintype d] in
private theorem measurable_boxRep : Measurable (boxRep (d := d)) :=
  measurable_subtype_coe.comp (measurableEquivPiIoc (0 : d → ℝ)).measurable

private theorem boxRep_mem (t : UnitAddTorus d) : boxRep t ∈ torusBox d := by
  intro i
  have h := (measurableEquivPiIoc (0 : d → ℝ) t).2 i
  simp only [Pi.zero_apply, zero_add] at h
  exact h

private theorem boxRep_torusProj {x : d → ℝ} (hx : x ∈ torusBox d) :
    boxRep (torusProj x) = x := by
  rw [torusProj_eq_symm hx, boxRep, MeasurableEquiv.apply_symm_apply]

/-- `∫_box f(x) e^{-2πi n·x} dx = f̂(n)` for `f ∈ L²(𝕋^d)`. -/
theorem integral_box_mul_mFourier (f : TorusL2 d) (n : d → ℤ) :
    ∫ x in torusBox d, f (torusProj x) * mFourier (-n) (torusProj x) = mFourierCoeff f n := by
  rw [← boxCoeff_comp_torusProj, boxCoeff]
  simp only [mul_comm]

/-- `exp(2πi n·x)` as a function on `ℝ^d`. -/
theorem mFourier_torusProj (n : d → ℤ) (x : d → ℝ) :
    mFourier n (torusProj x) = cexp (2 * Real.pi * I * ∑ i, (n i : ℂ) * (x i : ℂ)) :=
  mFourier_apply_coe n x

/-! ## Test functions and partial derivatives -/

variable [DecidableEq d]

/-- Test functions on the torus: smooth (`C^∞`) functions `ℝ^d → ℂ` that are `1`-periodic in each
coordinate. -/
def IsTorusTest (φ : (d → ℝ) → ℂ) : Prop :=
  ContDiff ℝ ∞ φ ∧ ∀ (i : d) (x : d → ℝ), φ (x + Pi.single i 1) = φ x

/-- The partial derivative `∂ₐφ(x) = Dφ(x) eₐ`. -/
noncomputable def pderiv (a : d) (φ : (d → ℝ) → ℂ) : (d → ℝ) → ℂ :=
  fun x => fderiv ℝ φ x (Pi.single a 1)

/-- The iterated partial derivative `∂_{a₁} ∂_{a₂} ⋯ ∂_{aₖ} φ` along the list `[a₁, …, aₖ]`. -/
noncomputable def pderivList : List d → ((d → ℝ) → ℂ) → (d → ℝ) → ℂ
  | [], φ => φ
  | a :: l, φ => pderiv a (pderivList l φ)

/-- Test functions are stable under partial derivatives. -/
theorem IsTorusTest.pderiv {φ : (d → ℝ) → ℂ} (hφ : IsTorusTest φ) (a : d) :
    IsTorusTest (pderiv a φ) := by
  refine ⟨(hφ.1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const, fun i x => ?_⟩
  have hfun : (fun y => φ (y + Pi.single i 1)) = φ := funext fun y => hφ.2 i y
  have h := fderiv_comp_add_right (𝕜 := ℝ) (f := φ) (x := x) (Pi.single i 1)
  rw [hfun] at h
  simp only [ForMathlib.pderiv, ← h]

/-- The linear form `x ↦ ∑ᵢ nᵢ xᵢ` on `ℝ^d`, with complex values. -/
private noncomputable def linCoord (n : d → ℤ) : (d → ℝ) →L[ℝ] ℂ :=
  ∑ i, (n i : ℂ) • (ofRealCLM.comp (ContinuousLinearMap.proj i))

omit [DecidableEq d] in
private theorem linCoord_apply (n : d → ℤ) (x : d → ℝ) :
    linCoord n x = ∑ i, (n i : ℂ) * (x i : ℂ) := by
  simp [linCoord]

private theorem linCoord_single (n : d → ℤ) (a : d) : linCoord n (Pi.single a 1) = n a := by
  rw [linCoord_apply, Finset.sum_eq_single a]
  · simp
  · intro b _ hb; simp [hb]
  · simp

omit [DecidableEq d] in
private theorem mFourier_torusProj_eq (n : d → ℤ) :
    (fun x => mFourier n (torusProj x)) = fun x => cexp (((2 * Real.pi * I) • linCoord n) x) := by
  funext x
  simp [mFourier_torusProj, linCoord_apply]

omit [DecidableEq d] in
private theorem hasFDerivAt_mFourier (n : d → ℤ) (x : d → ℝ) :
    HasFDerivAt (fun y => mFourier n (torusProj y))
      (mFourier n (torusProj x) • ((2 * Real.pi * I) • linCoord n)) x := by
  have h := (((2 * Real.pi * I) • linCoord n).hasFDerivAt (x := x)).cexp
  rw [← mFourier_torusProj_eq] at h
  convert h using 2
  exact congrFun (mFourier_torusProj_eq n) x

omit [Fintype d] in
/-- `torusProj` is invariant under the unit translations. -/
theorem torusProj_add_single (x : d → ℝ) (i : d) :
    torusProj (x + Pi.single i 1) = torusProj x := by
  funext j
  by_cases h : j = i
  · subst h; simp [torusProj]
  · simp [torusProj, h]

/-- Characters `x ↦ exp(2πi n·x)` are test functions. -/
theorem isTorusTest_mFourier (n : d → ℤ) : IsTorusTest fun x => mFourier n (torusProj x) := by
  refine ⟨?_, fun i x => by simp only [torusProj_add_single]⟩
  rw [mFourier_torusProj_eq]
  exact Complex.contDiff_exp.comp ((2 * Real.pi * I) • linCoord n).contDiff

/-- `∂ₐ exp(2πi n·x) = 2πi nₐ exp(2πi n·x)`. -/
theorem pderiv_mFourier (a : d) (n : d → ℤ) (x : d → ℝ) :
    pderiv a (fun y => mFourier n (torusProj y)) x =
      2 * Real.pi * I * (n a : ℂ) * mFourier n (torusProj x) := by
  rw [pderiv, (hasFDerivAt_mFourier n x).fderiv]
  simp only [smul_apply, linCoord_single, smul_eq_mul]
  ring

/-! ### Fubini in one coordinate and periodic integration by parts -/

/-- `ℝ^d ≃ ℝ × ℝ^{d ∖ {a}}`, splitting off the coordinate `a`. -/
private noncomputable def splitAt (a : d) : (d → ℝ) ≃ᵐ ℝ × ({i // ¬ i = a} → ℝ) :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : d => ℝ) (fun i => i = a)).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.funUnique {i // i = a} ℝ)
      (MeasurableEquiv.refl _))

private theorem measurePreserving_splitAt (a : d) :
    MeasurePreserving (splitAt a) (volume : Measure (d → ℝ))
      ((volume : Measure ℝ).prod (volume : Measure ({i // ¬ i = a} → ℝ))) := by
  have h1 := volume_preserving_piEquivPiSubtypeProd (fun _ : d => ℝ) (fun i => i = a)
  -- `Measure.pi` on `{i // i = a}` is built from two different `Fintype` instances here.
  have key : ∀ inst : Fintype {i // i = a}, MeasurePreserving
      (MeasurableEquiv.funUnique {i // i = a} ℝ) (@volume _ (@MeasureSpace.pi _ inst _ _))
        (volume : Measure ℝ) := by
    intro inst
    obtain rfl : inst = Unique.fintype := Subsingleton.elim _ _
    exact volume_preserving_funUnique _ _
  exact ((key _).prod (MeasurePreserving.id _)).comp h1

omit [Fintype d] in
private theorem splitAt_apply (a : d) (x : d → ℝ) :
    splitAt a x = (x a, fun i => x i.1) := by
  rfl

/-- Inserting the coordinate `a`. -/
private def joinAt (a : d) (t : ℝ) (z : {i // ¬ i = a} → ℝ) : d → ℝ :=
  fun i => if h : i = a then t else z ⟨i, h⟩

omit [Fintype d] in
private theorem splitAt_symm_apply (a : d) (t : ℝ) (z : {i // ¬ i = a} → ℝ) :
    (splitAt a).symm (t, z) = joinAt a t z := by
  apply (splitAt a).injective
  rw [MeasurableEquiv.apply_symm_apply, splitAt_apply]
  ext i
  · simp [joinAt]
  · simp [joinAt, i.2]

omit [Fintype d] in
private theorem joinAt_eq (a : d) (t : ℝ) (z : {i // ¬ i = a} → ℝ) :
    joinAt a t z = joinAt a 0 z + t • (Pi.single a 1 : d → ℝ) := by
  funext i
  by_cases h : i = a
  · subst h; simp [joinAt]
  · simp [joinAt, h]

private theorem torusBox_eq_preimage (a : d) :
    torusBox d = splitAt a ⁻¹' (Set.Ioc 0 1 ×ˢ {z | ∀ i, z i ∈ Set.Ioc 0 1}) := by
  ext x
  simp only [torusBox, Set.mem_ofPred_eq, Set.mem_preimage, splitAt_apply, Set.mem_prod]
  exact ⟨fun h => ⟨h a, fun i => h i.1⟩, fun h i => by
    by_cases hi : i = a
    · subst hi; exact h.1
    · exact h.2 ⟨i, hi⟩⟩

/-- The box integral of `∂ₐG` vanishes for `G` of class `C¹` and `1`-periodic in the coordinate
`a` (Fubini, then the fundamental theorem of calculus on each segment in direction `a`). -/
theorem integral_torusBox_pderiv_eq_zero {G : (d → ℝ) → ℂ} (hG : ContDiff ℝ 1 G) (a : d)
    (hper : ∀ x, G (x + Pi.single a 1) = G x) : ∫ x in torusBox d, pderiv a G x = 0 := by
  have hcont : Continuous (pderiv a G) :=
    (hG.continuous_fderiv one_ne_zero).clm_apply continuous_const
  set S₂ : Set ({i // ¬ i = a} → ℝ) := {z | ∀ i, z i ∈ Set.Ioc 0 1}
  set g : ℝ × ({i // ¬ i = a} → ℝ) → ℂ := fun p => pderiv a G ((splitAt a).symm p)
  have hmp := measurePreserving_splitAt a
  have h1 : ∫ x in torusBox d, pderiv a G x =
      ∫ p in Set.Ioc (0 : ℝ) 1 ×ˢ S₂, g p ∂(volume.prod volume) := by
    rw [torusBox_eq_preimage a, ← hmp.setIntegral_preimage_emb (splitAt a).measurableEmbedding]
    simp only [g, MeasurableEquiv.symm_apply_apply]
    rfl
  have hint : IntegrableOn g (Set.Ioc (0 : ℝ) 1 ×ˢ S₂) (volume.prod volume) := by
    rw [← hmp.integrableOn_comp_preimage (splitAt a).measurableEmbedding]
    have : g ∘ splitAt a = pderiv a G := by
      funext x; simp only [g, Function.comp_apply, MeasurableEquiv.symm_apply_apply]
    rw [this, ← torusBox_eq_preimage a]
    exact integrableOn_torusBox hcont
  have hL : ∀ (z : {i // ¬ i = a} → ℝ) (t : ℝ),
      HasDerivAt (fun t : ℝ => joinAt a 0 z + t • (Pi.single a 1 : d → ℝ)) (Pi.single a 1) t := by
    intro z t
    simpa using ((hasDerivAt_id t).smul_const (Pi.single a (1 : ℝ) : d → ℝ)).const_add
      (joinAt a 0 z)
  have hin : ∀ z, ∫ t in Set.Ioc (0 : ℝ) 1, g (t, z) = 0 := by
    intro z
    rw [← intervalIntegral.integral_of_le zero_le_one]
    have hg : ∀ t, g (t, z) = pderiv a G (joinAt a 0 z + t • (Pi.single a 1 : d → ℝ)) := by
      intro t
      simp only [g, splitAt_symm_apply]
      rw [joinAt_eq a t z]
    have hderiv : ∀ t, HasDerivAt (fun t => G (joinAt a 0 z + t • (Pi.single a 1 : d → ℝ)))
        (g (t, z)) t := by
      intro t
      rw [hg]
      exact ((hG.differentiable one_ne_zero)
        (joinAt a 0 z + t • (Pi.single a 1 : d → ℝ))).hasFDerivAt.comp_hasDerivAt t (hL z t)
    have hgc : Continuous fun t => g (t, z) := by
      rw [funext hg]
      exact hcont.comp (continuous_const.add (continuous_id.smul continuous_const))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
      (hgc.intervalIntegrable _ _)]
    simp [hper]
  rw [h1, ← Measure.prod_restrict, integral_prod_symm _ (by rwa [Measure.prod_restrict])]
  simp [hin]

/-- Integration by parts for a continuously differentiable function periodic in the
coordinate being differentiated. -/
theorem boxCoeff_pderiv_of_contDiff_one {φ : (d → ℝ) → ℂ} (hφ : ContDiff ℝ 1 φ)
    (a : d) (periodic : ∀ x, φ (x + Pi.single a 1) = φ x) (n : d → ℤ) :
    boxCoeff (pderiv a φ) n = 2 * Real.pi * I * (n a : ℂ) * boxCoeff φ n := by
  set E : (d → ℝ) → ℂ := fun x => mFourier (-n) (torusProj x) with hEdef
  have hE : IsTorusTest E := isTorusTest_mFourier (-n)
  have hEφ : ContDiff ℝ 1 (fun x => E x * φ x) := (hE.1.of_le (by simp)).mul hφ
  have hper : ∀ x, E (x + Pi.single a 1) * φ (x + Pi.single a 1) = E x * φ x := fun x => by
    rw [hE.2, periodic]
  have hzero := integral_torusBox_pderiv_eq_zero hEφ a hper
  have hpw : ∀ x, pderiv a (fun x => E x * φ x) x =
      E x * pderiv a φ x - 2 * Real.pi * I * (n a : ℂ) * (E x * φ x) := by
    intro x
    have hd := ((hE.1.differentiable (by simp)) x).hasFDerivAt.mul
      ((hφ.differentiable one_ne_zero) x).hasFDerivAt
    have hfun : (fun x => E x * φ x) = E * φ := rfl
    rw [pderiv, hfun, hd.fderiv]
    have h2 := pderiv_mFourier a (-n) x
    simp only [pderiv] at h2
    simp only [add_apply, smul_apply, smul_eq_mul, hEdef, h2, pderiv, Pi.neg_apply, Int.cast_neg]
    ring
  have hc1 : Continuous fun x => E x * pderiv a φ x :=
    hE.1.continuous.mul ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have hc2 : Continuous fun x => E x * φ x := hE.1.continuous.mul hφ.continuous
  simp only [hpw] at hzero
  rw [integral_sub (integrableOn_torusBox hc1)
    ((integrableOn_torusBox hc2).const_mul _), integral_const_mul, sub_eq_zero] at hzero
  simpa [boxCoeff, hEdef] using hzero

/-- Test functions are stable under iterated partial derivatives. -/
theorem IsTorusTest.pderivList {φ : (d → ℝ) → ℂ} (hφ : IsTorusTest φ) :
    ∀ l : List d, IsTorusTest (ForMathlib.pderivList l φ)
  | [] => hφ
  | a :: l => (IsTorusTest.pderivList hφ l).pderiv a

/-- **Integration by parts on the torus**: the box Fourier coefficient of `∂ₐφ` is `2πi nₐ` times
that of `φ`. -/
theorem boxCoeff_pderiv {φ : (d → ℝ) → ℂ} (hφ : IsTorusTest φ) (a : d) (n : d → ℤ) :
    boxCoeff (pderiv a φ) n = 2 * Real.pi * I * (n a : ℂ) * boxCoeff φ n :=
  boxCoeff_pderiv_of_contDiff_one (hφ.1.of_le (by simp)) a (hφ.2 a) n

/-- Iterated version of `boxCoeff_pderiv`. -/
theorem boxCoeff_pderivList {φ : (d → ℝ) → ℂ} (hφ : IsTorusTest φ) (l : List d) (n : d → ℤ) :
    boxCoeff (pderivList l φ) n =
      (l.map fun a => 2 * Real.pi * I * (n a : ℂ)).prod * boxCoeff φ n := by
  induction l with
  | nil => simp [pderivList]
  | cons a l ih =>
    simp only [pderivList]
    rw [boxCoeff_pderiv (hφ.pderivList l), ih]
    simp only [List.map_cons, List.prod_cons]
    ring

/-- `∂ₐ (c ψ) = c ∂ₐψ`. -/
theorem pderiv_const_mul {ψ : (d → ℝ) → ℂ} (hψ : IsTorusTest ψ) (a : d) (c : ℂ) (x : d → ℝ) :
    pderiv a (fun y => c * ψ y) x = c * pderiv a ψ x := by
  rw [pderiv, fderiv_const_mul ((hψ.1.differentiable (by simp)) x)]
  rfl

/-- `∂_{a₁} ⋯ ∂_{aₖ} exp(2πi n·x) = ∏ⱼ (2πi n_{aⱼ}) exp(2πi n·x)`. -/
theorem pderivList_mFourier (n : d → ℤ) (l : List d) (x : d → ℝ) :
    pderivList l (fun y => mFourier n (torusProj y)) x =
      (l.map fun a => 2 * Real.pi * I * (n a : ℂ)).prod * mFourier n (torusProj x) := by
  induction l generalizing x with
  | nil => simp [pderivList]
  | cons a l ih =>
    have hfun : pderivList l (fun y => mFourier n (torusProj y)) =
        fun y => (l.map fun a => 2 * Real.pi * I * (n a : ℂ)).prod * mFourier n (torusProj y) :=
      funext ih
    simp only [pderivList, hfun]
    rw [pderiv_const_mul (isTorusTest_mFourier n), pderiv_mFourier]
    simp only [List.map_cons, List.prod_cons]
    ring

omit [Fintype d] [DecidableEq d] in
/-- The symbol of `∂_{a₁} ⋯ ∂_{aₖ}` at `-n` is `(-1)^k` times that at `n`. -/
theorem list_prod_map_neg (l : List d) (n : d → ℤ) :
    (l.map fun a => 2 * Real.pi * I * (((-n) a : ℤ) : ℂ)).prod =
      (-1) ^ l.length * (l.map fun a => 2 * Real.pi * I * (n a : ℂ)).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.length_cons,
      pow_succ]
    simp only [Pi.neg_apply, Int.cast_neg]
    ring

omit [DecidableEq d] in
/-- **Parseval against a continuous function**: for `f ∈ L²(𝕋^d)` and `ψ` continuous on `ℝ^d`,
`∫_box f ψ = ∑ₙ ψ̂(-n) f̂(n)`. -/
theorem integral_box_mul_eq_tsum (f : TorusL2 d) {ψ : (d → ℝ) → ℂ} (hψ : Continuous ψ) :
    ∫ x in torusBox d, f (torusProj x) * ψ x = ∑' n, boxCoeff ψ (-n) * mFourierCoeff f n := by
  set Ψ : UnitAddTorus d → ℂ := fun t => ψ (boxRep t) with hΨ
  have hK : IsCompact (Set.pi Set.univ fun _ : d => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hψ.continuousOn
  have hbd : ∀ t, ‖conj (Ψ t)‖ ≤ C := fun t => by
    rw [RCLike.norm_conj]
    exact hC _ fun i _ => Set.Ioc_subset_Icc_self (boxRep_mem t i)
  have hmeas : AEStronglyMeasurable (fun t => conj (Ψ t)) (torusMeasure d) :=
    (continuous_conj.measurable.comp (hψ.measurable.comp measurable_boxRep)).aestronglyMeasurable
  have hmem : MemLp (fun t => conj (Ψ t)) 2 (torusMeasure d) :=
    MemLp.of_bound hmeas C (Filter.Eventually.of_forall hbd)
  obtain ⟨F, hFdef⟩ : ∃ F : TorusL2 d, F = hmem.toLp _ := ⟨_, rfl⟩
  have hFae : (F : UnitAddTorus d → ℂ) =ᵐ[torusMeasure d] fun t => conj (Ψ t) :=
    hFdef ▸ hmem.coeFn_toLp
  have hF : ∀ i, conj (mFourierCoeff F i) = boxCoeff ψ (-i) := by
    intro i
    rw [mFourierCoeff_congr_ae hFae, mFourierCoeff_conj, RCLike.conj_conj,
      ← boxCoeff_comp_torusProj]
    refine setIntegral_congr_fun measurableSet_torusBox fun x hx => ?_
    simp only [hΨ, boxRep_torusProj hx]
  have hP : HasSum (fun i => conj (mFourierCoeff F i) * mFourierCoeff f i)
      (∫ t, conj (F t) * f t ∂torusMeasure d) := hasSum_prod_mFourierCoeff F f
  simp only [hF] at hP
  rw [hP.tsum_eq]
  have h1 : ∫ t, conj (F t) * f t ∂torusMeasure d = ∫ t, Ψ t * f t ∂torusMeasure d := by
    refine integral_congr_ae (hFae.mono fun t ht => ?_)
    simp only [ht, RCLike.conj_conj]
  rw [h1, integral_torusMeasure_eq_box]
  refine setIntegral_congr_fun measurableSet_torusBox fun x hx => ?_
  change f (torusProj x) * ψ x = Ψ (torusProj x) * f (torusProj x)
  rw [hΨ]
  dsimp only
  rw [boxRep_torusProj hx, mul_comm]

/-! ## Weak derivatives -/

/-- `g` is the weak derivative `∂ₐf` of `f`: `∫_box f ∂ₐφ = -∫_box g φ` for every test function
`φ`. Here `f (torusProj x)` is the (a.e.-defined) `L²` function evaluated at the image of `x`. -/
def HasWeakDeriv (a : d) (f g : TorusL2 d) : Prop :=
  ∀ φ : (d → ℝ) → ℂ, IsTorusTest φ →
    ∫ x in torusBox d, f (torusProj x) * pderiv a φ x = -∫ x in torusBox d, g (torusProj x) * φ x

/-- `g` is the weak derivative `∂_{a₁} ⋯ ∂_{aₖ} f` along the list `l = [a₁, …, aₖ]`:
`∫_box f ∂_{a₁} ⋯ ∂_{aₖ} φ = (-1)^k ∫_box g φ` for every test function `φ`. -/
def HasWeakDerivList (l : List d) (f g : TorusL2 d) : Prop :=
  ∀ φ : (d → ℝ) → ℂ, IsTorusTest φ →
    ∫ x in torusBox d, f (torusProj x) * pderivList l φ x =
      (-1) ^ l.length * ∫ x in torusBox d, g (torusProj x) * φ x

/-- **Fourier characterization along a list**. -/
theorem hasWeakDerivList_iff (l : List d) (f g : TorusL2 d) :
    HasWeakDerivList l f g ↔ ∀ n, mFourierCoeff g n =
      (l.map fun a => 2 * Real.pi * I * (n a : ℂ)).prod * mFourierCoeff f n := by
  constructor
  · intro h n
    have h1 := h _ (isTorusTest_mFourier (-n))
    have hfun : pderivList l (fun y => mFourier (-n) (torusProj y)) =
        fun y => (l.map fun a => 2 * Real.pi * I * (((-n) a : ℤ) : ℂ)).prod *
          mFourier (-n) (torusProj y) := funext (pderivList_mFourier (-n) l)
    rw [hfun] at h1
    simp only [mul_left_comm _ (_ : ℂ) (mFourier (-n) _)] at h1
    rw [integral_const_mul, integral_box_mul_mFourier, integral_box_mul_mFourier,
      list_prod_map_neg] at h1
    have hne : ((-1 : ℂ) ^ l.length) ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [mul_assoc] at h1
    exact (mul_left_cancel₀ hne h1).symm
  · intro h φ hφ
    rw [integral_box_mul_eq_tsum f (hφ.pderivList l).1.continuous,
      integral_box_mul_eq_tsum g hφ.1.continuous, ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    rw [boxCoeff_pderivList hφ, list_prod_map_neg, h]
    ring

/-- `HasWeakDeriv a` is `HasWeakDerivList [a]`. -/
theorem hasWeakDeriv_iff_list (a : d) (f g : TorusL2 d) :
    HasWeakDeriv a f g ↔ HasWeakDerivList [a] f g := by
  simp only [HasWeakDeriv, HasWeakDerivList, pderivList, List.length_singleton, pow_one,
    neg_one_mul]

/-- **Fourier characterization of weak derivatives**: `g = ∂ₐf` weakly iff `ĝ(n) = 2πi nₐ f̂(n)`. -/
theorem hasWeakDeriv_iff (a : d) (f g : TorusL2 d) :
    HasWeakDeriv a f g ↔
      ∀ n, mFourierCoeff g n = 2 * Real.pi * I * (n a : ℂ) * mFourierCoeff f n := by
  rw [hasWeakDeriv_iff_list, hasWeakDerivList_iff]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]

/-- Weak derivatives are unique. -/
theorem HasWeakDeriv.unique {a : d} {f g g' : TorusL2 d} (h : HasWeakDeriv a f g)
    (h' : HasWeakDeriv a f g') : g = g' := by
  rw [hasWeakDeriv_iff] at h h'
  exact eq_of_mFourierCoeff_eq fun n => by rw [h, h']

/-- The list of directions of a multi-index `α : d → ℕ`: each `a` repeated `α a` times (in the
order of `Finset.univ.toList`; the order is irrelevant by `hasWeakDerivMulti_iff_list`). -/
noncomputable def multiIndexList (α : d → ℕ) : List d :=
  Finset.univ.toList.flatMap fun a => List.replicate (α a) a

/-- Each direction `a` occurs `α a` times in `multiIndexList α`. -/
theorem count_multiIndexList (α : d → ℕ) (a : d) : (multiIndexList α).count a = α a := by
  simp [multiIndexList, List.count_flatMap, List.count_replicate]

/-- A product over a list with `α a` copies of each `a` is `∏ₐ c(a)^{α a}`. -/
theorem list_prod_map_eq_prod_pow (l : List d) (α : d → ℕ) (hl : ∀ a, l.count a = α a)
    (c : d → ℂ) : (l.map c).prod = ∏ a, c a ^ α a := by
  rw [Finset.prod_list_map_count]
  refine (Finset.prod_subset (Finset.subset_univ l.toFinset) fun a _ ha => ?_).trans
    (Finset.prod_congr rfl fun a _ => by rw [hl a])
  rw [List.count_eq_zero_of_not_mem (by simpa using ha), pow_zero]

/-- **Definition of the multi-index weak derivative** (textbook form): `g = ∂^α f` weakly iff
`∫_box f ∂^α φ = (-1)^{|α|} ∫_box g φ` for every test function `φ`, where `∂^α φ` differentiates
`α a` times in each direction `a` (`pderivList (multiIndexList α)`). Equivalent to the Fourier
condition `ĝ(n) = ∏ₐ (2πi nₐ)^{αₐ} f̂(n)` (`hasWeakDerivMulti_iff`). It does *not* require the
intermediate derivatives `∂^β f`, `β ≤ α`, to lie in `L²`. -/
def HasWeakDerivMulti (α : d → ℕ) (f g : TorusL2 d) : Prop :=
  HasWeakDerivList (multiIndexList α) f g

/-- **Fourier characterization of multi-index weak derivatives**:
`g = ∂^α f` weakly iff `ĝ(n) = ∏ₐ (2πi nₐ)^{αₐ} f̂(n)`. -/
theorem hasWeakDerivMulti_iff (α : d → ℕ) (f g : TorusL2 d) :
    HasWeakDerivMulti α f g ↔ ∀ n, mFourierCoeff g n =
      (∏ a, (2 * Real.pi * I * (n a : ℂ)) ^ α a) * mFourierCoeff f n := by
  rw [HasWeakDerivMulti, hasWeakDerivList_iff]
  simp only [list_prod_map_eq_prod_pow _ α (count_multiIndexList α)]

/-- The order of differentiation is irrelevant: any list with `α a` copies of each `a` defines the
same weak derivative as `multiIndexList α`. -/
theorem hasWeakDerivMulti_iff_list (α : d → ℕ) (l : List d) (hl : ∀ a, l.count a = α a)
    (f g : TorusL2 d) : HasWeakDerivMulti α f g ↔ HasWeakDerivList l f g := by
  rw [hasWeakDerivMulti_iff, hasWeakDerivList_iff]
  simp only [list_prod_map_eq_prod_pow _ α hl]

/-- Multi-index weak derivatives are unique. -/
theorem HasWeakDerivMulti.unique {α : d → ℕ} {f g g' : TorusL2 d} (h : HasWeakDerivMulti α f g)
    (h' : HasWeakDerivMulti α f g') : g = g' := by
  rw [hasWeakDerivMulti_iff] at h h'
  exact eq_of_mFourierCoeff_eq fun n => by rw [h, h']

/-- The zeroth weak derivative is the function itself. -/
theorem hasWeakDerivMulti_zero (f g : TorusL2 d) : HasWeakDerivMulti 0 f g ↔ g = f := by
  rw [hasWeakDerivMulti_iff]
  simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, one_mul]
  exact ⟨fun h => eq_of_mFourierCoeff_eq h, fun h n => by rw [h]⟩

/-- `∏_b c(b)^{(eₐ)_b} = c(a)`. -/
theorem prod_pow_single (a : d) (c : d → ℂ) : ∏ b, c b ^ (Pi.single a 1 : d → ℕ) b = c a := by
  rw [Finset.prod_eq_single a]
  · simp
  · intro b _ hb; simp [hb]
  · simp

/-- A first-order multi-index derivative is a weak partial derivative. -/
theorem hasWeakDerivMulti_single (a : d) (f g : TorusL2 d) :
    HasWeakDerivMulti (Pi.single a 1) f g ↔ HasWeakDeriv a f g := by
  rw [hasWeakDerivMulti_iff, hasWeakDeriv_iff]
  simp only [prod_pow_single a (fun b => 2 * Real.pi * I * ((_ : d → ℤ) b : ℂ))]

/-- Iterating: if `g = ∂^α f` and `h = ∂ₐ g` weakly, then `h = ∂^{α + eₐ} f` weakly. (The converse
fails in general: `∂^{α+eₐ} f ∈ L²` does not force `∂^α f ∈ L²`.) -/
theorem HasWeakDerivMulti.add_single {α : d → ℕ} {a : d} {f g h : TorusL2 d}
    (hg : HasWeakDerivMulti α f g) (hh : HasWeakDeriv a g h) :
    HasWeakDerivMulti (α + Pi.single a 1) f h := by
  rw [hasWeakDerivMulti_iff] at hg ⊢
  rw [hasWeakDeriv_iff] at hh
  intro n
  rw [hh, hg]
  simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib,
    prod_pow_single a (fun b => 2 * Real.pi * I * (n b : ℂ))]
  ring

end ForMathlib
