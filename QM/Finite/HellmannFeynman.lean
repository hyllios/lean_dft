/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.Finite.Riesz
import QM.Finite.Evolution
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Hellmann–Feynman derivatives for isolated eigenvalues

Projecting a given eigenvector onto the nearby eigenspaces and normalizing it
gives a local smooth choice of eigenvector. The energy derivative therefore
requires only the continuity and spectral separation of the eigenvalue branch.
For an analytic family, simplicity at a single parameter value suffices to
construct a local analytic branch and prove a uniform local spectral gap.

## Main results

* `exists_local_eigenvector_of_gap` gives a local normalized C² eigenvector
  branch through any specified unit vector in the eigenspace.
* `hellmann_feynman_of_gap` computes the derivative of the eigenvalue.
* `analytic_eigenpair_of_simple` constructs the analytic eigenpair and gives
  the Hellmann–Feynman derivative in all parameter directions.
-/

namespace QM.Finite

open Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [FiniteDimensional ℂ E] {H : ℝ → E →L[ℂ] E} {Ev : ℝ → ℝ} {g t : ℝ} {u : E}

/-- A continuous, uniformly isolated eigenvalue of a C² self-adjoint family
admits a local C² unit eigenvector through each specified unit eigenvector. -/
theorem exists_local_eigenvector_of_gap (hH : ContDiff ℝ 2 H)
    (hsa : ∀ s, IsSelfAdjoint (H s)) (hEv : Continuous Ev) (hg : 0 < g)
    (hgap : ∀ s (e : ℝ) (v : E), v ≠ 0 → H s v = (e : ℂ) • v →
      e = Ev s ∨ g ≤ |e - Ev s|)
    (hu : ‖u‖ = 1) (heu : H t u = (Ev t : ℂ) • u) :
    ∃ ψ : ℝ → E, ψ t = u ∧ ∀ᶠ s in 𝓝 t,
      ContDiffAt ℝ 2 ψ s ∧ ‖ψ s‖ = 1 ∧ H s (ψ s) = (Ev s : ℂ) • ψ s := by
  let v := fun s => eigenproj H Ev s u
  have hv : ContDiff ℝ 2 v :=
    ((ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ).contDiff.comp
      (contDiff_eigenproj hH hsa hEv hg hgap)).clm_apply contDiff_const
  have hvt : v t = u := by
    apply Submodule.starProjection_eq_self_iff.mpr
    apply LinearMap.mem_ker.mpr
    change H t u - (Ev t : ℂ) • u = 0
    exact sub_eq_zero.mpr heu
  have hn : ‖v t‖ ≠ 0 := by simp [hvt, hu]
  refine ⟨fun s => ‖v s‖⁻¹ • v s, by simp [hvt, hu], ?_⟩
  filter_upwards [hv.continuous.norm.continuousAt.eventually_ne hn] with s hs
  have heig : H s (v s) = (Ev s : ℂ) • v s :=
    DFunLike.congr_fun (mul_eigenproj H Ev s) u
  refine ⟨((hv.contDiffAt.norm ℂ (norm_ne_zero_iff.mp hs)).inv hs).smul hv.contDiffAt, ?_, ?_⟩
  · simp [norm_smul, hs]
  · change ((H s).restrictScalars ℝ) (‖v s‖⁻¹ • v s) = _
    rw [map_smul]
    change ‖v s‖⁻¹ • H s (v s) = _
    rw [heig, smul_comm (‖v s‖⁻¹ : ℝ) (Ev s : ℂ)]

/-- The Hellmann–Feynman derivative at a uniformly isolated eigenvalue. The formula
holds for each unit eigenvector in the eigenspace, including at multiplicity greater than one. -/
theorem hellmann_feynman_of_gap (hH : ContDiff ℝ 2 H)
    (hsa : ∀ s, IsSelfAdjoint (H s)) (hEv : Continuous Ev) (hg : 0 < g)
    (hgap : ∀ s (e : ℝ) (v : E), v ≠ 0 → H s v = (e : ℂ) • v →
      e = Ev s ∨ g ≤ |e - Ev s|)
    (hu : ‖u‖ = 1) (heu : H t u = (Ev t : ℂ) • u) :
    HasDerivAt Ev (inner ℂ u ((deriv H t) u)).re t := by
  obtain ⟨ψ, hψ, hlocal⟩ := exists_local_eigenvector_of_gap hH hsa hEv hg hgap hu heu
  have dψ := (hlocal.self_of_nhds.1.differentiableAt (by decide)).hasDerivAt
  have dH := (hH.differentiable (by decide) t).hasDerivAt
  have d := dψ.inner ℂ (hasDerivAt_apply dH dψ)
  have hunit : (fun s => inner ℂ (ψ s) (ψ s)) =ᶠ[𝓝 t] fun _ => 1 :=
    hlocal.mono fun _ hs => inner_self_eq_one_of_norm_eq_one hs.2.1
  have hz := (dψ.inner ℂ dψ).unique ((hasDerivAt_const t (1 : ℂ)).congr_of_eventuallyEq hunit)
  rw [hψ] at hz
  have hsym : inner ℂ u (H t (deriv ψ t)) = inner ℂ (H t u) (deriv ψ t) :=
    ((hsa t).isSymmetric u (deriv ψ t)).symm
  rw [hψ, inner_add_right, hsym, heu,
    inner_smul_left, inner_smul_right, Complex.conj_ofReal, add_assoc,
    ← mul_add, hz, mul_zero, add_zero] at d
  apply (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t d).congr_of_eventuallyEq
  filter_upwards [hlocal] with s hs
  change Ev s = (inner ℂ (ψ s) (H s (ψ s))).re
  rw [hs.2.2, inner_smul_right, inner_self_eq_one_of_norm_eq_one hs.2.1, mul_one,
    Complex.ofReal_re]

/-! ### Analytic perturbation at a single simple eigenvalue -/

section Analytic
open scoped ContDiff

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {A : X → E →L[ℂ] E} {x : X} {e : ℝ}

omit [CompleteSpace E] [FiniteDimensional ℂ E] in
private lemma residual_derivative {z : X → ℂ} {w : X → E}
    (hA : DifferentiableAt ℝ A x) (hz : DifferentiableAt ℝ z x)
    (hw : DifferentiableAt ℝ w x) (v : X) :
    fderiv ℝ (fun y => A y (w y) - z y • w y) x v =
      (A x (fderiv ℝ w x v) + fderiv ℝ A x v (w x)) -
        (z x • fderiv ℝ w x v + fderiv ℝ z x v • w x) := by
  have hr := (ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ).hasFDerivAt.comp x hA.hasFDerivAt
  have hd := (hr.clm_apply hw.hasFDerivAt).sub (hz.hasFDerivAt.smul hw.hasFDerivAt)
  exact DFunLike.congr_fun hd.fderiv v

-- Keep the parameter, fix the component along u and set the eigenvalue residual to zero.
private noncomputable def eigenSystem (A : X → E →L[ℂ] E) (u : E)
    (p : X × ℂ × E) : X × ℂ × E :=
  (p.1, inner ℂ u p.2.2, A p.1 p.2.2 - p.2.1 • p.2.2)

omit [FiniteDimensional ℂ E] in
private lemma eigenSystem_analytic (ha : AnalyticAt ℝ A x) :
    AnalyticAt ℝ (eigenSystem A u) (x, (e : ℂ), u) := by
  let p := (x, (e : ℂ), u)
  have ht : ContDiffAt ℝ ω (@Prod.fst X (ℂ × E)) p := by fun_prop
  have hz : ContDiffAt ℝ ω (fun q : X × ℂ × E => q.2.1) p := by fun_prop
  have hw : ContDiffAt ℝ ω (fun q : X × ℂ × E => q.2.2) p := by fun_prop
  have h := (ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ).contDiff.contDiffAt.comp p
    (ha.contDiffAt.comp p ht)
  exact (ht.prodMk (((contDiffAt_const (c := u)).inner ℂ hw).prodMk
    ((h.clm_apply hw).sub (hz.smul hw)))).analyticAt

omit [FiniteDimensional ℂ E] [CompleteSpace E] in
private lemma eigenSystem_derivative (ha : AnalyticAt ℝ A x) (t₀ : ℂ) (w₀ : E)
    (v : X) (a : ℂ) (b : E) :
    fderiv ℝ (eigenSystem A u) (x, t₀, w₀) (v, a, b) =
      (v, inner ℂ u b, (A x b + fderiv ℝ A x v w₀) - (t₀ • b + a • w₀)) := by
  let p := (x, t₀, w₀)
  let t := ContinuousLinearMap.fst ℝ X (ℂ × E)
  let m := ContinuousLinearMap.snd ℝ X (ℂ × E)
  let z := (ContinuousLinearMap.fst ℝ ℂ E).comp m
  let w := (ContinuousLinearMap.snd ℝ ℂ E).comp m
  let l := ((innerSL ℂ u).restrictScalars ℝ).comp w
  have hA := ha.differentiableAt.hasFDerivAt.comp p t.hasFDerivAt
  have hr := (ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ).hasFDerivAt.comp p hA
  have res := (hr.clm_apply w.hasFDerivAt).sub (z.hasFDerivAt.smul w.hasFDerivAt)
  have hd := t.hasFDerivAt.prodMk (l.hasFDerivAt.prodMk res)
  exact DFunLike.congr_fun hd.fderiv (v, a, b)

omit [FiniteDimensional ℂ E] in
private lemma eigenSystem_injective (ha : AnalyticAt ℝ A x) (hs : IsSelfAdjoint (A x))
    (hu : ‖u‖ = 1) (he : A x u = (e : ℂ) • u)
    (simple : ∀ w, A x w = (e : ℂ) • w → ∃ c : ℂ, w = c • u) :
    Function.Injective (fderiv ℝ (eigenSystem A u) (x, (e : ℂ), u)) := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨v, a, b⟩ h
  rw [eigenSystem_derivative ha] at h
  change (_, _, _) = (0, 0, 0) at h
  obtain ⟨rfl, hb, hv⟩ := Prod.mk.inj h |>.imp_right Prod.mk.inj
  simp only [map_zero, zero_apply, add_zero, sub_eq_zero] at hv
  have hi := hs.isSymmetric u b
  change inner ℂ (A x u) b = inner ℂ u (A x b) at hi
  rw [he, hv, inner_add_right, inner_smul_left, inner_smul_right, inner_smul_right,
    hb, inner_self_eq_one_of_norm_eq_one hu] at hi
  have hzero : a = 0 := by simpa using hi.symm
  subst a
  rw [zero_smul, add_zero] at hv
  obtain ⟨c, rfl⟩ := simple b hv
  rw [inner_smul_right, inner_self_eq_one_of_norm_eq_one hu, mul_one] at hb
  simp [hb]

variable [FiniteDimensional ℝ X]

-- The normalized component is nonzero, so the resulting vector cannot vanish.
private lemma local_eigenpair (ha : AnalyticAt ℝ A x) (hs : IsSelfAdjoint (A x))
    (hu : ‖u‖ = 1) (he : A x u = (e : ℂ) • u)
    (simple : ∀ w, A x w = (e : ℂ) • w → ∃ c : ℂ, w = c • u) :
    ∃ (z : X → ℂ) (w : X → E), z x = e ∧ w x = u ∧
      AnalyticAt ℝ z x ∧ AnalyticAt ℝ w x ∧
      ∀ᶠ y in 𝓝 x, inner ℂ u (w y) = 1 ∧ A y (w y) = z y • w y := by
  let : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  let : CompleteSpace X := FiniteDimensional.completeSpace ℝ X
  let p := (x, (e : ℂ), u)
  let F := eigenSystem A u
  let L := (fderiv ℝ F p).toLinearMap
  have hi : Function.Injective L := eigenSystem_injective ha hs hu he simple
  let iso := LinearEquiv.ofBijective L ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩
  let T := iso.toContinuousLinearEquiv
  have df : HasFDerivAt F T.toContinuousLinearMap p :=
    (eigenSystem_analytic ha).differentiableAt.hasFDerivAt
  have cf : ContDiffAt ℝ ω F p := (eigenSystem_analytic ha).contDiffAt
  let g := cf.localInverse df (by decide)
  let path := fun y : X => (y, (1 : ℂ), (0 : E))
  have cp : ContDiffAt ℝ ω path x := by unfold path; fun_prop
  have fp : F p = path x := by
    simp [F, eigenSystem, p, path, he, hu]
  have cg : ContDiffAt ℝ ω g (path x) := fp ▸ cf.to_localInverse df (by decide)
  have gp : g (path x) = p := by rw [← fp]; exact cf.localInverse_apply_image df (by decide)
  have right : ∀ᶠ q in 𝓝 (path x), F (g q) = q :=
    fp ▸ (cf.hasStrictFDerivAt df (by decide)).eventually_right_inverse
  have cb := cg.comp x cp
  refine ⟨fun y => (g (path y)).2.1, fun y => (g (path y)).2.2, by simp only [gp, p],
    by simp only [gp, p], cb.snd.fst.analyticAt, cb.snd.snd.analyticAt, ?_⟩
  filter_upwards [cp.continuousAt.eventually right] with y hy
  obtain ⟨ht, hn, hr⟩ := Prod.mk.inj hy |>.imp_right Prod.mk.inj
  change (g (path y)).1 = y at ht
  change inner ℂ u (g (path y)).2.2 = 1 at hn
  change A (g (path y)).1 (g (path y)).2.2 - (g (path y)).2.1 • (g (path y)).2.2 = 0 at hr
  rw [ht] at hr
  exact ⟨hn, sub_eq_zero.mp hr⟩

omit [FiniteDimensional ℝ X] [FiniteDimensional ℂ E] in
private lemma energy_derivative {w : X → E} {energy : X → ℝ}
    (ha : DifferentiableAt ℝ A x) (hs : IsSelfAdjoint (A x))
    (hw : DifferentiableAt ℝ w x) (hn : ‖w x‖ = 1) (de : DifferentiableAt ℝ energy x)
    (eig : ∀ᶠ y in 𝓝 x, A y (w y) = (energy y : ℂ) • w y) (v : X) :
    fderiv ℝ energy x v = (inner ℂ (w x) (fderiv ℝ A x v (w x))).re := by
  let z := fun y => (energy y : ℂ)
  have dz : HasFDerivAt z (Complex.ofRealCLM.comp (fderiv ℝ energy x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x de.hasFDerivAt
  have heq : (fun y => A y (w y) - z y • w y) =ᶠ[𝓝 x] fun _ => 0 :=
    eig.mono fun _ hy => sub_eq_zero.mpr hy
  have h := residual_derivative ha dz.differentiableAt hw v
  rw [heq.fderiv_eq, fderiv_const_apply, zero_apply, dz.fderiv] at h
  have hd := sub_eq_zero.mp h.symm
  have hproj := congrArg (inner ℂ (w x)) hd
  have sym : inner ℂ (w x) (A x (fderiv ℝ w x v)) =
      inner ℂ (A x (w x)) (fderiv ℝ w x v) :=
    (hs.isSymmetric _ _).symm
  rw [inner_add_right, sym, eig.self_of_nhds, inner_smul_left, Complex.conj_ofReal,
    inner_add_right, inner_smul_right, inner_smul_right, inner_self_eq_one_of_norm_eq_one hn,
    mul_one] at hproj
  exact congrArg Complex.re (add_left_cancel hproj).symm

-- Injectivity also rules out any second eigenvector at a nearby energy.
omit [FiniteDimensional ℝ X] [FiniteDimensional ℂ E] [CompleteSpace E] in
private lemma isolated_of_injective {z r : ℂ} {w b : E} (ha : AnalyticAt ℝ A x)
    (hi : Function.Injective (fderiv ℝ (eigenSystem A u) (x, r, w)))
    (hn : inner ℂ u w = 1) (hw : A x w = z • w)
    (hb : b ≠ 0) (hr : A x b = r • b) :
    r = z ∧ ∃ c : ℂ, b = c • w := by
  let c := inner ℂ u b
  have heq : ((0 : X), (0 : ℂ), b) = (0, c * (z - r), c • w) := by
    apply hi
    rw [eigenSystem_derivative ha, eigenSystem_derivative ha, map_zero, zero_apply,
      add_zero, add_zero, zero_smul, add_zero, hr, sub_self, inner_smul_right, hn, mul_one,
      map_smul, hw, smul_smul, smul_smul, ← add_smul]
    rw [show r * c + c * (z - r) = c * z by ring, sub_self]
  obtain ⟨_, hc, hb'⟩ := Prod.mk.inj heq |>.imp_right Prod.mk.inj
  have hne : c ≠ 0 := fun h => hb (hb'.trans (by rw [h, zero_smul]))
  exact ⟨(sub_eq_zero.mp ((mul_eq_zero.mp hc.symm).resolve_left hne)).symm, c, hb'⟩

private lemma local_isolation (ha : AnalyticAt ℝ A x) (hs : IsSelfAdjoint (A x))
    (hu : ‖u‖ = 1) (he : A x u = (e : ℂ) • u)
    (simple : ∀ w, A x w = (e : ℂ) • w → ∃ c : ℂ, w = c • u)
    {z : X → ℂ} {w : X → E} (hz : z x = e) (hw : w x = u)
    (cz : ContinuousAt z x) (cw : ContinuousAt w x) :
    ∃ g > (0 : ℝ), ∀ᶠ y in 𝓝 x, ∀ r : ℂ, ‖r - z y‖ < g →
      Function.Injective (fderiv ℝ (eigenSystem A u) (y, r, w y)) := by
  let : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  let : CompleteSpace X := FiniteDimensional.completeSpace ℝ X
  let p := fun q : X × ℂ => (q.1, q.2 + z q.1, w q.1)
  have cp : ContinuousAt p (x, 0) :=
    continuousAt_fst.prodMk ((continuousAt_snd.add (cz.comp continuousAt_fst)).prodMk
      (cw.comp continuousAt_fst))
  have af : AnalyticAt ℝ (eigenSystem A u) (p (x, 0)) := by
    simpa [p, hz, hw] using (eigenSystem_analytic (e := e) (u := u) ha)
  have hi : Function.Injective (fderiv ℝ (eigenSystem A u) (p (x, 0))) := by
    simpa [p, hz, hw] using (eigenSystem_injective ha hs hu he simple)
  have hn : ∀ᶠ q in 𝓝 (x, (0 : ℂ)), Function.Injective (fderiv ℝ (eigenSystem A u) (p q)) :=
    (af.fderiv.continuousAt.comp cp).eventually (ContinuousLinearMap.isOpen_injective.mem_nhds hi)
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp hn
  obtain ⟨g, hg, hball⟩ := Metric.mem_nhds_iff.mp hV
  refine ⟨g, hg, ?_⟩
  filter_upwards [hU] with y hy
  intro r hr
  have h := hUV (a := (y, r - z y)) ⟨hy, hball (by simpa [Metric.mem_ball] using hr)⟩
  change Function.Injective (fderiv ℝ (eigenSystem A u) (y, r - z y + z y, w y)) at h
  rwa [sub_add_cancel] at h

/-- Analytic perturbation of a simple eigenvalue. Only a unit eigenvector and
simplicity at the reference point are needed. The derivative formula holds
throughout a neighbourhood, where the eigenvalue stays simple and separated
from the rest of the spectrum by a uniform positive gap. -/
theorem analytic_eigenpair_of_simple (ha : AnalyticAt ℝ A x)
    (hs : ∀ᶠ y in 𝓝 x, IsSelfAdjoint (A y)) (hu : ‖u‖ = 1) (he : A x u = (e : ℂ) • u)
    (simple : ∀ w, A x w = (e : ℂ) • w → ∃ c : ℂ, w = c • u) :
    ∃ (energy : X → ℝ) (ψ : X → E), energy x = e ∧ ψ x = u ∧
      ∃ g > (0 : ℝ), ∀ᶠ y in 𝓝 x, AnalyticAt ℝ energy y ∧ AnalyticAt ℝ ψ y ∧ ‖ψ y‖ = 1 ∧
        A y (ψ y) = (energy y : ℂ) • ψ y ∧
        (∀ v, fderiv ℝ energy y v = (inner ℂ (ψ y) (fderiv ℝ A y v (ψ y))).re) ∧
        ∀ (r : ℝ) (b : E), b ≠ 0 → A y b = (r : ℂ) • b → |r - energy y| < g →
          r = energy y ∧ ∃ c : ℂ, b = c • ψ y := by
  obtain ⟨z, w, hz, hw, az, aw, hlocal⟩ := local_eigenpair ha hs.self_of_nhds hu he simple
  let energy := fun y => (z y).re
  let ψ := fun y => ‖w y‖⁻¹ • w y
  have ae : AnalyticAt ℝ energy x := Complex.reCLM.analyticAt _ |>.comp az
  have ap : AnalyticAt ℝ ψ x := by
    have cw : ContDiffAt ℝ ω w x := aw.contDiffAt
    have hn : ‖w x‖ ≠ 0 := by simp [hw, hu]
    exact (((cw.norm ℂ (norm_ne_zero_iff.mp hn)).inv hn).smul cw).analyticAt
  obtain ⟨g, hg, hi⟩ := local_isolation ha hs.self_of_nhds hu he simple hz hw
    az.continuousAt aw.continuousAt
  have eq : ∀ᶠ y in 𝓝 x, ‖ψ y‖ = 1 ∧ A y (ψ y) = (energy y : ℂ) • ψ y ∧
      (energy y : ℂ) = z y := by
    filter_upwards [hlocal, hs] with y hy hsy
    have hne : w y ≠ 0 := fun h => by simpa [h] using hy.1
    have hreal : (energy y : ℂ) = z y := Complex.conj_eq_iff_re.mp
      (hsy.isSymmetric.conj_eigenvalue_eq_self
        (Module.End.hasEigenvalue_of_hasEigenvector
          (Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr hy.2, hne⟩)))
    refine ⟨?_, ?_, hreal⟩
    · simp [ψ, norm_smul, norm_ne_zero_iff.mpr hne]
    · change ((A y).restrictScalars ℝ) (‖w y‖⁻¹ • w y) = _
      rw [map_smul]
      change ‖w y‖⁻¹ • A y (w y) = _
      rw [hreal, hy.2, smul_comm (‖w y‖⁻¹ : ℝ) (z y)]
  refine ⟨energy, ψ, by simp [energy, hz], by simp [ψ, hw, hu], g, hg, ?_⟩
  filter_upwards [ha.eventually_analyticAt, hs, ae.eventually_analyticAt,
    ap.eventually_analyticAt, eq.eventually_nhds, hlocal, hi] with y ay sy ey py hy hw' hiy
  obtain ⟨hn, heig, hreal⟩ := hy.self_of_nhds
  refine ⟨ey, py, hn, heig, energy_derivative ay.differentiableAt sy py.differentiableAt hn
    ey.differentiableAt (hy.mono fun _ h => h.2.1), ?_⟩
  intro r b hb hr hnear
  have hclose : ‖(r : ℂ) - z y‖ < g := by
    rw [← hreal, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact hnear
  obtain ⟨hr', c, rfl⟩ := isolated_of_injective ay (hiy _ hclose) hw'.1 hw'.2 hb hr
  have hne : w y ≠ 0 := fun h => by simpa [h] using hw'.1
  refine ⟨Complex.ofReal_injective (hr'.trans hreal.symm), c * (‖w y‖ : ℂ), ?_⟩
  unfold ψ
  rw [mul_smul, Complex.coe_smul, smul_inv_smul₀ (norm_ne_zero_iff.mpr hne)]

end Analytic

end QM.Finite
