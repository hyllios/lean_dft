/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.Finite.Riesz
import QM.Finite.Evolution

/-!
# Hellmann–Feynman derivatives for isolated eigenvalues

Projecting a given eigenvector onto the nearby eigenspaces and normalizing it
gives a local smooth choice of eigenvector. The energy derivative therefore
requires only the continuity and spectral separation of the eigenvalue branch.

## Main results

* `exists_local_eigenvector_of_gap` gives a local normalized C² eigenvector
  branch through any specified unit vector in the eigenspace.
* `hellmann_feynman_of_gap` computes the derivative of the eigenvalue.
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

end QM.Finite
