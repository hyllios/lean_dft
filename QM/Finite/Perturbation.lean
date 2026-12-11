/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.Finite.Gibbs
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Rayleigh--Schrödinger coefficients of a simple eigenbranch

## Main results

* `groundEnergy_perturbation` gives the first two derivatives of the lowest energy.
* `simpleEigenbranch_quadratic` computes the curvature from a differentiable,
  intermediately normalized eigenvector in the unperturbed eigenbasis.
-/

namespace QM.Finite

open Matrix Filter Topology

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- For an eigenvector branch with reference component one, the reference row gives the
energy. Its curvature involves only the first derivatives of the other components. -/
theorem simpleEigenbranch_quadratic (E : d → ℝ) (o : d) (W : Matrix d d ℂ)
    (hW : W.IsHermitian) (hgap : ∀ i, i ≠ o → E i ≠ E o)
    (u : ℝ → d → ℂ) (e : ℝ → ℂ)
    (hu : ∀ i, ContDiffAt ℝ 1 (fun t => u t i) 0)
    (hzero : ∀ i, u 0 i = (Pi.single o 1 : d → ℂ) i)
    (hn : ∀ᶠ t in 𝓝 0, u t o = 1)
    (he : ∀ᶠ t in 𝓝 0, ∀ i, (E i : ℂ) * u t i + (t : ℂ) * (W *ᵥ u t) i = e t * u t i) :
    DifferentiableAt ℝ (deriv e) 0 ∧ deriv e 0 = W o o ∧ deriv (deriv e) 0 / 2 =
      -∑ i ∈ Finset.univ.erase o, (‖W i o‖ ^ 2 : ℝ) / ((E i : ℂ) - E o) := by
  let v := fun i => deriv (fun t => u t i) 0
  have du (i) : HasDerivAt (fun t => u t i) (v i) 0 :=
    ((hu i).differentiableAt (by decide)).hasDerivAt
  have row (i) : HasDerivAt (fun t => (W *ᵥ u t) i) ((W *ᵥ v) i) 0 :=
    HasDerivAt.fun_sum fun j _ => (du j).const_mul _
  have u0 : u 0 = Pi.single o 1 := funext hzero
  have rw0 (i) : (W *ᵥ u 0) i = W i o := by rw [u0]; simp [mulVec, dotProduct, Pi.single_apply]
  have eg : e =ᶠ[𝓝 0] fun t => (E o : ℂ) + (t : ℂ) * (W *ᵥ u t) o := by
    filter_upwards [hn, he] with t ht heq using (by simpa [ht] using (heq o).symm)
  have e0 : e 0 = E o := by simpa using eg.eq_of_nhds
  have dt (t : ℝ) : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
  have de : HasDerivAt e (W o o) 0 := by
    apply HasDerivAt.congr_of_eventuallyEq _ eg
    simpa [rw0] using (((dt 0).mul (row o)).const_add (E o : ℂ))
  have vo : v o = 0 := by
    have h : (fun t => u t o) =ᶠ[𝓝 0] fun _ => 1 := hn
    exact h.deriv_eq.trans (deriv_const ..)
  have vi (i) (hi : i ≠ o) : v i = - W i o / ((E i : ℂ) - E o) := by
    have h := (((du i).const_mul (E i : ℂ)).add ((dt 0).mul (row i))).congr_of_eventuallyEq
      (he.mono fun t ht => (ht i).symm)
    have h' := h.unique (de.mul (du i))
    have hz : (E i : ℂ) - E o ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hgap i hi)
    apply (eq_div_iff hz).mpr
    simp [e0, hzero, Pi.single_eq_of_ne hi, rw0] at h'
    linear_combination h'
  let r := fun t => (W *ᵥ u t) o
  have cr : ContDiffAt ℝ 1 r 0 := ContDiffAt.sum fun i _ => contDiffAt_const.mul (hu i)
  have dr := cr.eventually (by decide)
  have ed' : deriv e =ᶠ[𝓝 0] fun t => r t + (t : ℂ) * deriv r t := by
    filter_upwards [eg.eventuallyEq_nhds, dr] with t ht hc
    rw [ht.deriv_eq]
    simpa [r] using
      (((dt t).mul (hc.differentiableAt (by decide)).hasDerivAt).const_add (E o : ℂ)).deriv
  have hlim : ContinuousAt (deriv r) 0 := by
    exact (cr.continuousAt_fderiv (by decide)).clm_apply continuousAt_const
  have prod : HasDerivAt (fun t : ℝ => (t : ℂ) * deriv r t) (deriv r 0) 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    apply (hlim.tendsto.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hne : t ≠ 0 := ht
    simp [Complex.real_smul, hne]
  have dd := ((row o).add prod).congr_of_eventuallyEq ed'
  refine ⟨dd.differentiableAt, de.deriv, ?_⟩
  rw [dd.deriv, show deriv r 0 = (W *ᵥ v) o from (row o).deriv]
  rw [show ((W *ᵥ v) o + (W *ᵥ v) o) / 2 = (W *ᵥ v) o by ring]
  change ∑ i, W o i * v i = _
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ o), vo, mul_zero, add_zero,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [vi i (Finset.mem_erase.mp hi).1, ← hW.apply o i]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
  change star (W i o) * _ = -(star (W i o) * W i o / _)
  ring

/-- A simple diagonal eigenvalue admits a locally smooth normalized eigenvector branch.
The unknown at the reference index is the energy shift; the other unknowns are the
excited components of the eigenvector. The rescaled equations have identity Jacobian. -/
theorem exists_simpleEigenbranch (E : d → ℝ) (o : d) (W : Matrix d d ℂ)
    (hgap : ∀ i, i ≠ o → E i ≠ E o) :
    ∃ (u : ℝ → d → ℂ) (e : ℝ → ℂ), (∀ i, ContDiffAt ℝ 1 (fun t => u t i) 0) ∧
      (∀ i, u 0 i = (Pi.single o 1 : d → ℂ) i) ∧ (∀ t, u t o = 1) ∧
      ∀ᶠ t in 𝓝 0, ∀ i, (E i : ℂ) * u t i + (t : ℂ) * (W *ᵥ u t) i = e t * u t i := by
  let c := fun i => if i = o then (-1 : ℂ) else ((E i : ℂ) - E o)⁻¹
  let v := fun (x : (ℝ × (d → ℂ))) i => if i = o then (0 : ℂ) else x.2 i
  let B := fun (x : (ℝ × (d → ℂ))) i => ∑ j, W i j * v x j
  let q := fun (x : (ℝ × (d → ℂ))) i => c i * ((x.1 : ℂ) * B x i - x.2 o * v x i)
  let F := fun x : (ℝ × (d → ℂ)) => x + (0, q x)
  have cv (i) : ContDiff ℝ 1 (fun x => v x i) := by
    by_cases h : i = o <;> simp [v, h] <;> fun_prop
  have cb (i) : ContDiff ℝ 1 (fun x => B x i) :=
    ContDiff.sum fun j _ => contDiff_const.mul (cv j)
  have co : ContDiff ℝ 1 ((↑) : ℝ → ℂ) := Complex.ofRealCLM.contDiff
  have cq (i) : ContDiff ℝ 1 (fun x => q x i) := by dsimp only [q]; fun_prop
  have cf : ContDiff ℝ 1 F := contDiff_id.add (contDiff_const.prodMk (contDiff_pi.mpr cq))
  have vz (i) : v 0 i = 0 := by simp [v]
  have bz (i) : B 0 i = 0 := by simp [B, vz]
  have fz : F 0 = 0 := by ext <;> simp [F, q]
  have zeroProd (f g : (ℝ × (d → ℂ)) → ℂ) (hf : DifferentiableAt ℝ f 0)
      (hg : DifferentiableAt ℝ g 0)
      (hf0 : f 0 = 0) (hg0 : g 0 = 0) : HasFDerivAt (𝕜 := ℝ) (fun x => f x * g x) 0 0 := by
    apply (hf.hasFDerivAt.mul hg.hasFDerivAt).congr_fderiv
    apply ContinuousLinearMap.ext
    intro x
    simp [hf0, hg0]
  have dq (i) : HasFDerivAt (𝕜 := ℝ) (fun x => q x i) 0 0 := by
    have h := zeroProd (fun x => (x.1 : ℂ)) (fun x => B x i) (by fun_prop)
      ((cb i).differentiable (by decide) 0) (by simp) (bz i)
    have h' := zeroProd (fun x => x.2 o) (fun x => v x i) (by fun_prop)
      ((cv i).differentiable (by decide) 0) rfl (vz i)
    simpa [q] using (h.sub h').const_mul (c i)
  have dq' : HasFDerivAt (𝕜 := ℝ) q 0 0 := hasFDerivAt_pi'' fun i => by simpa using dq i
  let identity := ContinuousLinearEquiv.refl ℝ (ℝ × (d → ℂ))
  have df : HasFDerivAt F identity.toContinuousLinearMap 0 := by
    have dz := (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) (0 : ℝ × (d → ℂ))).prodMk dq'
    apply ((hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ × (d → ℂ))).add dz).congr_fderiv
    ext <;> simp [identity]
  let inv := cf.contDiffAt.localInverse df (by decide)
  have cinv : ContDiffAt ℝ 1 inv 0 := fz ▸ cf.contDiffAt.to_localInverse df (by decide)
  have inv0 : inv 0 = 0 := by
    simpa only [fz] using cf.contDiffAt.localInverse_apply_image df (by decide)
  have right : ∀ᶠ y in 𝓝 (0 : (ℝ × (d → ℂ))), F (inv y) = y := fz ▸
    (cf.contDiffAt.hasStrictFDerivAt df (by decide)).eventually_right_inverse
  let path := fun t : ℝ => (t, fun i => -(c i * (t : ℂ) * W i o))
  have cp : ContDiff ℝ 1 path := by dsimp [path]; fun_prop
  have p0 : path 0 = 0 := by ext <;> simp [path]
  let x := fun t => inv (path t)
  have cx : ContDiffAt ℝ 1 x 0 :=
    (p0.symm ▸ cinv : ContDiffAt ℝ 1 inv (path 0)).comp 0 cp.contDiffAt
  have x0 : x 0 = 0 := by simp [x, p0, inv0]
  have hx : ∀ᶠ t in 𝓝 0, F (x t) = path t :=
    (cp.continuous.tendsto 0).eventually (p0.symm ▸ right)
  let u := fun t i => (Pi.single o 1 : d → ℂ) i + v (x t) i
  refine ⟨u, fun t => (E o : ℂ) + (x t).2 o,
    fun i => contDiffAt_const.add ((cv i).contDiffAt.comp _ cx),
    fun i => by simp [u, x0, vz], fun t => by simp [u, v], ?_⟩
  have hu (t i) : (W *ᵥ u t) i = W i o + B (x t) i := by
    simp [u, mulVec, dotProduct, mul_add, Finset.sum_add_distrib, Pi.single_apply, B]
  filter_upwards [hx] with t ht i
  have ht1 : (x t).1 = t := by simpa [F, path] using congrArg Prod.fst ht
  have h := congrArg (fun z : (ℝ × (d → ℂ)) => z.2 i) ht
  change (x t).2 i + q (x t) i = -(c i * (t : ℂ) * W i o) at h
  rw [hu]
  by_cases hi : i = o
  · subst i; simp [q, c, v, ht1] at h; simp [u, v]; linear_combination -h
  · have hg : (E i : ℂ) - E o ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hgap i hi)
    simp [q, c, v, hi, ht1] at h
    field_simp [hg] at h
    simp [u, v, hi]
    linear_combination h

omit [DecidableEq d] in
/-- If the reference eigenvalue is the unique lowest one, the normalized local branch
stays lowest. Eliminate the reference component of a competing eigenvector, then use
its largest remaining coordinate to bound the shift of its eigenvalue. -/
theorem simpleEigenbranch_lowest (E : d → ℝ) (o : d) (W : Matrix d d ℂ)
    (hg : ∀ i, i ≠ o → E o < E i) (u : ℝ → d → ℂ) (e : ℝ → ℂ)
    (hu : ∀ i, ContinuousAt (fun t => u t i) 0) (hn : ∀ t, u t o = 1)
    (he : ∀ᶠ t in 𝓝 0, ∀ i, (E i : ℂ) * u t i + (t : ℂ) * (W *ᵥ u t) i = e t * u t i) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ (μ : ℂ) (w : d → ℂ), w ≠ 0 →
      (∀ i, (E i : ℂ) * w i + (t : ℂ) * (W *ᵥ w) i = μ * w i) →
      μ = e t ∨ (e t).re < μ.re := by
  classical
  let C := fun i => ∑ j, ‖W i j‖
  have cr (i) : ContinuousAt (fun t => (W *ᵥ u t) i) 0 :=
    tendsto_finsetSum _ fun j _ => tendsto_const_nhds.mul (hu j).tendsto
  have eg : e =ᶠ[𝓝 0] fun t => (E o : ℂ) + (t : ℂ) * (W *ᵥ u t) o :=
    he.mono fun t ht => by simpa [hn] using (ht o).symm
  have ce : ContinuousAt e 0 :=
    (continuousAt_const.add (Complex.continuous_ofReal.continuousAt.mul (cr o))).congr eg.symm
  have e0 : e 0 = E o := by simpa using eg.eq_of_nhds
  have small (i) : ∀ᶠ t : ℝ in 𝓝 0, i ≠ o →
      (e t).re + |t| * (C i + ‖u t i‖ * C o) < E i := by
    by_cases h : i = o
    · simp [h]
    have hc : ContinuousAt (fun t => (e t).re + |t| * (C i + ‖u t i‖ * C o)) 0 :=
      (Complex.continuous_re.continuousAt.comp ce).add
        (continuous_abs.continuousAt.mul
          (continuousAt_const.add ((hu i).norm.mul continuousAt_const)))
    exact (hc.eventually_lt continuousAt_const (by simpa [e0] using hg i h)).mono fun _ ht _ => ht
  filter_upwards [he, Filter.eventually_all.mpr small] with t ht hs μ w hw hμ
  by_cases hm : μ = e t
  · exact Or.inl hm
  right
  let y := fun i => w i - w o * u t i
  have yo : y o = 0 := by simp [y, hn]
  have Wy (i) : (W *ᵥ y) i = (W *ᵥ w) i - w o * (W *ᵥ u t) i := by
    simp [y, mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum,
      mul_left_comm (w o)]
  have hy : y ≠ 0 := by
    intro hy
    have hc (i) : w i = w o * u t i := sub_eq_zero.mp (congrFun hy i)
    have hwo : w o ≠ 0 := fun h => hw (funext fun i => by simp [hc i, h])
    have wy := Wy o
    rw [hy, mulVec_zero, Pi.zero_apply] at wy
    have heo := ht o
    rw [hn, mul_one, mul_one] at heo
    apply hm
    apply mul_right_cancel₀ hwo
    linear_combination -(hμ o) + (w o) * heo - (t : ℂ) * wy
  have : Nonempty d := ⟨o⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j => ‖y j‖)
  have hmax (j) : ‖y j‖ ≤ ‖y i‖ := hi ▸ Finset.le_sup' (fun j => ‖y j‖) (Finset.mem_univ j)
  have hnz : 0 < ‖y i‖ := by
    by_contra! h
    exact hy (funext fun j => norm_le_zero_iff.mp ((hmax j).trans h))
  have hio : i ≠ o := by rintro rfl; simp [yo] at hnz
  have bound (k) : ‖(W *ᵥ y) k‖ ≤ C k * ‖y i‖ := by
    apply (norm_sum_le _ _).trans
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => (norm_mul ..).le.trans
      (mul_le_mul_of_nonneg_left (hmax j) (norm_nonneg _))
  have key : (μ - E i) * y i = (t : ℂ) * ((W *ᵥ y) i - u t i * (W *ᵥ y) o) := by
    rw [Wy, Wy]; dsimp [y]
    have ho := ht o
    rw [hn, mul_one, mul_one] at ho
    linear_combination -(hμ i) + u t i * (hμ o) + w o * (ht i) - w o * u t i * ho
  have shift : ‖μ - E i‖ ≤ |t| * (C i + ‖u t i‖ * C o) := by
    apply (mul_le_mul_iff_of_pos_right hnz).mp
    rw [← norm_mul, key, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc
      _ ≤ |t| * (‖(W *ᵥ y) i‖ + ‖u t i‖ * ‖(W *ᵥ y) o‖) := by
        gcongr; simpa [norm_mul] using norm_sub_le ((W *ᵥ y) i) (u t i * (W *ᵥ y) o)
      _ ≤ |t| * (C i * ‖y i‖ + ‖u t i‖ * (C o * ‖y i‖)) := by gcongr <;> apply bound
      _ = _ := by ring
  have hr := Complex.re_le_norm ((E i : ℂ) - μ)
  rw [norm_sub_rev] at hr
  simp only [Complex.sub_re, Complex.ofReal_re] at hr
  linarith [hs i hio]

private theorem groundEnergy_branch_data (E : d → ℝ) (o : d) (W : Matrix d d ℂ)
    (hW : W.IsHermitian) (hg : ∀ i, i ≠ o → E o < E i) :
    let G := fun t : ℝ => groundEnergy (diagonal (fun i => (E i : ℂ)) + (t : ℂ) • W)
    G 0 = E o ∧ ContDiffAt ℝ 1 G 0 ∧ DifferentiableAt ℝ (deriv G) 0 ∧
      deriv G 0 = (W o o).re ∧ deriv (deriv G) 0 / 2 =
      -∑ i ∈ Finset.univ.erase o, ‖W i o‖ ^ 2 / (E i - E o) := by
  intro G
  have : Nonempty d := ⟨o⟩
  let A := fun t : ℝ => diagonal (fun i => (E i : ℂ)) + (t : ℂ) • W
  have herm (t) : (A t).IsHermitian := (isHermitian_diagonal_of_self_adjoint _ (by ext; simp)).add
    (hW.smul (by simp [IsSelfAdjoint]))
  have roweq (t w i) : (A t *ᵥ w) i = (E i : ℂ) * w i + (t : ℂ) * (W *ᵥ w) i := by
    simp only [A, add_mulVec, smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    congr 1
    simp [mulVec, dotProduct, diagonal_apply, ite_mul]
  have hg' := fun i hi => (hg i hi).ne'
  obtain ⟨u,e,hu,hu0,hn,he⟩ := exists_simpleEigenbranch E o W hg'
  obtain ⟨hx, hd, hdd⟩ := simpleEigenbranch_quadratic E o W hW hg' u e hu hu0 (.of_forall hn) he
  have low := simpleEigenbranch_lowest E o W hg u e (fun i => (hu i).continuousAt) hn he
  have eqG : e =ᶠ[𝓝 0] fun t => (G t : ℂ) := by
    filter_upwards [he, low] with t ht hl
    have hu' : u t ≠ 0 := fun h => one_ne_zero ((hn t).symm.trans (congrFun h o))
    have ev : Module.End.HasEigenvalue (A t).toLin' (e t) :=
      Module.End.hasEigenvalue_of_hasEigenvector
        (show Module.End.HasEigenvector (A t).toLin' (e t) (u t) from
        ⟨Module.End.mem_eigenspace_iff.mpr (funext fun i => (roweq ..).trans (ht i)), hu'⟩)
    have hm := ev.mem_spectrum
    rw [Matrix.spectrum_toLin', (herm t).spectrum_eq_image_range] at hm
    obtain ⟨_, ⟨k,rfl⟩, hk⟩ := hm
    obtain ⟨l, -, hlmin⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (herm t).eigenvalues
    have gmin : G t = (herm t).eigenvalues l := (groundEnergy_eq (herm t)).trans hlmin
    let w := WithLp.ofLp ((herm t).eigenvectorBasis l)
    have hw : w ≠ 0 :=
      (WithLp.ofLp_eq_zero 2).ne.2 ((herm t).eigenvectorBasis.orthonormal.ne_zero l)
    have h := hl ((herm t).eigenvalues l) w hw (fun i => (roweq ..).symm.trans
      (congrFun (mulVec_eigenvectorBasis' (herm t) l) i))
    rw [gmin]
    rcases h with h | h
    · exact h.symm
    · have hle := Finset.inf'_le (s := Finset.univ) (herm t).eigenvalues (Finset.mem_univ k)
      rw [hlmin] at hle
      rw [← hk] at h
      exact False.elim (not_lt_of_ge hle h)
  have heq : e =ᶠ[𝓝 0] fun t => (E o : ℂ) + (t : ℂ) * (W *ᵥ u t) o :=
    he.mono fun t ht => by simpa [hn] using (ht o).symm
  have ce : ContDiffAt ℝ 1 e 0 := by
    have r : ContDiffAt ℝ 1 (fun t => (W *ᵥ u t) o) 0 :=
      ContDiffAt.sum fun j _ => contDiffAt_const.mul (hu j)
    exact (contDiffAt_const.add
      (Complex.ofRealCLM.contDiff.contDiffAt.mul r)).congr_of_eventuallyEq heq
  have eg : G =ᶠ[𝓝 0] fun t => (e t).re := eqG.mono fun t ht => (congrArg Complex.re ht).symm
  have dg : deriv G =ᶠ[𝓝 0] fun t => (deriv e t).re := by
    filter_upwards [eg.eventuallyEq_nhds, ce.eventually (by decide)] with t ht hc
    exact ht.deriv_eq.trans (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
      (hc.differentiableAt (by decide)).hasDerivAt).deriv
  have cz : G 0 = E o := eg.eq_of_nhds.trans (by rw [heq.eq_of_nhds]; simp)
  have cg := (Complex.reCLM.contDiff.contDiffAt.comp 0 ce).congr_of_eventuallyEq eg
  have cd := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hx.hasDerivAt).differentiableAt
  refine ⟨cz, cg, cd.congr_of_eventuallyEq dg, ?_⟩
  refine ⟨dg.eq_of_nhds.trans (congrArg Complex.re hd), ?_⟩
  have hre : deriv (fun t => (deriv e t).re) 0 = (deriv (deriv e) 0).re :=
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hx.hasDerivAt).deriv
  rw [dg.deriv_eq, hre]
  have h : deriv (deriv e) 0 / 2 =
      ((-∑ i ∈ Finset.univ.erase o, ‖W i o‖^2 / (E i - E o) : ℝ) : ℂ) := by
    push_cast
    exact_mod_cast hdd
  calc
    _ = (deriv (deriv e) 0 / 2).re := by simp [div_eq_mul_inv, Complex.mul_re]
    _ = _ := congrArg Complex.re h

/-- The first two derivatives of the actual lowest energy for a simple diagonal ground
state, in an arbitrary unperturbed eigenbasis. The excited levels may coincide. -/
theorem groundEnergy_perturbation (E : d → ℝ) (o : d) (W : Matrix d d ℂ)
    (hW : W.IsHermitian) (hg : ∀ i, i ≠ o → E o < E i) :
    let G := fun t : ℝ => groundEnergy (diagonal (fun i => (E i : ℂ)) + (t : ℂ) • W)
    deriv G 0 = (W o o).re ∧ deriv (deriv G) 0 / 2 =
      -∑ i ∈ Finset.univ.erase o, ‖W i o‖ ^ 2 / (E i - E o) :=
  (groundEnergy_branch_data E o W hW hg).2.2.2

/-- The simple-ground-state quadratic coefficient as a limit of the actual energy
shift when the first-order diagonal element vanishes. -/
theorem groundEnergy_quadratic_limit (E : d → ℝ) (o : d) (W : Matrix d d ℂ)
    (hW : W.IsHermitian) (hg : ∀ i, i ≠ o → E o < E i) (hz : W o o = 0) :
    let G := fun t : ℝ => groundEnergy (diagonal (fun i => (E i : ℂ)) + (t : ℂ) • W)
    Tendsto (fun t => (G t - E o) / t^2) (𝓝[>] 0)
      (𝓝 (-∑ i ∈ Finset.univ.erase o, ‖W i o‖^2 / (E i - E o))) := by
  intro G
  obtain ⟨h0, hc, hd, h1, h2⟩ := groundEnergy_branch_data E o W hW hg
  change G 0 = _ at h0
  change ContDiffAt ℝ 1 G 0 at hc
  change DifferentiableAt ℝ (deriv G) 0 at hd
  change deriv G 0 = _ at h1
  change deriv (deriv G) 0 / 2 = _ at h2
  rw [hz, Complex.zero_re] at h1
  rw [← h2]
  apply HasDerivAt.lhopital_zero_nhdsGT (f' := deriv G) (g' := fun t => 2*t)
  · filter_upwards [nhdsWithin_le_nhds (hc.eventually (by decide))] with t ht
    exact (ht.differentiableAt (by decide)).hasDerivAt.sub_const _
  · exact .of_forall fun t => by simpa using (hasDerivAt_pow 2 t)
  · filter_upwards [self_mem_nhdsWithin] with t ht using mul_ne_zero (by norm_num) (ne_of_gt ht)
  · simpa [h0] using (hc.continuousAt.tendsto.sub_const (E o)).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
  · simpa using ((continuous_pow 2).continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
  · apply (hd.hasDerivAt.tendsto_slope_zero_right.div_const 2).congr
    intro t; simp [h1, div_eq_mul_inv]; ring

end QM.Finite
