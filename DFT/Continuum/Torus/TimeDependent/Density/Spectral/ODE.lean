/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Spectral.Cutoff
import ForMathlib.Analysis.ODE.NormPreservingFlow
import DFT.Continuum.Torus.TimeDependent.Density.Momentum.Existence.Solution

/-!
# Evolution on an interacting Hamiltonian spectral subspace

## Main results

The compressed Schrödinger field is locally Lipschitz and conserves the norm for a real
potential. Its solutions exist uniquely on the whole time interval with continuous derivative.
All declarations are (statement pending approval).
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Complex Filter Set Topology Metric
open scoped lp InnerProductSpace ComplexConjugate

variable {N D : ℕ} {fermionic : Bool}
variable {ι : Type} (b : HilbertBasis ι ℂ (exchangeSector N D fermionic)) (E : ι → ℝ)
variable (hf : ∀ L : ℝ, {i | E i ≤ L}.Finite) (L : ℝ)

local notation3 "X" => ↥(b.energyProjection E hf L).range

/-- Compress a coefficient vector to the spectral subspace, with zero extension off ℓ². -/
noncomputable def spectralProject (a : Wf N D) : X := by
  classical
  let z : ℓ²(Fin N → Mom D, ℂ) := if h : Memℓp a 2 then ⟨a, h⟩ else 0
  let y := (exchangeSector N D fermionic).toSubmodule.orthogonalProjectionOnto z
  exact ⟨b.energyProjection E hf L y, y, rfl⟩

/-- The projected Schrödinger equation has field `-i Π_L H_W` on the range of `Π_L`. -/
noncomputable def spectralLin (Vee W : Fn D) (x : X) : X :=
  -I • spectralProject b E hf L (hamAct Vee W x.val.val)

private theorem spectral_mem_lp {a : Wf N D} (ha : MemL2N a) : Memℓp a 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  simpa [MemL2N] using ha

private theorem spectral_norm_sq (a : ℓ²(Fin N → Mom D, ℂ)) : ‖a‖ ^ 2 = normL2SqN a := by
  simpa [normL2SqN] using lp.norm_rpow_eq_tsum (p := 2) (by norm_num) a

/-- Testing the compressed vector against the range gives the full Hilbert space pairing. -/
theorem spectralProject_inner (x : X) {a : Wf N D} (ha : MemL2N a) :
    inner ℂ x (spectralProject b E hf L a) = innerN x.val.val a := by
  classical
  let z : ℓ²(Fin N → Mom D, ℂ) := ⟨a, spectral_mem_lp ha⟩
  let S := (exchangeSector N D fermionic).toSubmodule
  let U := b.energySubspace E L
  let := b.finiteDimensional_energySubspace E L (hf L)
  have hx : x.val ∈ U := by
    have h := x.prop
    change x.val ∈ U.starProjection.range at h
    rwa [Submodule.range_starProjection] at h
  have hproj : (spectralProject b E hf L a).val = U.starProjection
      (S.orthogonalProjectionOnto z) := by
    simp only [spectralProject, dite_eq_left (spectral_mem_lp ha)]
    rfl
  change inner ℂ x.val (spectralProject b E hf L a).val = _
  rw [hproj, ← U.inner_starProjection_left_eq_right,
    U.starProjection_eq_self_iff.mpr hx]
  change inner ℂ (⟨x.val.val, x.val.prop⟩ : S) (S.orthogonalProjectionOnto z) = _
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  simp only [lp.inner_eq_tsum, RCLike.inner_apply', innerN]
  rfl

variable [NeZero N] {Vee : Fn D}
variable (he : ∀ i, MemHsN 2 (b i).val ∧ hamAct Vee 0 (b i).val = (E i : ℂ) • (b i).val)
variable (hV : VeeAssumption Vee) (hD : D ≤ 3)

omit [NeZero N] in
private theorem spectral_project_dist {a d : Wf N D} (ha : MemL2N a) (hd : MemL2N d) :
    ‖spectralProject b E hf L a - spectralProject b E hf L d‖ ^ 2 ≤ normL2SqN (a - d) := by
  classical
  let u : ℓ²(Fin N → Mom D, ℂ) := ⟨a, spectral_mem_lp ha⟩
  let v : ℓ²(Fin N → Mom D, ℂ) := ⟨d, spectral_mem_lp hd⟩
  let S := (exchangeSector N D fermionic).toSubmodule
  let U := b.energySubspace E L
  let := b.finiteDimensional_energySubspace E L (hf L)
  have hr : normL2SqN (a - d) = ‖u - v‖ ^ 2 := (spectral_norm_sq (u - v)).symm
  rw [hr]
  apply pow_le_pow_left₀ (norm_nonneg _)
  change ‖(spectralProject b E hf L a).val - (spectralProject b E hf L d).val‖ ≤ _
  simp only [spectralProject, dite_eq_left (spectral_mem_lp ha), dite_eq_left (spectral_mem_lp hd)]
  change ‖U.starProjection (S.orthogonalProjectionOnto u) -
    U.starProjection (S.orthogonalProjectionOnto v)‖ ≤ _
  rw [← map_sub, ← map_sub]
  exact (U.norm_starProjection_apply_le _).trans (S.norm_orthogonalProjectionOnto_apply_le _)

include he hV in
private theorem spectral_range_h2 :
    ∃ B ≥ 0, ∀ x : X, MemHsN 2 x.val.val ∧ normHsSqN 2 x.val.val ≤ B * ‖x‖ ^ 2 := by
  obtain ⟨B, hB, hb⟩ := spectralCutoff_weighted_range b E hf he hV L 0 le_rfl
  refine ⟨B, hB.le, fun x => ?_⟩
  change MemHsN 2 x.val.val ∧ normHsSqN 2 x.val.val ≤ B * ‖x.val‖ ^ 2
  simpa only [zero_div, Real.rpow_zero, rgMul_one] using hb x.val x.prop

include hV hD in
private theorem spectral_ham_mem {W : Fn D} (hW : MemL2 W) {a : Wf N D} (ha : MemHsN 2 a) :
    MemL2N (hamAct Vee W a) := by
  obtain ⟨_, _, hv⟩ := ne_veeAct_bound (N := N) hV
  exact ((ne_kinAct_bound ha).1.add (ne_potAct_memL2N hD hW ha) |>.add
    (hv a (ne_memHsN_one ha).1).1)

set_option maxHeartbeats 800000 in -- Norm coercions cross two nested Hilbert subspaces.
include he hV hD in
/-- The spectral field is Lipschitz in both the state and the L² potential on bounded sets. -/
theorem spectralLin_sub_le :
    ∃ A ≥ 0, ∀ (W Z : Fn D), MemL2 W → MemL2 Z → ∀ x y : X,
      ‖spectralLin b E hf L Vee W x - spectralLin b E hf L Vee Z y‖ ≤
        A * ((1 + √(normL2Sq W)) * ‖x - y‖ + √(normL2Sq (W - Z)) * ‖y‖) := by
  obtain ⟨B, hB, hb⟩ := spectral_range_h2 b E hf L he hV
  obtain ⟨C, hC, hc⟩ := nx_ham_sub_L2 (N := N) hD hV
  refine ⟨√(C * B), Real.sqrt_nonneg _, ?_⟩
  intro W Z hW hZ x y
  have hy := hb y
  have hx := hb x
  have hdiff := (hb (y - x)).2
  change normHsSqN 2 ((y.val.val : Wf N D) - (x.val.val : Wf N D)) ≤ B * ‖y - x‖ ^ 2 at hdiff
  rw [norm_sub_rev y x] at hdiff
  have hbound := (hc Z W y.val.val x.val.val hZ hW hy.1 hx.1).2
  have hrev : normL2Sq (Z - W) = normL2Sq (W - Z) := by
    apply tsum_congr
    intro q
    simp only [Pi.sub_apply, norm_sub_rev (Z q) (W q)]
  rw [hrev] at hbound
  have hproj := spectral_project_dist b E hf L
    (spectral_ham_mem hV hD hZ hy.1) (spectral_ham_mem hV hD hW hx.1)
  rw [spectralLin, spectralLin, ← smul_sub, norm_smul]
  simp only [norm_neg, Complex.norm_I, one_mul]
  rw [norm_sub_rev (spectralProject b E hf L (hamAct Vee W x.val.val))
    (spectralProject b E hf L (hamAct Vee Z y.val.val))]
  refine le_of_sq_le_sq ?_ (by positivity)
  refine hproj.trans (hbound.trans ?_)
  have hw0 := nx_normL2Sq_nonneg W
  have hwz := nx_normL2Sq_nonneg (W - Z)
  calc C * _ ≤ C * (B * ‖x - y‖ ^ 2 + normL2Sq (W - Z) * (B * ‖y‖ ^ 2)
        + normL2Sq W * (B * ‖x - y‖ ^ 2)) := by gcongr; exact hy.2
    _ = C * B * (‖x - y‖ ^ 2 + (√(normL2Sq (W - Z)) * ‖y‖) ^ 2
        + (√(normL2Sq W) * ‖x - y‖) ^ 2) := by
      rw [mul_pow, Real.sq_sqrt hwz, mul_pow, Real.sq_sqrt hw0]
      ring
    _ ≤ (√(C * B) * ((1 + √(normL2Sq W)) * ‖x - y‖ + √(normL2Sq (W - Z)) * ‖y‖)) ^ 2 := by
      rw [mul_pow (√(C * B)), Real.sq_sqrt (mul_nonneg hC hB)]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC hB)
      apply sub_nonneg.mp
      ring_nf
      positivity

include he hV hD in
/-- Real potentials give zero real part in the pairing of the field with the state. -/
theorem spectralLin_skew {W : Fn D} (hW : MemHs 2 W) (hWr : IsReal W) (x : X) :
    (inner ℂ x (spectralLin b E hf L Vee W x)).re = 0 := by
  obtain ⟨_, _, hb⟩ := spectral_range_h2 b E hf L he hV
  let a : Wf N D := x.val.val
  let d := -I • hamAct Vee W a
  have ha : MemHsN 2 a := (hb x).1
  have hm := spectral_ham_mem hV hD hW.memL2 ha
  have hd : MemL2N d := rg_memL2N_csmul _ hm
  have hid : I • d = hamAct Vee W a := by simp [d, smul_smul]
  have hp := fb_pairS_zero_of_ham hD hV hWr (memHs_mono (Nat.zero_le _) hW) ha hd hid
  have heq (u v : Wf N D) : pairS 0 u v = innerN u v := by simp [pairS, innerN]
  rw [heq, heq, ne_inner_conj d a] at hp
  rw [spectralLin, inner_smul_right, spectralProject_inner b E hf L x hm]
  change (-I * innerN a (hamAct Vee W a)).re = 0
  rw [← ne_inner_smul_right]
  have h := congrArg Complex.re hp
  simp only [Complex.add_re, Complex.conj_re, Complex.zero_re] at h
  change (innerN a d).re = 0
  linarith

set_option maxHeartbeats 2000000 in -- The finite-dimensional ODE uses the nested spectral subtype.
include he hV hD in
/-- A real potential continuous in time and locally Lipschitz in the state yields a unique
norm-conserving solution with continuous derivative on the entire closed interval. -/
theorem spectralODE_exists {G : ℝ → X → Fn D}
    (hGm : ∀ t x, MemHs 2 (G t x)) (hGr : ∀ t x, IsReal (G t x))
    (hG1 : ∀ R : ℝ, ∃ K ≥ 0, ∀ t x y, ‖x‖ ≤ R → ‖y‖ ≤ R →
      normL2Sq (G t x - G t y) ≤ K * ‖x - y‖ ^ 2)
    (hG2 : ∀ R : ℝ, ∃ M ≥ 0, ∀ t x, ‖x‖ ≤ R → normL2Sq (G t x) ≤ M)
    (hG3 : ∀ x t₀, Tendsto (fun t => normL2Sq (G t x - G t₀ x)) (𝓝 t₀) (𝓝 0))
    {T : ℝ} (hT : 0 ≤ T) (x₀ : X) :
    ∃ ψ : ℝ → X, ψ 0 = x₀ ∧
      (∀ t ∈ Icc 0 T,
        HasDerivWithinAt ψ (spectralLin b E hf L Vee (G t (ψ t)) (ψ t)) (Icc 0 T) t) ∧
      ContinuousOn (fun t => spectralLin b E hf L Vee (G t (ψ t)) (ψ t)) (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, ‖ψ t‖ = ‖x₀‖) ∧
      ∀ φ : ℝ → X, φ 0 = x₀ →
        (∀ t ∈ Icc 0 T,
          HasDerivWithinAt φ (spectralLin b E hf L Vee (G t (φ t)) (φ t)) (Icc 0 T) t) →
        ∀ t ∈ Icc 0 T, φ t = ψ t := by
  let F (t : ℝ) (x : X) := spectralLin b E hf L Vee (G t x) x
  obtain ⟨A, hA, hsub⟩ := spectralLin_sub_le b E hf L he hV hD
  have hl : ∀ R : ℝ, ∃ K ≥ 0, ∀ t (x y : X), ‖x‖ ≤ R → ‖y‖ ≤ R →
      ‖F t x - F t y‖ ≤ K * ‖x - y‖ := by
    intro R
    obtain ⟨K, hK, hk⟩ := hG1 R
    obtain ⟨M, hM, hm⟩ := hG2 R
    refine ⟨A * (1 + √M + √K * max R 0), by positivity, ?_⟩
    intro t x y hx hy
    refine (hsub _ _ (hGm t x).memL2 (hGm t y).memL2 x y).trans ?_
    have h1 := Real.sqrt_le_sqrt (hm t x hx)
    have h2 := Real.sqrt_le_sqrt (hk t x y hx hy)
    rw [Real.sqrt_mul hK, Real.sqrt_sq (norm_nonneg _)] at h2
    have h3 : ‖y‖ ≤ max R 0 := hy.trans (le_max_left _ _)
    calc A * _ ≤ A * ((1 + √M) * ‖x - y‖ + (√K * ‖x - y‖) * max R 0) := by gcongr
      _ = _ := by ring
  have ht (x : X) (u : ℝ) : Tendsto (fun t => ‖F t x - F u x‖) (𝓝 u) (𝓝 0) := by
    have hlim : Tendsto (fun t => A * (√(normL2Sq (G t x - G u x)) * ‖x‖)) (𝓝 u) (𝓝 0) := by
      simpa only [Real.sqrt_zero, zero_mul, mul_zero] using
        (((hG3 x u).sqrt.mul_const ‖x‖).const_mul A)
    refine squeeze_zero (fun _ => norm_nonneg _) (fun t => ?_) hlim
    simpa only [F, sub_self, norm_zero, mul_zero, zero_add] using
      hsub _ _ (hGm t x).memL2 (hGm u x).memL2 x x
  let := ((spectralCutoff_projection b E hf).1 L).2
  exact ForMathlib.norm_preserving_flow F hl ht
    (fun t x => spectralLin_skew b E hf L he hV hD (hGm t x) (hGr t x) x) hT x₀

end DFT.Continuum.Torus.TimeDependent.Density
