/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.Bose.MeshMeasure

/-!
# Compactness of normalized null vectors for convergent forms

## Main results

* `kernel_compact` gives strong H¹ compactness when both the potential
  and the measure used for normalization converge in periodic H⁻¹.
-/

noncomputable section

namespace DFT.Continuum.Torus.Bose

open MeasureTheory Set ForMathlib SturmLiouville DFT.Continuum.Line.GroundState
open DFT.Continuum.Torus.GroundState DFT.Lattice.Bridge.BoseLattice QM.ManyBody.Torus.Ring

variable {M : ℕ} [NeZero M] {β : ℝ}

open Filter Topology

lemma ring_coercive (w : RingDual) : ∃ b : ℝ, ∀ u : periodicSpace,
    2 / 5 * ‖u‖ ^ 2 ≤ orbitalForm w u u + b * ‖JE u.val‖ ^ 2 := by
  let W := (exists_extension_norm_eq periodicSpace w).choose
  exact ⟨2 + cH W, fun u ↦ qvE_coercive W u.val⟩

lemma product_bound (v : RingDual) (f g : periodicSpace) :
    |v (periodicProduct f g)| ≤ ‖v‖ * (1 + 2 * ‖evE‖) * ‖f‖ * ‖g‖ := by
  rw [← Real.norm_eq_abs, mul_assoc, mul_assoc, ← mul_assoc (1 + 2 * ‖evE‖)]
  exact (v.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_dE2_le f.val g.val)
    (norm_nonneg v))

variable {a q : ℕ → RingDual} {w : RingDual} {u : ℕ → periodicSpace}

private lemma eventually_bounded (ha : Tendsto a atTop (𝓝 w))
    (hq : Tendsto q atTop (𝓝 ringIntegral))
    (eq : ∀ j g, orbitalForm (a j) (u j) g = 0)
    (norm : ∀ j, q j (periodicProduct (u j) (u j)) = 1) :
    ∃ B : ℝ, ∀ᶠ j in atTop, ‖u j‖ ^ 2 ≤ B := by
  obtain ⟨b, hb⟩ := ring_coercive w
  let D (j) := (w - a j) + b • (ringIntegral - q j)
  have ht : Tendsto D atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := w) |>.sub ha).add
      ((tendsto_const_nhds (x := ringIntegral) |>.sub hq).const_smul b)
  have small := ((Tendsto.norm (E := RingDual) ht).mul_const (1 + 2 * ‖evE‖))
  rw [norm_zero (E := RingDual), zero_mul] at small
  refine ⟨5 * b, ?_⟩
  filter_upwards [small.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 5))] with j hj
  have H := hb (u j)
  have h := (product_bound (D j) (u j) (u j)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hj.le (norm_nonneg _))
      (norm_nonneg _))
  have L := le_trans (le_abs_self _) h
  have he := eq j (u j)
  simp only [D, add_apply, smul_apply, smul_eq_mul, sub_apply, norm, integral_periodicProduct,
    real_inner_self_eq_norm_sq, orbitalForm_apply] at H L he
  linarith only [H, L, he]

private lemma vanish {ι : Type} {l : Filter ι} {d : ι → RingDual}
    (hd : Tendsto d l (𝓝 0)) {f g : ι → periodicSpace} {B C : ℝ}
    (hf : ∀ i, ‖f i‖ ≤ B) (hg : ∀ i, ‖g i‖ ≤ C) :
    Tendsto (fun i ↦ d i (periodicProduct (f i) (g i))) l (𝓝 0) := by
  have H := (((Tendsto.norm (E := RingDual) hd).mul_const (1 + 2 * ‖evE‖)).mul_const B).mul_const C
  rw [norm_zero (E := RingDual), zero_mul, zero_mul, zero_mul] at H
  refine squeeze_zero_norm (fun i ↦ ?_) H
  rw [Real.norm_eq_abs]
  refine (product_bound _ _ _).trans (mul_le_mul ?_ (hg i) (norm_nonneg _) ?_)
  · exact mul_le_mul_of_nonneg_left (hf i) (mul_nonneg (norm_nonneg (d i)) (by positivity))
  · exact mul_nonneg (mul_nonneg (norm_nonneg (d i)) (by positivity))
      ((norm_nonneg _).trans (hf i))

private lemma strong_cauchy (ha : Tendsto a atTop (𝓝 w))
    (eq : ∀ j g, orbitalForm (a j) (u j) g = 0)
    {B : ℝ} (hu : ∀ j, ‖u j‖ ≤ B) {y : HL}
    (hJ : Tendsto (fun j ↦ JE (u j).val) atTop (𝓝 y)) : CauchySeq u := by
  obtain ⟨b, hb⟩ := ring_coercive w
  have h₁ : Tendsto (@Prod.fst ℕ ℕ) atTop atTop := by
    rw [← prod_atTop_atTop_eq]; exact tendsto_fst
  have h₂ : Tendsto (@Prod.snd ℕ ℕ) atTop atTop := by
    rw [← prod_atTop_atTop_eq]; exact tendsto_snd
  let z (p : ℕ × ℕ) := u p.1 - u p.2
  have hz (p) : ‖z p‖ ≤ B + B := (norm_sub_le _ _).trans (add_le_add (hu _) (hu _))
  have small (k : ℕ × ℕ → ℕ) (hk : Tendsto k atTop atTop) :
      Tendsto (fun p ↦ orbitalForm w (u (k p)) (z p)) atTop (𝓝 0) := by
    have H := (tendsto_const_nhds (x := w)).sub (ha.comp hk)
    rw [sub_self] at H
    refine (vanish H (f := u ∘ k) (fun p ↦ hu _) hz).congr fun p ↦ ?_
    have e := eq (k p) (z p)
    simp only [Function.comp_apply, orbitalForm_apply, sub_apply] at e ⊢
    linarith
  have jl : Tendsto (fun p ↦ JE (z p).val) atTop (𝓝 0) := by
    simpa only [z, Submodule.coe_sub, map_sub, Function.comp_def, sub_self] using
      (hJ.comp h₁).sub (hJ.comp h₂)
  have L := (((small _ h₁).sub (small _ h₂)).add
    ((jl.norm.pow 2).const_mul b)).const_mul (5 / 2)
  simp only [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at L
  apply cauchySeq_iff_tendsto_dist_atTop_0.mpr
  have H := L.sqrt
  rw [Real.sqrt_zero] at H
  refine squeeze_zero (fun p ↦ dist_nonneg) (fun p ↦ ?_) H
  rw [dist_eq_norm]
  apply Real.le_sqrt_of_sq_le
  have h := hb (z p)
  rw [show orbitalForm w (z p) = orbitalForm w (u p.1) - orbitalForm w (u p.2)
    from map_sub _ _ _, sub_apply] at h
  change ‖z p‖ ^ 2 ≤ _
  linarith

theorem kernel_compact (ha : Tendsto a atTop (𝓝 w)) (hq : Tendsto q atTop (𝓝 ringIntegral))
    (eq : ∀ j g, orbitalForm (a j) (u j) g = 0)
    (norm : ∀ j, q j (periodicProduct (u j) (u j)) = 1) :
    ∃ (f : periodicSpace) (k : ℕ → ℕ), StrictMono k ∧ Tendsto (u ∘ k) atTop (𝓝 f) ∧
      ‖JE f.val‖ ^ 2 = 1 ∧ ∀ g, orbitalForm w f g = 0 := by
  let : CompleteSpace periodicSpace :=
    ((deltaH ⟨1, by simp⟩ - deltaH ⟨0, by simp⟩).isClosed_ker).isComplete.completeSpace_coe
  obtain ⟨B, bound⟩ := eventually_bounded ha hq eq norm
  obtain ⟨N, hN⟩ := eventually_atTop.1 bound
  obtain ⟨K, hK, sub⟩ := isCompactOperator_JE.image_closedBall_subset_compact (Real.sqrt B)
  have mem (j : ℕ) : JE (u (j + N)).val ∈ K := by
    refine sub (mem_image_of_mem JE ?_)
    rw [Metric.mem_closedBall, dist_zero_right]
    exact Real.le_sqrt_of_sq_le (hN _ (Nat.le_add_left _ _))
  obtain ⟨y, _, r, hr, hy⟩ := hK.tendsto_subseq mem
  let k (j) := r j + N
  have hk : StrictMono k := fun _ _ h ↦ Nat.add_lt_add_right (hr h) N
  have hu (j) : ‖(u ∘ k) j‖ ≤ Real.sqrt B :=
    Real.le_sqrt_of_sq_le (hN (k j) (Nat.le_add_left _ _))
  obtain ⟨f, hf⟩ := cauchySeq_tendsto_of_complete (strong_cauchy (ha.comp hk.tendsto_atTop)
    (fun j ↦ eq (k j)) hu hy)
  refine ⟨f, k, hk, hf, ?_, fun g ↦ ?_⟩
  · have H := (tendsto_const_nhds (x := ringIntegral)).sub (hq.comp hk.tendsto_atTop)
    rw [sub_self] at H
    have h := (vanish H hu hu).add (tendsto_const_nhds (x := (1 : ℝ)))
    rw [zero_add] at h
    have J := JE.continuous.continuousAt.tendsto.comp (continuous_subtype_val.tendsto f |>.comp hf)
    refine tendsto_nhds_unique (J.norm.pow 2) (h.congr fun j ↦ ?_)
    simp only [Function.comp_apply, sub_apply, integral_periodicProduct, real_inner_self_eq_norm_sq,
      norm, sub_add_cancel]
  · have H := (tendsto_const_nhds (x := w)).sub (ha.comp hk.tendsto_atTop)
    rw [sub_self] at H
    have h := vanish H hu (g := fun _ ↦ g) (fun _ ↦ le_refl _)
    rw [orbitalForm_symm]
    refine tendsto_nhds_unique (((orbitalForm w g).continuous.tendsto f).comp hf)
      (h.congr fun j ↦ ?_)
    have e := eq (k j) g
    simp only [Function.comp_apply, sub_apply, orbitalForm_symm w g, orbitalForm_apply] at e ⊢
    linarith

end DFT.Continuum.Torus.Bose
