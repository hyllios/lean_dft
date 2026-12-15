/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Continuum.General.Recovery.Projection

/-! # A Lipschitz partition by squares for the two-electron transport construction -/

open MeasureTheory QM.ManyBody.CoordinateScaling
open Set Filter Finset
open scoped Topology

namespace DFT.Continuum.General.Scaling.Recovery
noncomputable section

variable {d : ℕ} {ρ φ : Site d → ℝ}

variable {X I : Type*} [PseudoMetricSpace X] [Fintype I]

lemma lipMul {f g : X → ℝ} (hf : LocallyLipschitz f) (hg : LocallyLipschitz g) :
    LocallyLipschitz (fun x ↦ f x * g x) :=
  (show ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ z.1 * z.2) by fun_prop).locallyLipschitz.comp
    (hf.prodMk hg)

private lemma lipInv {f : X → ℝ} (hf : LocallyLipschitz f) (hp : ∀ x, 0 < f x) :
    LocallyLipschitz (fun x ↦ (f x)⁻¹) := by
  intro x
  obtain ⟨K, s, hs, hk⟩ := hf x
  obtain ⟨L, t, ht, hl⟩ := (show ContDiffAt ℝ 1 (fun y : ℝ ↦ y⁻¹) (f x) from
    contDiffAt_id.inv (hp x).ne').exists_lipschitzOnWith
  exact ⟨_, s ∩ f ⁻¹' t, inter_mem hs (hf.continuous.continuousAt ht),
    hl.comp (hk.mono Set.inter_subset_left) fun _ hx ↦ hx.2⟩

private lemma lipFamily (f : I → X → ℝ) (hf : ∀ i, LocallyLipschitz (f i)) :
    LocallyLipschitz fun x i ↦ f i x := by
  classical
  let e := ContinuousLinearMap.single ℝ (fun _ : I ↦ ℝ)
  have aux (s : Finset I) : LocallyLipschitz fun x ↦ ∑ i ∈ s, e i (f i x) := by
    induction s using Finset.induction_on with
    | empty => simpa using (LipschitzWith.const (α := X) (0 : I → ℝ)).locallyLipschitz
    | @insert i s hi ih =>
      simp only [sum_insert hi]
      exact ((e i).lipschitzWith.locallyLipschitz.comp (hf i)).add ih
  have he (x : X) : (∑ i, e i (f i x)) = fun i ↦ f i x := by
    funext j
    rw [Finset.sum_apply]
    exact Fintype.sum_pi_single j (fun i ↦ f i x)
  simpa only [he] using aux univ

/-- Euclidean length of the vector of amplitudes. -/
def length (v : I → ℝ) := ‖(WithLp.toLp 2 v : EuclideanSpace ℝ I)‖

lemma length_sq (v : I → ℝ) : length v ^ 2 = ∑ i, v i ^ 2 := by
  simp [length, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs]

private lemma lipEuclidean :
    LocallyLipschitz (fun x : I → ℝ ↦ (WithLp.toLp 2 x : EuclideanSpace ℝ I)) := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : I ↦ ℝ)).symm
  exact e.toContinuousLinearMap.lipschitzWith.locallyLipschitz

lemma lipLength (f : I → X → ℝ) (hf : ∀ i, LocallyLipschitz (f i)) :
    LocallyLipschitz fun x ↦ length (fun i ↦ f i x) :=
  lipschitzWith_one_norm.locallyLipschitz.comp (lipEuclidean.comp (lipFamily f hf))

lemma lipRadius : LocallyLipschitz (radius (d := d)) :=
  lipschitzWith_one_norm.locallyLipschitz.comp lipEuclidean


/-- A finite family of windows. The sum of squares is allowed to drop
outside the support of the given amplitude. -/
structure Tiles (φ : Site d → ℝ) (r : ℝ) where
  I : Type
  [finite : Fintype I]
  center : I → Site d
  u : I → Site d → ℝ
  lip : ∀ i, LocallyLipschitz (u i)
  near : ∀ i x, u i x ≠ 0 → radius (x - center i) < r
  le : ∀ x, ∑ i, u i x ^ 2 ≤ 1
  eq : ∀ x, φ x ≠ 0 → ∑ i, u i x ^ 2 = 1

attribute [instance] Tiles.finite

theorem tiles (hk : HasCompactSupport φ) {r : ℝ} (hr : 0 < r) : Nonempty (Tiles φ r) := by
  let U := fun a : Site d ↦ {x | radius (x - a) < r / 2}
  have ho : ∀ a, IsOpen (U a) := fun a ↦
    isOpen_lt (lipRadius.continuous.comp (continuous_id.sub continuous_const)) continuous_const
  have hc : tsupport φ ⊆ ⋃ a, U a := fun x _ ↦ mem_iUnion.mpr
    ⟨x, by simp [U, radius, hr]⟩
  obtain ⟨s, hs⟩ := hk.isCompact.elim_finite_subcover U ho hc
  let v (i : s) (x : Site d) := max (r - radius (x - i.val)) 0
  let t (x : Site d) := length (fun i ↦ v i x)
  let D (x : Site d) := max (r / 2) (t x)
  have hp (x) : 0 < D x := lt_max_of_lt_left (half_pos hr)
  have hv (i : s) : LocallyLipschitz (v i) :=
    ((LipschitzWith.const r).locallyLipschitz.sub (lipRadius.comp
      (LipschitzWith.id.locallyLipschitz.sub
        (LipschitzWith.const i.val).locallyLipschitz))).max (LipschitzWith.const 0).locallyLipschitz
  have hD : LocallyLipschitz D :=
    (LipschitzWith.const _).locallyLipschitz.max (lipLength v hv)
  have he (x) : ∑ i, (v i x * (D x)⁻¹) ^ 2 = t x ^ 2 / D x ^ 2 := by
    simp only [mul_pow, ← sum_mul, inv_pow, div_eq_mul_inv, t, length_sq]
  refine ⟨s, Subtype.val, fun i x ↦ v i x * (D x)⁻¹, fun i ↦
    lipMul (hv i) (lipInv hD hp), ?_, ?_, ?_⟩
  · intro i x hx
    by_contra! h
    exact hx (by simp [v, max_eq_right (sub_nonpos.mpr h)])
  · intro x
    rw [he, div_le_one (pow_pos (hp x) 2)]
    exact pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _
  intro x hx
  obtain ⟨i, hi, hi'⟩ :=
    mem_iUnion₂.mp (hs (subset_tsupport _ (show x ∈ Function.support φ from hx)))
  have ht : r / 2 ≤ t x := calc
    _ ≤ v ⟨i, hi⟩ x := le_max_of_le_left (by
      change radius (x - i) < r / 2 at hi'
      dsimp
      linarith)
    _ ≤ _ := (le_abs_self _).trans (PiLp.norm_apply_le (WithLp.toLp 2
      (fun j ↦ v j x)) ⟨i, hi⟩)
  rw [he, show t x = D x from (max_eq_right ht).symm, div_self (pow_pos (hp x) 2).ne']

end
end DFT.Continuum.General.Scaling.Recovery
