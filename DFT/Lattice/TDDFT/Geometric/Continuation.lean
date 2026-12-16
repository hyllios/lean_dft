/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.TDDFT.Geometric.Branches
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Continuation of dimer trajectories through an empty site

## Main results

* `bounds` controls the weighted field and the three velocities.
* `continueAtPole` allows an independent direction after the pole and
  gives a uniform Lipschitz estimate through it.
-/

namespace DFT.Lattice.TDDFT.Geometric
namespace Bloch

open Set Filter Topology

noncomputable section

variable {I : Set ℝ} {a b c τ s t : ℝ} {r z x y w : ℝ → ℝ}

/-- The multiplier need not stay bounded, but its contribution to the velocity does. -/
theorem bounds (hp : Profile I r z) (h : Branch I τ x y z w) (hτ : 0 ≤ τ)
    (ht : t ∈ I) (hs : |deriv z t| ≤ 2 * τ * r t) :
    |w t| * r t ≤ 2 * τ ∧ |deriv x t| ≤ 4 * τ ∧ |deriv y t| ≤ 6 * τ ∧
    |deriv z t| ≤ 2 * τ := by
  obtain ⟨hb, hx, hy, hz⟩ := h t ht
  have hr := hp.positive t ht
  have he := hp.sphere t ht
  have hx' : |x t| ≤ r t := by nlinarith [sq_abs (x t), sq_nonneg (y t)]
  have hy' : |y t| ≤ r t := by nlinarith [sq_abs (y t), sq_nonneg (x t)]
  have hz' : |z t| ≤ 1 := by nlinarith [sq_abs (z t), sq_nonneg (r t)]
  have hr' : r t ≤ 1 := by nlinarith [sq_nonneg (z t)]
  have hw : |w t| * r t ≤ 2 * τ := by
    apply le_of_mul_le_mul_right _ (show 0 < 2 * r t by positivity)
    calc
      _ = |-(deriv z t + 2 * τ * y t)| := by
        rw [hz.deriv, show 1 - z t ^ 2 = r t ^ 2 by linarith,
          show -(-2 * τ * y t - 2 * w t * r t ^ 2 + 2 * τ * y t) =
            2 * w t * r t ^ 2 by ring, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (r t)),
            abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        ring
      _ ≤ |deriv z t| + |2 * τ * y t| := by rw [abs_neg]; exact abs_add_le _ _
      _ ≤ _ := by
        rw [abs_mul, abs_of_nonneg (show 0 ≤ 2 * τ by positivity)]
        nlinarith
  have bound (u : ℝ) (hu : |u| ≤ r t) : |2 * w t * z t * u| ≤ 4 * τ := by
    simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc
      _ ≤ 2 * |w t| * 1 * r t := by gcongr
      _ ≤ _ := by linarith
  refine ⟨hw, by rw [hx.deriv]; exact bound _ hx', ?_, by nlinarith⟩
  rw [hy.deriv]
  apply (abs_add_le ..).trans
  rw [abs_mul, abs_of_nonneg (show 0 ≤ 2 * τ by positivity)]
  nlinarith [bound _ hy']

/-- A common velocity bound works across any finite collection of exceptional times. -/
lemma through_finite (f : ℝ → ℝ) {M : ℝ} {S : Set ℝ} (hs : S.Finite)
    (cont : ContinuousOn f (Ioo a b))
    (hd : ∀ t ∈ Ioo a b, t ∉ S → DifferentiableAt ℝ f t ∧ |deriv f t| ≤ M) :
    ∀ u ∈ Ioo a b, ∀ v ∈ Ioo a b, |f v - f u| ≤ M * |v - u| := by
  intro u hu v hv
  wlog huv : u ≤ v generalizing u v
  · rw [abs_sub_comm, abs_sub_comm v]
    exact this v hv u hu (le_of_not_ge huv)
  rcases huv.eq_or_lt with rfl | huv
  · simp
  rw [abs_of_pos (sub_pos.mpr huv)]
  have local_bound (t : ℝ) (ht : t ∈ Ioo u v) :=
    hd t ⟨hu.1.trans ht.1, ht.2.trans hv.2⟩
  clear hd
  induction S, hs using Set.Finite.induction_on generalizing u v with
  | empty =>
    obtain ⟨d, hdt, he⟩ := exists_deriv_eq_slope f huv
      (cont.mono fun t ht => ⟨hu.1.trans_le ht.1, ht.2.trans_lt hv.2⟩)
      (fun t ht => (local_bound t ht (by simp)).1.differentiableWithinAt)
    have h := (local_bound d hdt (by simp)).2
    rwa [he, abs_div, abs_of_pos (sub_pos.mpr huv), div_le_iff₀ (sub_pos.mpr huv)] at h
  | @insert c S _ _ ih =>
    have H (t : ℝ) (ht : t ∈ Ioo u v) (hn : t ≠ c) (hs : t ∉ S) :=
      local_bound t ht (by simp [hn, hs])
    by_cases h : c ∈ Ioo u v
    · have hc : c ∈ Ioo a b := ⟨hu.1.trans h.1, h.2.trans hv.2⟩
      have h₁ := ih u hu c hc h.1.le h.1 (fun t ht => H t ⟨ht.1, ht.2.trans h.2⟩ ht.2.ne)
      have h₂ := ih c hc v hv h.2.le h.2 (fun t ht => H t ⟨h.1.trans ht.1, ht.2⟩ ht.1.ne')
      rw [← sub_add_sub_cancel (f v) (f c) (f u)]
      exact (abs_add_le ..).trans (by linarith)
    exact ih u hu v hv huv.le huv (fun t ht => H t ht (by rintro rfl; contradiction))

private lemma through (f : ℝ → ℝ) {M : ℝ}
    (hfc : ContinuousAt f c)
    (hd : ∀ t ∈ Ioo a b, t ≠ c → DifferentiableAt ℝ f t ∧ |deriv f t| ≤ M) :
    ∀ u ∈ Ioo a b, ∀ v ∈ Ioo a b, |f v - f u| ≤ M * |v - u| := by
  refine through_finite f (finite_singleton c) ?_ hd
  intro t ht
  by_cases h : t = c
  · subst t
    exact hfc.continuousWithinAt
  exact (hd t ht h).1.continuousAt.continuousWithinAt

lemma Branch.replace {X Y W : ℝ → ℝ} (h : Branch I τ x y z w) (ho : IsOpen I)
    (hx : EqOn X x I) (hy : EqOn Y y I) (hw : EqOn W w I) :
    Branch I τ X Y z W := by
  intro t ht
  rw [hx ht, hy ht, hw ht]
  obtain ⟨hb, dx, dy, dz⟩ := h t ht
  exact ⟨hb, dx.congr_of_eventuallyEq (eventually_of_mem (ho.mem_nhds ht) fun _ ha => hx ha),
    dy.congr_of_eventuallyEq (eventually_of_mem (ho.mem_nhds ht) fun _ ha => hy ha), dz⟩

/-- Componentwise Lipschitz bound, including pairs on opposite sides of the pole. -/
def Controlled (a b τ : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ u ∈ Ioo a b, ∀ v ∈ Ioo a b, |f v - f u| ≤ 6 * τ * |v - u|

/-- All circle directions can be attained after reaching the pole.
No value of the multiplier at the pole is prescribed. -/
theorem continueAtPole (hc : c ∈ Ioo a b) (hzc : ContinuousAt z c)
    (hz : z c ^ 2 = 1) (hτ : 0 ≤ τ)
    (hp : Profile (Ioo a b \ {c}) r z)
    (hs : ∀ t ∈ Ioo a b \ {c}, |deriv z t| ≤ 2 * τ * r t)
    (hl : Branch (Ioo a c) τ x y z w)
    (ht : s ∈ Ioo c b) {u v : ℝ} (huv : u ^ 2 + v ^ 2 = 1) :
    ∃ X Y W : ℝ → ℝ, EqOn X x (Ioo a c) ∧ EqOn Y y (Ioo a c) ∧ EqOn W w (Ioo a c) ∧
      X c = 0 ∧ Y c = 0 ∧ X s / r s = u ∧ Y s / r s = v ∧
      Branch (Ioo a b \ {c}) τ X Y z W ∧
      (∀ t ∈ Ioo a b \ {c}, |W t| * r t ≤ 2 * τ) ∧
      Controlled a b τ X ∧ Controlled a b τ Y ∧ Controlled a b τ z := by
  have sub : Ioo c b ⊆ Ioo a b \ {c} := fun t h =>
    ⟨⟨hc.1.trans h.1, h.2⟩, h.1.ne'⟩
  have hp' : Profile (Ioo c b) r z :=
    ⟨fun t h => hp.positive t (sub h), fun t h => hp.sphere t (sub h),
      fun t h => hp.radial t (sub h), fun t h => hp.vertical t (sub h)⟩
  let F := Circle.factor (coeff τ r z) s
  let R := fun t => r t * Circle.first (F t) u v
  let S := fun t => r t * Circle.second (F t) v
  let T := field τ r z S
  have hR : Branch (Ioo c b) τ R S z T ∧ R s = r s * u ∧ S s = r s * v :=
    construct hp' isOpen_Ioo isPreconnected_Ioo ht τ huv
  let glue := fun (f g : ℝ → ℝ) (t : ℝ) => if t < c then f t else if c < t then g t else 0
  have left (f g : ℝ → ℝ) : EqOn (glue f g) f (Ioo a c) :=
    fun t h => ite_eq_left h.2
  have right (f g : ℝ → ℝ) : EqOn (glue f g) g (Ioo c b) := by
    intro t h
    simp [glue, h.1, h.1.not_gt]
  let X := glue x R
  let Y := glue y S
  let W := glue w T
  have hX : X c = 0 := by simp [X, glue]
  have hY : Y c = 0 := by simp [Y, glue]
  have hg : Branch (Ioo a b \ {c}) τ X Y z W := by
    rintro t ⟨ht', hne⟩
    rcases lt_or_gt_of_ne (show t ≠ c from hne) with h | h
    · exact (Branch.replace hl isOpen_Ioo (left _ R) (left _ S) (left _ T)) t ⟨ht'.1, h⟩
    exact (hR.1.replace isOpen_Ioo (right x _) (right y _) (right w _)) t ⟨h, ht'.2⟩
  have HB (t : ℝ) (h : t ∈ Ioo a b \ {c}) := bounds hp hg hτ h (hs t h)
  refine ⟨X, Y, W, left _ _, left _ _, left _ _, hX, hY, ?_, ?_, hg,
    fun t h => (HB t h).1, ?_⟩
  · rw [show X s = R s from right _ _ ht, hR.2.1, mul_div_cancel_left₀ _ (hp'.positive s ht).ne']
  · rw [show Y s = S s from right _ _ ht, hR.2.2, mul_div_cancel_left₀ _ (hp'.positive s ht).ne']
  have lim := pole_limit hg hz hzc.continuousWithinAt
  have ext (f : ℝ → ℝ) (hf : f c = 0)
      (h : Tendsto f (𝓝[Ioo a b \ {c}] c) (𝓝 0)) : ContinuousAt f c := by
    rw [sdiff_eq, nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds
      (isOpen_Ioo.mem_nhds hc))] at h
    rw [continuousAt_iff_punctured_nhds, hf]
    exact h
  refine ⟨through X (ext X hX lim.1) ?_, through Y (ext Y hY lim.2) ?_,
    through z hzc ?_⟩
  · exact fun t h hn => ⟨(hg t ⟨h, hn⟩).2.1.differentiableAt,
      (HB t ⟨h, hn⟩).2.1.trans (by linarith)⟩
  · exact fun t h hn => ⟨(hg t ⟨h, hn⟩).2.2.1.differentiableAt, (HB t ⟨h, hn⟩).2.2.1⟩
  · exact fun t h hn => ⟨hp.vertical t ⟨h, hn⟩, (HB t ⟨h, hn⟩).2.2.2.trans (by linarith)⟩

end
end Bloch

end DFT.Lattice.TDDFT.Geometric
