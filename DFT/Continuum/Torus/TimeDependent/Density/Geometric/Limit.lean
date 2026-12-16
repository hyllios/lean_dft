/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Continuum.Torus.TimeDependent.Density.Geometric.Inverse

/-!
# Plane-wave approximation of the geometric inverse

## Main results

* `best` gives the best-approximation property in the geometric norm.
* `plane_wave_limit` proves strong L² convergence over finite sets of modes.
-/

open ForMathlib QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density.Geometric

open Filter Topology
open scoped lp InnerProductSpace

noncomputable section

variable {N D : ℕ} {T : Fields D →L[ℂ] States N D} {b : Fields D}

/-- Finite Fourier space of one-body fields. -/
def cutoff (S : Finset (Mom D)) : Submodule ℂ (Fields D) :=
  Submodule.span ℂ (Set.range (fun q : S => (lp.single 2 q.val (1 : ℂ) : Fields D)))

lemma cutoff_closed (S : Finset (Mom D)) : IsClosed (cutoff S : Set (Fields D)) := by
  have : FiniteDimensional ℂ (cutoff S) := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  exact Submodule.isClosed_of_finiteDimensional _

lemma trunc_mem (U : Fields D) (S : Finset (Mom D)) :
    ∑ q ∈ S, (lp.single 2 q (U q) : Fields D) ∈ cutoff S := by
  refine Submodule.sum_mem _ fun q hq => ?_
  have h : (lp.single 2 q (1 : ℂ) : Fields D) ∈ cutoff S :=
    Submodule.subset_span ⟨⟨q, hq⟩, rfl⟩
  simpa only [← lp.single_smul, smul_eq_mul, mul_one] using (cutoff S).smul_mem (U q) h

variable {W : (⊤ : Submodule ℂ (Fields D))}

/-- Galerkin orthogonality in the many-body image. -/
theorem best (h : Solves T ⊤ b W) {M : Submodule ℂ (Fields D)}
    {U : M} (hu : Solves T M b U) (V : M) :
    ‖T ((U : Fields D) - W)‖ ^ 2 ≤ ‖T ((V : Fields D) - W)‖ ^ 2 := by
  let d := V - U
  have he : ⟪T (d : Fields D), T ((U : Fields D) - W)⟫_ℂ = 0 := by
    rw [map_sub, inner_sub_right, hu d]
    exact sub_eq_zero.mpr (h ⟨d, trivial⟩).symm
  have e : (V : Fields D) - W = (d : Fields D) + ((U : Fields D) - W) :=
    (sub_add_sub_cancel _ _ _).symm
  rw [e, map_add, sq, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ he,
    ← sq, ← sq]
  exact le_add_of_nonneg_left (sq_nonneg _)

/-- The net is ordered by inclusion. This gives convergence along every
sequence of cutoffs eventually containing each finite set. -/
theorem plane_wave_limit {g : ℝ} (hg : 0 < g) (ht : ∀ U, g / 4 * ‖U‖ ^ 2 ≤ ‖T U‖ ^ 2)
    (h : Solves T ⊤ b W) (U : (S : Finset (Mom D)) → cutoff S)
    (hu : ∀ S, Solves T (cutoff S) b (U S)) :
    Tendsto (fun S => (U S : Fields D)) atTop (𝓝 (W : Fields D)) := by
  let V := fun S : Finset (Mom D) =>
    ∑ q ∈ S, (lp.single 2 q ((W : Fields D) q) : Fields D)
  have hv : Tendsto V atTop (𝓝 (W : Fields D)) :=
    lp.hasSum_single ENNReal.ofNat_ne_top (W : Fields D)
  have h0 : Tendsto (fun S => T (V S - W)) atTop (𝓝 0) := by
    simpa only [sub_self, map_zero, Function.comp_def] using
      (T.continuous.tendsto _).comp (hv.sub (tendsto_const_nhds (x := (W : Fields D))))
  have hlim : Tendsto (fun S => √(4 / g * ‖T (V S - W)‖ ^ 2)) atTop (𝓝 0) := by
    simpa using (((h0.norm.pow 2).const_mul (4 / g)).sqrt)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) _ hlim
  intro S
  apply Real.le_sqrt_of_sq_le
  have he := (ht ((U S : Fields D) - W)).trans (best h (hu S) ⟨V S, trunc_mem _ _⟩)
  rw [div_mul_eq_mul_div, le_div_iff₀ hg]
  change g / 4 * ‖(U S : Fields D) - W‖ ^ 2 ≤ ‖T (V S - W)‖ ^ 2 at he
  linarith

end

end DFT.Continuum.Torus.TimeDependent.Density.Geometric
