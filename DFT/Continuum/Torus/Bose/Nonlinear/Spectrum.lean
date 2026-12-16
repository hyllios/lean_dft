/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.Bose.Nonlinear.Graph

/-!
# Weighted occupation trace at finite cutoff

## Main results

* `thermal_graph` bounds the sum of the squared H² norms of all occupied
  eigenfunctions, weighted by their Bose occupations, uniformly in the cutoff.
-/

noncomputable section

namespace DFT.Continuum.Torus.Bose.Box

open ForMathlib QM.ManyBody.BoseMode Filter Topology Real

variable {D : ℕ} {β c g : ℝ}

open Matrix

variable {S : Finset (Mom D)} {V : Fn D}

lemma column_unit (U : unitary (Matrix S S ℂ)) (j : S) :
    ∑ p, ‖U.val p j‖ ^ 2 = 1 := by
  have h := congrFun (congrFun (Unitary.coe_star_mul_self U) j) j
  change (U.valᴴ * U.val) j j = (1 : Matrix S S ℂ) j j at h
  rw [Matrix.mul_apply] at h
  apply Complex.ofReal_injective
  simpa only [mul_apply, star_eq_conjTranspose, conjTranspose_apply, Complex.star_def,
    mul_comm _ (U.val _ _), Complex.mul_conj, one_apply_eq,
    Complex.ofReal_sum, Complex.sq_norm, Complex.ofReal_one] using h

lemma row_unit (U : unitary (Matrix S S ℂ)) (p : S) :
    ∑ j, ‖U.val p j‖ ^ 2 = 1 := by
  simpa [star_eq_conjTranspose] using column_unit (star U) p

/-- The diagonal of the inverse squared free Sobolev weight in a normalized mode. -/
def inverseMoment (S : Finset (Mom D)) (u : S → ℂ) :=
  ∑ p : S, (w p.val ^ 2)⁻¹ * ‖u p‖ ^ 2

lemma graph_cauchy {u : S → ℂ} (hu : ∑ p, ‖u p‖ ^ 2 = 1) :
    1 ≤ graph S u * inverseMoment S u := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun p : S ↦ w p.val * ‖u p‖) (fun p ↦ (w p.val)⁻¹ * ‖u p‖)
  have e (i : S) : w i.val * ‖u i‖ * ((w i.val)⁻¹ * ‖u i‖) = ‖u i‖ ^ 2 := by
    have := w_pos i.val
    field_simp
  simp_rw [e, hu, one_pow, mul_pow, inv_pow] at h
  simpa only [graph, inverseMoment, mul_pow] using h

private lemma fourth (hb : 0 < β) {x : ℝ} (hx : 0 < x) :
    depletion β x * x ^ 4 ≤ 24 / β ^ 4 := by
  have he := Real.sum_le_exp_of_nonneg (mul_pos hb hx).le 5
  norm_num [Finset.sum_range_succ, Nat.factorial] at he
  rw [depletion, inv_mul_eq_div, div_le_div_iff₀ (depletion_den_pos hb hx) (by positivity)]
  have ht := mul_pos hb hx
  nlinarith [sq_nonneg (β*x), pow_pos ht 3]

/-- Bound on the weighted occupation trace per unit inverse moment. -/
def traceFactor (β c g : ℝ) := 24 / β ^ 4 * ((4 / min c g) ^ 2) ^ 2

lemma eigenmode (h : (operator c g S V).IsHermitian) (j : S) :
    operator c g S V *ᵥ (fun i ↦ h.eigenvectorUnitary.val i j) =
      h.eigenvalues j • (fun i ↦ h.eigenvectorUnitary.val i j) := by
  simp only [h.eigenvectorUnitary_apply]
  exact h.mulVec_eigenvectorBasis j

theorem uniform_gap (hD : D ≤ 3) (hc : 0 < c) (hg : 0 < g) (hs : Small c g V)
    (h : (operator c g S V).IsHermitian) (j : S) : g / 2 ≤ h.eigenvalues j :=
  (mode_bounds hD hc hg hs (column_unit h.eigenvectorUnitary j) (eigenmode h j)).1


theorem thermal_graph (hD : D ≤ 3) (hb : 0 < β) (hc : 0 < c) (hg : 0 < g)
    (hs : Small c g V) (h : (operator c g S V).IsHermitian) :
    ∑ j : S, depletion β (h.eigenvalues j) *
      graph S (fun p ↦ h.eigenvectorUnitary.val p j) ≤ traceFactor β c g * embed D := by
  let U := h.eigenvectorUnitary
  have hf : 0 ≤ traceFactor β c g := by unfold traceFactor; positivity
  have total : ∑ j : S, inverseMoment S (fun p ↦ U.val p j) ≤ embed D := by
    unfold inverseMoment
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, row_unit, mul_one]
    exact cutoff_embed hD S
  refine le_trans ?_ (mul_le_mul_of_nonneg_left total hf)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  let u := fun p ↦ U.val p j
  let x := h.eigenvalues j
  obtain ⟨hl, hu⟩ := mode_bounds hD hc hg hs (column_unit U j) (eigenmode h j)
  have hx : 0 < x := (half_pos hg).trans_le hl
  have hb' := occupation_pos hb hx
  have hp : 0 ≤ graph S u := by unfold graph; positivity
  have hi : 0 ≤ inverseMoment S u := by unfold inverseMoment; positivity
  have he : depletion β x * graph S u ^ 2 ≤ traceFactor β c g := by
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp hu 2) hb'.le) ?_
    unfold traceFactor
    convert mul_le_mul_of_nonneg_right (fourth hb hx)
      (sq_nonneg ((4 / min c g) ^ 2)) using 1
    ring
  calc
    _ ≤ (depletion β x * graph S u) * (graph S u * inverseMoment S u) :=
      le_mul_of_one_le_right (mul_nonneg hb'.le hp) (graph_cauchy (column_unit U j))
    _ = depletion β x * graph S u ^ 2 * inverseMoment S u := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right he hi

end DFT.Continuum.Torus.Bose.Box
