/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Basic
public import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Comparison with a positive orbital on a finite ring

## Main results

* `exists_gridGround` gives a normalized complex minimizer.
* `grid_comparison` bounds the energy error and the variation of the orbital ratio
  by the residual of the sampled positive state.
-/

public section

noncomputable section

namespace QM.ManyBody.Torus.Ring

variable {m : ℕ}

/-- The site coordinate on the unit ring. -/
@[expose] def site (j : Fin m) : ℝ := (j.val : ℝ) / m

/-- Kinetic and potential energy, with mesh weight 1/m and the closing edge included. -/
@[expose] def gridEnergy (V : ℝ → ℝ) (f : Fin m → ℂ) : ℝ :=
  (∑ j, ((m : ℝ) ^ 2 * ‖f (finRotate m j) - f j‖ ^ 2 + V (site j) * ‖f j‖ ^ 2)) / m

/-- Unit mass and minimal energy among all complex grid orbitals of unit mass. -/
@[expose] def GridGround (V : ℝ → ℝ) (f : Fin m → ℂ) : Prop :=
  (∑ j, ‖f j‖ ^ 2) = (m : ℝ) ∧
    ∀ g : Fin m → ℂ, (∑ j, ‖g j‖ ^ 2) = (m : ℝ) → gridEnergy V f ≤ gridEnergy V g

/-- Compactness gives a minimizer at every positive mesh size. -/
theorem exists_gridGround (V : ℝ → ℝ) (m : ℕ) :
    ∃ f : Fin m → ℂ, GridGround V f := by
  let S := {f : Fin m → ℂ | (∑ j, ‖f j‖ ^ 2) = (m : ℝ)}
  have hc : IsClosed S := isClosed_eq (by fun_prop) continuous_const
  have hb : S ⊆ Metric.closedBall 0 (Real.sqrt m) := by
    intro f hf
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro j
    apply Real.le_sqrt_of_sq_le
    exact (Finset.single_le_sum (f := fun i => ‖f i‖ ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ j)).trans_eq hf
  have hS := (isCompact_closedBall (0 : Fin m → ℂ) (Real.sqrt m)).of_isClosed_subset hc hb
  have hn : S.Nonempty := ⟨fun _ => 1, by simp [S]⟩
  obtain ⟨f, hf, h⟩ := hS.exists_isMinOn hn (f := gridEnergy V) (by unfold gridEnergy; fun_prop)
  exact ⟨f, hf, fun _ hg => h hg⟩

/-- The sampled Hamiltonian divided by the positive reference orbital. -/
@[expose] def localEnergy (V : ℝ → ℝ) (u : Fin m → ℝ) (j : Fin m) : ℝ :=
  V (site j) + (m : ℝ) ^ 2 *
    (2 * u j - u (finRotate m j) - u ((finRotate m).symm j)) / u j

private theorem edge (a b : ℝ) (x y : ℂ) :
    ‖(b : ℂ) * y - (a : ℂ) * x‖ ^ 2 =
      a * b * ‖y - x‖ ^ 2 + (a - b) * a * ‖x‖ ^ 2 + (b - a) * b * ‖y‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  ring

/-- Exact energy decomposition relative to a positive mesh orbital. -/
theorem grid_transform (V : ℝ → ℝ) {u : Fin m → ℝ} (hu : ∀ i, 0 < u i) (z : Fin m → ℂ) :
    let f (i) := (u i : ℂ) * z i
    gridEnergy V f =
      ((∑ i, localEnergy V u i * ‖f i‖ ^ 2) +
        ∑ i, (m : ℝ) ^ 2 * (u i * u (finRotate m i)) * ‖z (finRotate m i) - z i‖ ^ 2) / m := by
  intro f
  let r := finRotate m
  let g (i) := (m : ℝ) ^ 2 * ((u i - u (r.symm i)) * u i * ‖z i‖ ^ 2)
  have he (i) : (m : ℝ) ^ 2 * ‖f (r i) - f i‖ ^ 2 + V (site i) * ‖f i‖ ^ 2 =
      localEnergy V u i * ‖f i‖ ^ 2 +
        (m : ℝ) ^ 2 * (u i * u (r i)) * ‖z (r i) - z i‖ ^ 2 + (g (r i) - g i) := by
    have hi := hu i
    unfold f g
    rw [edge, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hi, r.symm_apply_apply]
    unfold localEnergy
    dsimp only [r]
    field_simp
    ring
  unfold gridEnergy
  change (∑ i, ((m : ℝ) ^ 2 * ‖f (r i) - f i‖ ^ 2 + V (site i) * ‖f i‖ ^ 2)) / _ = _
  simp_rw [he]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Equiv.sum_comp r g, sub_self, add_zero,
    Finset.sum_add_distrib]

/-- Multiplication by a constant gives a trial state with unit mesh mass. -/
theorem normalize_sample {u : Fin m → ℝ} (hu : ∀ i, 0 < u i) (hm : 0 < m) :
    ∃ c : ℝ, 0 < c ∧ ∑ i, ‖(u i : ℂ) * (c : ℂ)‖ ^ 2 = (m : ℝ) := by
  let A := ∑ i, u i ^ 2
  have ha : 0 < A := Finset.sum_pos (fun i _ => pow_pos (hu i) _)
    ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  let c := Real.sqrt (m / A)
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c, hc, ?_⟩
  simp only [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, ← Finset.sum_mul]
  change A * c ^ 2 = _
  rw [show c ^ 2 = m / A from Real.sq_sqrt (by positivity)]
  field_simp

private theorem trial_upper {u : Fin m → ℝ} (hu : ∀ i, 0 < u i)
    {V : ℝ → ℝ} {f : Fin m → ℂ} (hf : GridGround V f) (hm : 0 < m)
    {b : ℝ} (hb : ∀ i, localEnergy V u i ≤ b) : gridEnergy V f ≤ b := by
  obtain ⟨c, _, hc⟩ := normalize_sample hu hm
  refine (hf.2 _ hc).trans ?_
  have h := grid_transform V hu (fun _ => (c : ℂ))
  dsimp only at h
  rw [h, div_le_iff₀ (by positivity : 0 < (m : ℝ))]
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, Finset.sum_const_zero, add_zero]
  calc
    _ ≤ ∑ i, b * ‖(u i : ℂ) * (c : ℂ)‖ ^ 2 :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hb i) (sq_nonneg _)
    _ = _ := by rw [← Finset.mul_sum, hc]

/-- Complex orbital relative to a real reference state. -/
@[expose] def ratio (u : Fin m → ℝ) (f : Fin m → ℂ) (i : Fin m) := f i / (u i : ℂ)

/-- A uniform local-energy error controls the minimum and the mesh Dirichlet
energy of the ratio, for every normalized minimizer. -/
theorem grid_comparison {u : Fin m → ℝ} {a E ε : ℝ} (ha : 0 < a) (hu : ∀ i, a ≤ u i)
    {V : ℝ → ℝ} {f : Fin m → ℂ} (hf : GridGround V f) (hm : 0 < m)
    (hε : ∀ i, |localEnergy V u i - E| ≤ ε) :
    |gridEnergy V f - E| ≤ ε ∧
      a ^ 2 * (m * ∑ i, ‖ratio u f (finRotate m i) - ratio u f i‖ ^ 2) ≤ 2 * ε := by
  have hp (i) := ha.trans_le (hu i)
  have hm' : 0 < (m : ℝ) := by positivity
  have hhi := trial_upper hp hf hm (b := E + ε) (fun i => by linarith [(abs_le.mp (hε i)).2])
  let z := ratio u f
  let B := ∑ i, ‖z (finRotate m i) - z i‖ ^ 2
  have hz (i) : (u i : ℂ) * z i = f i := by
    exact mul_div_cancel₀ _ (by exact_mod_cast (hp i).ne')
  have eq := grid_transform V hp z
  dsimp only at eq
  simp only [hz] at eq
  have low : E - ε + a ^ 2 * (m * B) ≤ gridEnergy V f := by
    rw [eq, le_div_iff₀ hm']
    have h₁ : (E - ε) * (m : ℝ) ≤ ∑ i, localEnergy V u i * ‖f i‖ ^ 2 := by
      rw [← hf.1, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
        (by linarith [(abs_le.mp (hε i)).1]) (sq_nonneg _)
    have h₂ : (m : ℝ) ^ 2 * a ^ 2 * B ≤
        ∑ i, (m : ℝ) ^ 2 * (u i * u (finRotate m i)) * ‖z (finRotate m i) - z i‖ ^ 2 := by
      unfold B
      rw [Finset.mul_sum, sq a]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul (hu i) (hu _) ha.le (hp _).le) (sq_nonneg _))
        (sq_nonneg _)
    linarith only [h₁, h₂]
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact ⟨abs_le.mpr ⟨by linarith [show 0 ≤ a ^ 2 * (m * B) by positivity], by linarith⟩,
    show a ^ 2 * (m * B) ≤ 2 * ε by linarith⟩

end QM.ManyBody.Torus.Ring
