/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.GroundState.OrbitalMultiplier

/-!
# Stationarity with respect to changes of occupied orbitals

## Main results

* `occupied_orbital_equation` gives the weak Euler equation, with its finite
  matrix of multipliers, for an orthonormal family minimizing the one-body trace.
-/

noncomputable section

namespace DFT.Continuum.Torus.GroundState

open Set MeasureTheory SturmLiouville DFT.Continuum.Line.GroundState
open scoped InnerProductSpace

/-- The periodic one-body form on real orbitals. -/
def orbitalForm (v : RingDual) : periodicSpace →L[ℝ] periodicSpace →L[ℝ] ℝ :=
  (qvE (exists_extension_norm_eq periodicSpace v).choose).bilinearComp
    periodicSpace.subtypeL periodicSpace.subtypeL

lemma orbitalForm_apply (v : RingDual) (f g : periodicSpace) : orbitalForm v f g =
    ⟪f.val.snd, g.val.snd⟫_ℝ + v (periodicProduct f g) := by
  change qvE _ _ _ = _
  rw [qvE_apply, ← (exists_extension_norm_eq periodicSpace v).choose_spec.1 (periodicProduct f g)]
  rfl

lemma orbitalForm_symm (v : RingDual) (f g : periodicSpace) :
    orbitalForm v f g = orbitalForm v g f := qvE_symm _ _ _

variable {N : ℕ}

private abbrev J (g : periodicSpace) := JE g.val

private lemma stationary_perp (v : RingDual) (e : Fin N → periodicSpace)
    (ho : Orthonormal ℝ (fun i => J (e i)))
    (hmin : ∀ a : Fin N → periodicSpace, Orthonormal ℝ (fun i => J (a i)) →
      ∑ i, orbitalForm v (e i) (e i) ≤ ∑ i, orbitalForm v (a i) (a i))
    (i : Fin N) (g : periodicSpace) (hg : ∀ j, ⟪J (e j), J g⟫_ℝ = 0) :
    orbitalForm v (e i) g = 0 := by
  let Q := orbitalForm v
  have line (s : ℝ) :
      Q (e i) (e i) * (1 + s ^ 2 * ‖J g‖ ^ 2) ≤
        Q (e i + s • g) (e i + s • g) := by
    let y := e i + s • g
    have Jy : J y = J (e i) + s • J g := by simp [J, y]
    have hn : ‖J y‖ ^ 2 = 1 + s ^ 2 * ‖J g‖ ^ 2 := by
      rw [Jy, norm_add_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
        real_inner_smul_right, hg, ho.1]
      ring
    have hne : 0 < ‖J y‖ := by
      by_contra! h
      rw [le_antisymm h (norm_nonneg _), zero_pow (by decide), eq_comm] at hn
      nlinarith [mul_nonneg (sq_nonneg s) (sq_nonneg ‖J g‖)]
    let z := ‖J y‖⁻¹ • y
    have Jz : J z = ‖J y‖⁻¹ • J y := by simp [J, z]
    have zn : ‖J z‖ = 1 := by rw [Jz, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hne),
      inv_mul_cancel₀ hne.ne']
    have ort (j : Fin N) (hji : j ≠ i) : ⟪J (e j), J z⟫_ℝ = 0 := by
      rw [Jz, Jy, real_inner_smul_right, inner_add_right, real_inner_smul_right,
        ho.inner_eq_zero hji, hg]; ring
    let a := Function.update e i z
    have hao : Orthonormal ℝ (fun j => J (a j)) := by
      apply orthonormal_iff_ite.mpr
      intro j k
      by_cases hj : j = i <;> by_cases hk : k = i
      · subst j; subst k; simp [a, zn]
      · subst j; simpa [a, hk, Ne.symm hk, real_inner_comm (J z)] using ort k hk
      · subst k; simpa [a, hj] using ort j hj
      · simpa [a, hj, hk] using (orthonormal_iff_ite.mp ho j k)
    have H := hmin a hao
    have drop : (∑ j ∈ Finset.univ.erase i, Q (a j) (a j)) =
        ∑ j ∈ Finset.univ.erase i, Q (e j) (e j) :=
      Finset.sum_congr rfl fun j hj => by simp [a, (Finset.mem_erase.mp hj).1]
    change (∑ j, Q (e j) (e j)) ≤ ∑ j, Q (a j) (a j) at H
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
      ← Finset.sum_erase_add _ (fun j => Q (a j) (a j)) (Finset.mem_univ i), drop] at H
    have hz : Q (e i) (e i) ≤ Q z z := by simpa [a] using (le_of_add_le_add_left H)
    simp only [z, map_smul, smul_apply, smul_eq_mul] at hz
    rw [← hn]
    change _ ≤ Q y y
    calc
      _ ≤ (‖J y‖⁻¹ * (‖J y‖⁻¹ * Q y y)) * ‖J y‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hz (sq_nonneg _)
      _ = Q y y := by field_simp
  have h := eq_of_forall_quad_le (E := Q (e i) (e i)) (i := 0)
    (b := Q (e i) g) (q := Q g g) (n := ‖J g‖ ^ 2) (fun s => by
      have hh := line s
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, Q,
        orbitalForm_symm v g (e i)] at hh
      dsimp only [Q]
      linarith only [hh])
  simpa using h

/-- The weak one-body form on each occupied orbital is represented by a linear
combination of the occupied orbitals. -/
theorem occupied_orbital_equation (v : RingDual) (e : Fin N → periodicSpace)
    (ho : Orthonormal ℝ (fun i => JE (e i).val))
    (hmin : ∀ a : Fin N → periodicSpace, Orthonormal ℝ (fun i => JE (a i).val) →
      ∑ i, orbitalForm v (e i) (e i) ≤ ∑ i, orbitalForm v (a i) (a i))
    (i : Fin N) (g : periodicSpace) : orbitalForm v (e i) g =
      ∑ j, orbitalForm v (e i) (e j) * ⟪JE (e j).val, JE g.val⟫_ℝ := by
  let a j := ⟪J (e j), J g⟫_ℝ
  let P := ∑ j, a j • e j
  have JP : J P = ∑ j, a j • J (e j) := by simp [J, P]
  have orth (j) : ⟪J (e j), J (g - P)⟫_ℝ = 0 := by
    change ⟪J (e j), JE (g.val - P.val)⟫_ℝ = 0
    rw [map_sub, inner_sub_right, show JE P.val = _ from JP, inner_sum]
    simp [real_inner_smul_right, show ∀ k, ⟪J (e j), J (e k)⟫_ℝ =
      (if j = k then 1 else 0) from orthonormal_iff_ite.mp ho j, a, J]
  have h := stationary_perp v e ho hmin i (g - P) orth
  rw [map_sub, sub_eq_zero] at h
  rw [h]
  simp only [P, map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- Two potentials with a common minimizing orbital family differ by a constant
if the occupied span contains a strictly positive orbital. -/
theorem occupied_space_potential_unique (v w : RingDual) (e : Fin N → periodicSpace)
    (ho : Orthonormal ℝ (fun i => JE (e i).val))
    (hv : ∀ a : Fin N → periodicSpace, Orthonormal ℝ (fun i => JE (a i).val) →
      ∑ i, orbitalForm v (e i) (e i) ≤ ∑ i, orbitalForm v (a i) (a i))
    (hw : ∀ a : Fin N → periodicSpace, Orthonormal ℝ (fun i => JE (a i).val) →
      ∑ i, orbitalForm w (e i) (e i) ≤ ∑ i, orbitalForm w (a i) (a i))
    (p : periodicSpace) (hmem : p ∈ Submodule.span ℝ (range e))
    (hp : PositiveProfile (fnE p.val)) : ∃ c : ℝ, v - w = c • ringIntegral := by
  let S := Submodule.span ℝ (range e)
  let : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (finite_range e)
  let B : periodicSpace →ₗ[ℝ] periodicSpace :=
    ∑ j, ((orbitalForm v (e j) - orbitalForm w (e j)).toLinearMap).smulRight (e j)
  have formula (u : periodicSpace) : B u = ∑ j,
      (orbitalForm v (e j) u - orbitalForm w (e j) u) • e j := by
    simp [B, LinearMap.sum_apply]
  have preserves (u : periodicSpace) : B u ∈ S := by
    rw [formula]
    exact S.sum_mem (fun j _ => S.smul_mem _ (Submodule.subset_span (mem_range_self j)))
  let A : Module.End ℝ S := (B.codRestrict S preserves).comp S.subtype
  have action (i) (g : periodicSpace) : orbitalForm v (e i) g - orbitalForm w (e i) g =
      ⟪J (B (e i)), J g⟫_ℝ := by
    rw [occupied_orbital_equation v e ho hv, occupied_orbital_equation w e ho hw,
      ← Finset.sum_sub_distrib, formula]
    simp only [J, Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul, sum_inner,
      real_inner_smul_left, sub_mul, orbitalForm_symm v _ (e i), orbitalForm_symm w _ (e i)]
  apply orbital_multiplier_constant (v - w) S A _ ⟨p, hmem⟩ hp
  intro u g
  change _ = ringIntegral (periodicProduct (B u.val) g)
  rw [integral_periodicProduct]
  have diff (x : periodicSpace) : (v - w) (periodicProduct x g) =
      orbitalForm v x g - orbitalForm w x g := by
    simp only [sub_apply, orbitalForm_apply]; ring
  rw [diff]
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp u.prop
  rw [← hc]
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul,
    Submodule.coe_sum, Submodule.coe_smul, sum_inner, real_inner_smul_left, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [← mul_sub, action]

end DFT.Continuum.Torus.GroundState
