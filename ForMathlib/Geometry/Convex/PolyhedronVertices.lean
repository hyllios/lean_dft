/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import ForMathlib.Geometry.Convex.RationalHalfspaces
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Convex.Topology

/-!
# Vertices of intersections of finitely many halfspaces

## Main results

* `Set.finite_extremePoints_of_halfspaces` distinguishes vertices by their active constraints.
* `Rat.exists_convex_weights_of_real` descends a finite real convex combination of rational
  vectors to rational coefficients when its value is rational.
-/

open Filter Topology Set

/-- Distinct extreme points of a finite intersection of halfspaces have distinct sets
of tight inequalities. This holds even for unbounded or lower-dimensional polyhedra. -/
theorem Set.finite_extremePoints_of_halfspaces {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    [Finite ι] (L : ι → E →ₗ[ℝ] ℝ) (b : ι → ℝ) :
    ({x : E | ∀ i, L i x ≤ b i}.extremePoints ℝ).Finite := by
  classical
  let : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  let A := {x : E | ∀ i, L i x ≤ b i}
  let active (x : A.extremePoints ℝ) : Set ι := {i | L i x.val = b i}
  apply Finite.of_injective active
  intro x y heq
  let v := y.val - x.val
  have feasible : ∀ᶠ t : ℝ in 𝓝 0, x.val + t • v ∈ A := by
    apply eventually_all.mpr
    intro i
    change ∀ᶠ t : ℝ in 𝓝 0, L i (x.val + t • v) ≤ b i
    by_cases h : L i x.val = b i
    · have hy : L i y.val = b i := (Set.ext_iff.mp heq i).mp h
      simp [v, h, hy]
    · have hx : L i x.val < b i := lt_of_le_of_ne (x.property.1 i) h
      have hc : Continuous (fun t : ℝ => L i x.val + t * L i v) := by fun_prop
      have hl := hc.continuousAt.eventually_lt (g := fun _ => b i) continuousAt_const
        (x₀ := 0) (by simpa using hx)
      filter_upwards [hl] with t ht
      simpa using ht.le
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.mp feasible
  let t := ε / 2
  have ht : 0 < t := half_pos hε
  have hp := hb (y := t) (by simpa [Real.dist_eq, abs_of_pos ht, t] using half_lt_self hε)
  have hn := hb (y := -t) (by simpa [Real.dist_eq, abs_of_pos ht, t] using half_lt_self hε)
  have he := x.property.2 hp (by simpa [sub_eq_add_neg] using hn)
    (mem_openSegment_add_sub (𝕜 := ℝ) x.val (t • v))
  have hz : t • v = 0 := add_eq_left.mp he
  exact Subtype.ext (sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left (ne_of_gt ht))).symm

/-- Given rational vectors with rational barycenter, replace real convex coefficients
by rational ones while preserving their sum and every coordinate of the barycenter. -/
theorem Rat.exists_convex_weights_of_real {ι κ : Type*} (s : Finset ι)
    (z : ι → κ → ℚ) (q : κ → ℚ) (w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hs : ∑ i ∈ s, w i = 1)
    (hq : ∀ j, ∑ i ∈ s, w i * (z i j : ℝ) = (q j : ℝ)) :
    ∃ a : ι → ℚ, (∀ i ∈ s, 0 ≤ a i) ∧ ∑ i ∈ s, a i = 1 ∧
      ∀ j, ∑ i ∈ s, a i * z i j = q j := by
  obtain ⟨f, hone, hlim⟩ := Rat.exists_linearMap_approximation
  have pos := s.eventually_all.mpr (fun i hi => show ∀ᶠ n in atTop, 0 ≤ f n (w i) from by
    rcases (hw i hi).eq_or_lt with h | h
    · simp [← h]
    · filter_upwards [(hlim _).eventually_const_lt h] with n hn
      exact_mod_cast hn.le)
  obtain ⟨n, h1, hpos⟩ := (hone.and pos).exists
  have fixed (r : ℚ) : f n (r : ℝ) = r := by
    rw [← Rat.smul_one_eq_cast ℝ, map_smul, h1, smul_eq_mul, mul_one]
  refine ⟨fun i => f n (w i), hpos, by rw [← map_sum, hs, h1], fun j => ?_⟩
  have h := congrArg (f n) (hq j)
  rw [map_sum, fixed] at h
  convert h using 1
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm (w i), ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]
