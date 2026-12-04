/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import Mathlib.Algebra.Algebra.Rat
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Finite tests for rational homogeneous halfspaces

## Main results

* `exists_finset_nonneg_tests` gives a finite set of rational vectors on which to test
  positivity of any real-valued linear functional on a rational polyhedral cone.
* `Rat.exists_linearMap_approximation` supplies rational approximations preserving rational
  linear relations.
-/

namespace LinearMap

/-- Intersecting finitely many rational homogeneous halfspaces gives a cone on which
nonnegativity of any real-valued linear form can be checked at finitely many rational points. -/
theorem exists_finset_nonneg_tests {ι : Type*} [Finite ι]
    (rows : Finset ((ι → ℚ) →ₗ[ℚ] ℚ)) :
    ∃ G : Finset (ι → ℚ), (∀ g ∈ G, ∀ L ∈ rows, 0 ≤ L g) ∧
      ∀ f : (ι → ℚ) →ₗ[ℚ] ℝ, (∀ g ∈ G, 0 ≤ f g) →
        ∀ x, (∀ L ∈ rows, 0 ≤ L x) → 0 ≤ f x := by
  classical
  let _ := Fintype.ofFinite ι
  induction rows using Finset.induction_on with
  | empty =>
    let e (i : ι) : ι → ℚ := Pi.single i (1 : ℚ)
    refine ⟨Finset.univ.image e ∪ Finset.univ.image (fun i => -e i), by simp, ?_⟩
    intro f hf x _
    have hz (i : ι) : f (e i) = 0 := by
      have hp := hf (e i) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
      have hn := hf (-e i) (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
      exact le_antisymm (by simpa using hn) hp
    have hex : x = ∑ i, x i • e i := by
      ext k
      simp [e, Finset.sum_apply, Pi.single_apply, smul_eq_mul, mul_ite]
    rw [hex, map_sum]
    simp [hz]
  | insert L rows _ ih =>
    obtain ⟨G, hG, htest⟩ := ih
    let pos := G.filter (fun g => 0 < L g)
    let neg := G.filter (fun g => L g < 0)
    let keep := G.filter (fun g => 0 ≤ L g)
    -- A positive and a negative generator give a new vector on the cutting hyperplane.
    let cross (p n : ι → ℚ) := L p • n - L n • p
    refine ⟨keep ∪ (pos ×ˢ neg).image (fun z => cross z.1 z.2), ?_, ?_⟩
    · intro g hg
      rcases Finset.mem_union.mp hg with hk | hc
      · obtain ⟨hg, hLg⟩ := Finset.mem_filter.mp hk
        exact fun K hK => (Finset.mem_insert.mp hK).elim (fun h => h ▸ hLg) (hG g hg K)
      · obtain ⟨⟨p, n⟩, hpn, rfl⟩ := Finset.mem_image.mp hc
        obtain ⟨hp, hn⟩ := Finset.mem_product.mp hpn
        obtain ⟨hpg, hLp⟩ := Finset.mem_filter.mp hp
        obtain ⟨hng, hLn⟩ := Finset.mem_filter.mp hn
        intro K hK
        rcases Finset.mem_insert.mp hK with rfl | hK
        · simp [cross, smul_eq_mul, mul_comm]
        · simp only [cross, map_sub, map_smul, smul_eq_mul]
          exact sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg hLn.le (hG p hpg K hK)).trans
            (mul_nonneg hLp.le (hG n hng K hK)))
    · intro f hf x hx
      have hkeep (g) (hg : g ∈ G) (hLg : 0 ≤ L g) : 0 ≤ f g :=
        hf _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hg, hLg⟩))
      -- Subtract a multiple of L so the adjusted form passes every old test.
      let slopes := insert (0 : ℝ) (neg.image (fun n => f n / (L n : ℝ)))
      let t := slopes.max' (Finset.insert_nonempty ..)
      have ht : 0 ≤ t := Finset.le_max' _ _ (Finset.mem_insert_self ..)
      have hbound (g) (hg : g ∈ G) : t * (L g : ℝ) ≤ f g := by
        rcases lt_trichotomy (L g) 0 with hn | hz | hp
        · have hs : f g / (L g : ℝ) ∈ slopes := Finset.mem_insert_of_mem
              (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hg, hn⟩))
          exact (div_le_iff_of_neg (by exact_mod_cast hn : (L g : ℝ) < 0)).mp
            (Finset.le_max' _ _ hs)
        · simpa [hz] using hkeep g hg hz.ge
        · have hp' : (0 : ℝ) < L g := by exact_mod_cast hp
          apply (le_div_iff₀ hp').mp
          apply Finset.max'_le
          intro r hr
          rcases Finset.mem_insert.mp hr with rfl | hr
          · exact div_nonneg (hkeep g hg hp.le) hp'.le
          · obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hr
            have hn' : (L n : ℝ) < 0 := by exact_mod_cast (Finset.mem_filter.mp hn).2
            have hc := hf (cross g n) (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨(g, n), Finset.mem_product.mpr
                ⟨Finset.mem_filter.mpr ⟨hg, hp⟩, hn⟩, rfl⟩))
            simp only [cross, map_sub, map_smul, Rat.smul_def] at hc
            apply (div_le_iff_of_neg hn').mpr
            rw [div_mul_eq_mul_div, div_le_iff₀ hp']
            linarith
      let F : (ι → ℚ) →ₗ[ℚ] ℝ := f - t • (Algebra.linearMap ℚ ℝ).comp L
      have H := htest F (fun g hg => sub_nonneg.mpr (hbound g hg)) x
        (fun K hK => hx K (Finset.mem_insert_of_mem hK))
      change 0 ≤ f x - t * (L x : ℝ) at H
      have hxL : 0 ≤ (L x : ℝ) := by exact_mod_cast hx L (Finset.mem_insert_self ..)
      linarith [mul_nonneg ht hxL]

end LinearMap

open Filter Topology

/-- Rational-linear maps into the rationals can approximate the identity of the reals
pointwise while eventually fixing one. Consequently, rational affine equalities are
preserved exactly, even when approximating points on lower-dimensional faces. -/
theorem Rat.exists_linearMap_approximation :
    ∃ f : ℕ → ℝ →ₗ[ℚ] ℚ, (∀ᶠ k in atTop, f k 1 = 1) ∧
      ∀ x : ℝ, Tendsto (fun k => (f k x : ℝ)) atTop (𝓝 x) := by
  classical
  let b := Module.Basis.ofVectorSpace ℚ ℝ
  choose q _ _ hq using fun i => Real.exists_seq_rat_strictMono_tendsto (b i)
  let A (k : ℕ) := b.constr ℚ (fun i => q i k)
  have hA (x : ℝ) : Tendsto (fun k => (A k x : ℝ)) atTop (𝓝 x) := by
    have hex := b.linearCombination_repr x
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, Rat.smul_def] at hex
    nth_rewrite 2 [← hex]
    simp only [A, Module.Basis.constr_apply, Finsupp.sum, smul_eq_mul, Rat.cast_sum, Rat.cast_mul]
    exact tendsto_finsetSum _ (fun i _ => tendsto_const_nhds.mul (hq i))
  refine ⟨fun k => (A k 1)⁻¹ • A k, ?_, ?_⟩
  · filter_upwards [(hA 1).eventually_const_lt zero_lt_one] with k hk
    have h : A k 1 ≠ 0 := by exact_mod_cast hk.ne'
    simp [h]
  · intro x
    simpa [smul_eq_mul] using ((hA 1).inv₀ one_ne_zero).mul (hA x)
