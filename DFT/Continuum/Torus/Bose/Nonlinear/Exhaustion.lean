/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.Bose.Nonlinear.Compression
import DFT.Continuum.Torus.Bose.Nonlinear.Remainder

/-!
# Positive control of cutoff differences

## Main results

* `density_difference` controls the increment between nested cutoffs by that
  of the attractive potential. This is stronger than a uniform bound.
-/

noncomputable section

namespace DFT.Continuum.Torus.Bose.Box

open ForMathlib QM.ManyBody.BoseMode Filter Topology Real

variable {D : ℕ} {β c g : ℝ}

open Matrix
open scoped Matrix.Norms.L2Operator

variable {S T : Finset (Mom D)} {V : Fn D}

private def inc (h : S ⊆ T) : S ↪ T where
  toFun i := ⟨i.val, h i.property⟩
  inj' := fun _ _ he ↦ Subtype.ext (congrArg (fun i : T ↦ i.val) he)

private lemma heat_difference (c g : ℝ) (V : Fn D) {t : ℝ} (ht : 0 ≤ t)
    (h : S ⊆ T) (p r : S) :
    let K := fun (U : Finset (Mom D)) W ↦
      NormedSpace.exp (((-t : ℝ) : ℂ) • operator c g U W)
    let diff := fun W ↦ K T W (inc h p) (inc h r) - K S W p r
    Major (fun z ↦ diff (along V z)) (diff (attractive V)) := by
  intro K diff
  obtain ⟨x,hx⟩ := (Set.finite_range (fun i : T ↦ t * energy c g i.val)).bddAbove
  let A := fun (U : Finset (Mom D)) W ↦
    ((-t : ℝ) : ℂ) • operator c g U W + (x : ℂ) • (1 : Matrix U U ℂ)
  have he (W : Fn D) : diff W = (Real.exp (-x) : ℂ) *
      (NormedSpace.exp (A T W) (inc h p) (inc h r) - NormedSpace.exp (A S W) p r) := by
    unfold diff K
    rw [shift_exp _ x, shift_exp (((-t : ℝ) : ℂ) • operator c g S W) x, mul_sub]
    rfl
  have hc (W : Fn D) (i j : S) : A T W (inc h i) (inc h j) = A S W i j := by
    simp only [A, shift_entry, EmbeddingLike.apply_eq_iff_eq]
    rfl
  simp_rw [he]
  refine (Major.const (Real.exp_pos _).le).mul (major_exp_sub (inc h)
    (A := fun z ↦ A T (along V z)) (B := A T (attractive V))
    (C := fun z ↦ A S (along V z)) (E := A S (attractive V)) ?_ (fun _ ↦ hc _) (hc _) p r)
  exact shifted_major c g V ht (fun i ↦ hx (Set.mem_range_self i))

private lemma population_difference (hD : D ≤ 3) (hb : 0 < β) (hc : 0 < c) (hg : 0 < g)
    (hs : Small c g V) (hr : IsReal V) (h : S ⊆ T) (p r : S) :
    let diff := fun W ↦ population β c g T W (inc h p) (inc h r) - population β c g S W p r
    Major (fun z ↦ diff (along V z)) (diff (attractive V)) := by
  intro diff
  let K := fun (U : Finset (Mom D)) W (n : ℕ) ↦ NormedSpace.exp
    (((-((n + 1 : ℕ) * β) : ℝ) : ℂ) • operator c g U W)
  let d := fun W n ↦ K T W n (inc h p) (inc h r) - K S W n p r
  have lim {W : Fn D} (hw : Small c g W) (hre : IsReal W) :
      Tendsto (fun n ↦ ∑ k ∈ Finset.range n, d W k) atTop (𝓝 (diff W)) := by
    have e (U : Finset (Mom D)) (i j : U) : HasSum (fun n ↦ K U W n i j)
        (population β c g U W i j) :=
      population_series hb (operator_hermitian c g U hre)
        (fun k ↦ (half_pos hg).trans_le (uniform_gap hD hc hg hw _ k)) i j
    exact ((e T (inc h p) (inc h r)).sub (e S p r)).tendsto_sum_nat
  refine Major.lim (A := fun n ↦ ∑ k ∈ Finset.range n, d (attractive V) k)
    (F := fun n z ↦ ∑ k ∈ Finset.range n, d (along V z) k) ?_
    (fun t ht hu ↦ lim (along_small hs ht hu) (along_real hr t))
    (lim (attractive_small hs) (attractive_real hr))
  exact fun n ↦ Major.sum _ fun k ↦ heat_difference c g V
    (show 0 ≤ ((k + 1 : ℕ) : ℝ) * β by positivity) h p r

private def pairEntry (β c g : ℝ) (U : Finset (Mom D)) (q : Mom D) (W : Fn D)
    (i : pairs q U) :=
  population β c g U W ⟨i.val, (Finset.mem_filter.mp i.property).1⟩
    ⟨i.val - q, (Finset.mem_filter.mp i.property).2⟩

/-- Each increment is bounded by the positive contribution of paths that use
at least one of the additional plane waves. -/
theorem density_difference (hD : D ≤ 3) (hb : 0 < β) (hc : 0 < c) (hg : 0 < g)
    (hs : Small c g V) (hr : IsReal V) (h : S ⊆ T) (q : Mom D) :
    ‖density β c g T V q - density β c g S V q‖ ≤
      (density β c g T (attractive V) q).re - (density β c g S (attractive V) q).re := by
  have hin : pairs q S ⊆ pairs q T := by
    intro p hp
    obtain ⟨hp, hq⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨h hp,h hq⟩
  let G := fun U i z ↦ pairEntry β c g U q (along V z) i
  let B := fun U ↦ pairEntry β c g U q (attractive V)
  have hmaj := major_sum_sub (inc hin) (f := G T) (g := G S) (a := B T) (b := B S)
    (fun i ↦ population_major hD hb hc hg hs hr
      ⟨i.val, (Finset.mem_filter.mp i.property).1⟩
      ⟨i.val - q, (Finset.mem_filter.mp i.property).2⟩)
    (fun i ↦ population_difference hD hb hc hg hs hr h
      ⟨i.val, (Finset.mem_filter.mp i.property).1⟩
      ⟨i.val - q, (Finset.mem_filter.mp i.property).2⟩)
  have h1 := hmaj.at_one
  have he : along V 1 = V := by ext; simp [along]
  simp only [G, he, Complex.sub_re] at h1
  exact h1

end DFT.Continuum.Torus.Bose.Box
