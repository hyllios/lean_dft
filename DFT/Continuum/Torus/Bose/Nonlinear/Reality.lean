/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.Bose.Nonlinear.Variation

/-!
# Reality of the thermal density and its variation

## Main results

* `continuum_real` transports Hermitian symmetry from the projected Bose
  matrices to the cutoff limit, even for asymmetric plane-wave sets.
-/

noncomputable section

namespace DFT.Continuum.Torus.Bose.Box

open ForMathlib QM.ManyBody.BoseMode Filter Topology Real

variable {D : ℕ} {β c g : ℝ}

open scoped ComplexConjugate

variable {V : Fn D}

private lemma population_symmetry (hD : D ≤ 3) (hb : 0 < β) (hc : 0 < c) (hg : 0 < g)
    (hs : Small c g V) (hr : IsReal V) {S : Finset (Mom D)} (p r : S) :
    population β c g S V p r = conj (population β c g S V r p) := by
  let h := operator_hermitian c g S hr
  have hp (j) : 0 < h.eigenvalues j :=
    (half_pos hg).trans_le (uniform_gap hD hc hg hs h j)
  rw [occupation_formula hb h hp, occupation_formula hb h hp, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Complex.star_def, map_mul, Complex.conj_ofReal, starRingEnd_self_apply]
  ring

private def swapPair (S : Finset (Mom D)) (q : Mom D) : pairs (-q) S ≃ pairs q S where
  toFun i := by
    obtain ⟨hl,hr⟩ := Finset.mem_filter.mp i.property
    exact ⟨i.val - -q, Finset.mem_filter.mpr ⟨hr,by simpa using hl⟩⟩
  invFun i := by
    obtain ⟨hl,hr⟩ := Finset.mem_filter.mp i.property
    exact ⟨i.val - q, Finset.mem_filter.mpr ⟨hr,by simpa using hl⟩⟩
  left_inv i := by ext; simp
  right_inv i := by ext; simp

lemma density_real (hD : D ≤ 3) (hb : 0 < β) (hc : 0 < c) (hg : 0 < g)
    (hs : Small c g V) (hr : IsReal V) (S : Finset (Mom D)) :
    IsReal (density β c g S V) := by
  intro q
  let K := population β c g S V
  let pairLeft := fun {q : Mom D} (p : pairs q S) ↦
    (⟨p.val, (Finset.mem_filter.mp p.property).1⟩ : S)
  let pairRight := fun {q : Mom D} (p : pairs q S) ↦
    (⟨p.val - q, (Finset.mem_filter.mp p.property).2⟩ : S)
  change (∑ i : pairs (-q) S, K (pairLeft i) (pairRight i)) =
    conj (∑ i : pairs q S, K (pairLeft i) (pairRight i))
  rw [map_sum]
  refine Fintype.sum_equiv (swapPair S q) _ _ fun i ↦ ?_
  have he : pairRight (swapPair S q i) = pairLeft i := by
    apply Subtype.ext
    simp [pairRight, swapPair, pairLeft]
  rw [he]
  exact population_symmetry hD hb hc hg hs hr _ _

theorem continuum_real (hD : D ≤ 3) (hb : 0 < β) (hc : 0 < c) (hg : 0 < g)
    (hs : Small c g V) (hr : IsReal V) :
    IsReal (continuum β c g V) := by
  intro q
  have hm := mode_limit hD hb hc hg hs hr (-q)
  simp_rw [density_real hD hb hc hg hs hr _ q] at hm
  exact tendsto_nhds_unique hm (Complex.continuous_conj.continuousAt.tendsto.comp
    (mode_limit hD hb hc hg hs hr q))

lemma response_real (β c g : ℝ) (hr : IsReal V) : IsReal (response β c g V) := by
  intro q
  simp only [response, scale, susceptibility_neg, hr q, map_mul, Complex.conj_ofReal]

lemma error_real (hD : D ≤ 3) (hb : 0 < β) (hc : 0 < c) (hg : 0 < g)
    (hs : Small c g V) (hr : IsReal V) :
    IsReal (error β c g V) :=
  ((continuum_real hD hb hc hg hs hr).sub
    (continuum_real hD hb hc hg (small_zero D c g) (by intro q; simp))).sub
      (response_real β c g hr)

end DFT.Continuum.Torus.Bose.Box
